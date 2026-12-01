/-!
General (unbounded) invariants for the HNO / PoHT delegation and observability model.

Scope, stated honestly:
* `Agent` and `Op` are arbitrary types (any number of agents, any operations), so the
  results are NOT limited to the TLC bounds.
* This is a Lean model written to mirror HolonicAgentObservabilityV3.tla. It is not
  extracted from the TLA+ text, and the correspondence is by hand.
* Guards on transitions that are irrelevant to the proved properties (link state,
  offline age) are dropped, so the Lean transition relation allows at least every
  TLA+ transition. Invariants proved for the larger relation hold for the TLA+ one,
  provided the field mapping is faithful.
* Partition, restore and Tick do not touch the fields below, so they are the `stutter` step.
-/
open Classical

namespace HNO

variable {Agent Op : Type}

structure St (Agent Op : Type) where
  parent : Agent → Option Agent
  anc : Agent → Agent → Prop
  auth : Agent → Op → Prop
  deleg : Agent → Op → Prop
  active : Agent → Prop
  revoked : Agent → Prop
  known : Agent → Agent → Prop
  comp : Agent → Prop
  events : Agent → Op → Prop
  obs : Agent → Op → Agent → Prop
  execs : Agent → Op → Prop
  gaps : Agent → Op → Prop
  stale : Agent → Op → Prop

def init (root : Agent) : St Agent Op where
  parent := fun _ => none
  anc := fun _ _ => False
  auth := fun a _ => a = root
  deleg := fun a _ => a = root
  active := fun a => a = root
  revoked := fun _ => False
  known := fun _ _ => False
  comp := fun _ => False
  events := fun _ _ => False
  obs := fun _ _ _ => False
  execs := fun _ _ => False
  gaps := fun _ _ => False
  stale := fun _ _ => False

inductive Step (root : Agent) : St Agent Op → St Agent Op → Prop
  | delegate (s : St Agent Op) (p c : Agent) (S : Op → Prop)
      (hc : c ≠ root) (hcp : c ≠ p) (hinact : ¬ s.active c) (hp : s.active p)
      (hrev : ¬ s.revoked p) (hS : ∀ o, S o → s.auth p o) (hD : ∀ o, S o → s.deleg p o) :
      Step root s
        { s with
          parent := fun x => if x = c then some p else s.parent x
          anc := fun x y => if x = c then (s.anc c y ∨ s.anc p y ∨ y = p) else s.anc x y
          auth := fun x o => if x = c then S o else s.auth x o
          deleg := fun x o => if x = c then S o else s.deleg x o
          active := fun x => x = c ∨ s.active x }
  | revoke (s : St Agent Op) (a : Agent) (ha : a ≠ root) :
      Step root s { s with revoked := fun x => x = a ∨ s.revoked x }
  | deliver (s : St Agent Op) (o t : Agent) (ht : s.revoked t) :
      Step root s { s with known := fun x y => (x = o ∧ y = t) ∨ s.known x y }
  | execute (s : St Agent Op) (a : Agent) (op : Op) (hact : s.active a)
      (hguard : ∀ b, (b = a ∨ s.anc a b) → ¬ s.known a b) (hauth : s.auth a op) :
      Step root s
        { s with
          events := fun x p => (x = a ∧ p = op) ∨ s.events x p
          execs := fun x p => (x = a ∧ p = op) ∨ s.execs x p
          stale := fun x p => ((x = a ∧ p = op) ∧ ∃ b, (b = a ∨ s.anc a b) ∧ s.revoked b) ∨ s.stale x p }
  | observe (s : St Agent Op) (a : Agent) (op : Op) (t : Agent)
      (hev : s.events a op) (hnc : ¬ s.comp t) :
      Step root s { s with obs := fun x p u => (x = a ∧ p = op ∧ u = t) ∨ s.obs x p u }
  | gap (s : St Agent Op) (a : Agent) (op : Op) (hev : s.events a op) :
      Step root s { s with gaps := fun x p => (x = a ∧ p = op) ∨ s.gaps x p }
  | compromise (s : St Agent Op) (a : Agent) :
      Step root s { s with comp := fun x => x = a ∨ s.comp x }
  | stutter (s : St Agent Op) : Step root s s

inductive Reach (root : Agent) : St Agent Op → Prop
  | init : Reach root (init root)
  | step {s s' : St Agent Op} : Reach root s → Step root s s' → Reach root s'

structure Inv (root : Agent) (s : St Agent Op) : Prop where
  rootC : ∀ c o, s.active c → s.auth c o → s.auth root o
  nonexp : ∀ c p o, s.active c → s.parent c = some p → s.auth c o → s.auth p o
  parAct : ∀ c p, s.active c → s.parent c = some p → s.active p
  ancCons : ∀ c p, s.active c → s.parent c = some p → s.anc c p
  knownSound : ∀ a b, s.known a b → s.revoked b
  noFalse : ∀ a o t, s.obs a o t → s.events a o
  gapH : ∀ a o, s.gaps a o → s.events a o
  staleRec : ∀ a o, s.stale a o → s.execs a o
  execEv : ∀ a o, s.execs a o → s.events a o
  rootAuth : ∀ o, s.auth root o


theorem inv_init (root : Agent) : Inv root (init (Op := Op) root) where
  rootC := by intro c o _ _; rfl
  nonexp := by intro c p o _ h; simp [init] at h
  parAct := by intro c p _ h; simp [init] at h
  ancCons := by intro c p _ h; simp [init] at h
  knownSound := by intro a b h; simp [init] at h
  noFalse := by intro a o t h; simp [init] at h
  gapH := by intro a o h; simp [init] at h
  staleRec := by intro a o h; simp [init] at h
  execEv := by intro a o h; simp [init] at h
  rootAuth := by intro o; rfl

theorem inv_step {root : Agent} {s s' : St Agent Op} (hI : Inv root s) (hs : Step root s s') :
    Inv root s' := by
  cases hs with
  | delegate p c S hc hcp hinact hp hrev hS hD =>
    have hpc : p ≠ c := fun h => hcp h.symm
    have hrc : root ≠ c := fun h => hc h.symm
    refine
      { rootC := ?_, nonexp := ?_, parAct := ?_, ancCons := ?_, knownSound := hI.knownSound,
        noFalse := hI.noFalse, gapH := hI.gapH, staleRec := hI.staleRec, execEv := hI.execEv,
        rootAuth := ?_ }
    · intro x o hx hax
      by_cases hxc : x = c
      · subst hxc
        simp at hax
        have := hS o hax
        have h2 := hI.rootC p o hp this
        simpa [hrc] using h2
      · simp [hxc] at hx hax
        exact by simpa [hrc] using hI.rootC x o hx hax
    · intro x q o hx hq hax
      by_cases hxc : x = c
      · subst hxc
        simp at hq hax
        subst hq
        simp [hpc]
        exact hS o hax
      · simp [hxc] at hx hq hax
        have hqa := hI.parAct x q hx hq
        have hqc : q ≠ c := fun h => hinact (h ▸ hqa)
        simp [hqc]
        exact hI.nonexp x q o hx hq hax
    · intro x q hx hq
      by_cases hxc : x = c
      · subst hxc
        simp at hq
        subst hq
        simp [hp]
      · simp [hxc] at hx hq
        right
        exact hI.parAct x q hx hq
    · intro x q hx hq
      by_cases hxc : x = c
      · subst hxc
        simp at hq
        subst hq
        simp
      · simp [hxc] at hx hq
        simp [hxc]
        exact hI.ancCons x q hx hq
    · intro o
      simpa [hrc] using hI.rootAuth o
  | revoke a ha =>
    refine { rootC := hI.rootC, nonexp := hI.nonexp, parAct := hI.parAct, ancCons := hI.ancCons,
             knownSound := ?_, noFalse := hI.noFalse, gapH := hI.gapH, staleRec := hI.staleRec,
             execEv := hI.execEv, rootAuth := hI.rootAuth }
    intro x y h
    exact Or.inr (hI.knownSound x y h)
  | deliver o t ht =>
    refine { rootC := hI.rootC, nonexp := hI.nonexp, parAct := hI.parAct, ancCons := hI.ancCons,
             knownSound := ?_, noFalse := hI.noFalse, gapH := hI.gapH, staleRec := hI.staleRec,
             execEv := hI.execEv, rootAuth := hI.rootAuth }
    intro x y h
    rcases h with ⟨_, rfl⟩ | h
    · exact ht
    · exact hI.knownSound x y h
  | execute a op hact hguard hauth =>
    refine { rootC := hI.rootC, nonexp := hI.nonexp, parAct := hI.parAct, ancCons := hI.ancCons,
             knownSound := hI.knownSound, noFalse := ?_, gapH := ?_, staleRec := ?_, execEv := ?_,
             rootAuth := hI.rootAuth }
    · intro x p u h
      exact Or.inr (hI.noFalse x p u h)
    · intro x p h
      exact Or.inr (hI.gapH x p h)
    · intro x p h
      rcases h with ⟨hxp, _⟩ | h
      · exact Or.inl hxp
      · exact Or.inr (hI.staleRec x p h)
    · intro x p h
      rcases h with hxp | h
      · exact Or.inl hxp
      · exact Or.inr (hI.execEv x p h)
  | observe a op t hev hnc =>
    refine { rootC := hI.rootC, nonexp := hI.nonexp, parAct := hI.parAct, ancCons := hI.ancCons,
             knownSound := hI.knownSound, noFalse := ?_, gapH := hI.gapH, staleRec := hI.staleRec,
             execEv := hI.execEv, rootAuth := hI.rootAuth }
    intro x p u h
    rcases h with ⟨hx, hp, _⟩ | h
    · subst hx; subst hp; exact hev
    · exact hI.noFalse x p u h
  | gap a op hev =>
    refine { rootC := hI.rootC, nonexp := hI.nonexp, parAct := hI.parAct, ancCons := hI.ancCons,
             knownSound := hI.knownSound, noFalse := hI.noFalse, gapH := ?_, staleRec := hI.staleRec,
             execEv := hI.execEv, rootAuth := hI.rootAuth }
    intro x p h
    rcases h with ⟨hx, hp⟩ | h
    · subst hx; subst hp; exact hev
    · exact hI.gapH x p h
  | compromise a =>
    exact { rootC := hI.rootC, nonexp := hI.nonexp, parAct := hI.parAct, ancCons := hI.ancCons,
            knownSound := hI.knownSound, noFalse := hI.noFalse, gapH := hI.gapH,
            staleRec := hI.staleRec, execEv := hI.execEv, rootAuth := hI.rootAuth }
  | stutter => exact hI

theorem inv_reach {root : Agent} {s : St Agent Op} (h : Reach root s) : Inv root s := by
  induction h with
  | init => exact inv_init root
  | step _ hs ih => exact inv_step ih hs


/-! Action properties, for every step of the model (not only reachable ones). -/

/-- NoExecutionUnderKnownRevocationAction: a newly recorded execution requires that the
executor knows of no revocation in its own authority chain, in the pre-state. -/
theorem noExecUnderKnownRevocation {root : Agent} {s s' : St Agent Op} (h : Step root s s') :
    ∀ a op, s'.execs a op → ¬ s.execs a op →
      ∀ b, (b = a ∨ s.anc a b) → ¬ s.known a b := by
  cases h with
  | execute a' op' hact hguard hauth =>
    intro a op h1 h2
    rcases h1 with ⟨ha, hp⟩ | h1
    · subst ha; exact hguard
    · exact absurd h1 h2
  | delegate p c S hc hcp hinact hp hrev hS hD => intro a op h1 h2; exact absurd h1 h2
  | revoke a' ha => intro a op h1 h2; exact absurd h1 h2
  | deliver o t ht => intro a op h1 h2; exact absurd h1 h2
  | observe a' op' t hev hnc => intro a op h1 h2; exact absurd h1 h2
  | gap a' op' hev => intro a op h1 h2; exact absurd h1 h2
  | compromise a' => intro a op h1 h2; exact absurd h1 h2
  | stutter => intro a op h1 h2; exact absurd h1 h2

/-- NoCompromisedSensorAtObservation: a newly recorded observation comes from a sensor
that was not compromised in the pre-state. -/
theorem noCompromisedSensorAtObservation {root : Agent} {s s' : St Agent Op}
    (h : Step root s s') :
    ∀ a op t, s'.obs a op t → ¬ s.obs a op t → ¬ s.comp t := by
  cases h with
  | observe a' op' t' hev hnc =>
    intro a op t h1 h2
    rcases h1 with ⟨_, _, ht⟩ | h1
    · subst ht; exact hnc
    · exact absurd h1 h2
  | delegate p c S hc hcp hinact hp hrev hS hD => intro a op t h1 h2; exact absurd h1 h2
  | revoke a' ha => intro a op t h1 h2; exact absurd h1 h2
  | deliver o t' ht => intro a op t h1 h2; exact absurd h1 h2
  | execute a' op' hact hguard hauth => intro a op t h1 h2; exact absurd h1 h2
  | gap a' op' hev => intro a op t h1 h2; exact absurd h1 h2
  | compromise a' => intro a op t h1 h2; exact absurd h1 h2
  | stutter => intro a op t h1 h2; exact absurd h1 h2

/-- StaleExposureRequiresUnknownRevocation: a newly recorded stale execution (one whose
chain contains a revoked agent) happens only while some revoked agent in the chain is not
yet known to the executor. -/
theorem staleExposureRequiresUnknownRevocation {root : Agent} {s s' : St Agent Op}
    (h : Step root s s') :
    ∀ a op, s'.stale a op → ¬ s.stale a op →
      ∃ b, (b = a ∨ s.anc a b) ∧ s.revoked b ∧ ¬ s.known a b := by
  cases h with
  | execute a' op' hact hguard hauth =>
    intro a op h1 h2
    rcases h1 with ⟨⟨ha, hp⟩, b, hb, hrb⟩ | h1
    · subst ha
      exact ⟨b, hb, hrb, hguard b hb⟩
    · exact absurd h1 h2
  | delegate p c S hc hcp hinact hp hrev hS hD => intro a op h1 h2; exact absurd h1 h2
  | revoke a' ha => intro a op h1 h2; exact absurd h1 h2
  | deliver o t ht => intro a op h1 h2; exact absurd h1 h2
  | observe a' op' t hev hnc => intro a op h1 h2; exact absurd h1 h2
  | gap a' op' hev => intro a op h1 h2; exact absurd h1 h2
  | compromise a' => intro a op h1 h2; exact absurd h1 h2
  | stutter => intro a op h1 h2; exact absurd h1 h2

#print axioms inv_reach
#print axioms noExecUnderKnownRevocation
#print axioms noCompromisedSensorAtObservation
#print axioms staleExposureRequiresUnknownRevocation

end HNO
