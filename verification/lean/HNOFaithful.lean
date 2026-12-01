/-!
HNOFaithful: a closer Lean mirror of HolonicAgentObservabilityV3.tla.

Compared with HNOGeneral.lean this model keeps every TLA+ action and guard:
links and their Partition/RestoreLink actions, the offline age with Tick and the bound
`M` (MaxOffline), the Delegate guard on revoked ancestors, and the full Execute guard.
It adds an auxiliary history counter `clock` (number of Tick steps) that has no TLA+
counterpart; it exists only to state the "no bound on the stale window" result.

Honest scope:
* `Agent` and `Op` are arbitrary types, `M` is an arbitrary natural number.
* The mapping to the TLA+ text is by hand and has not been independently reviewed.
* TLA+ requires `Cardinality(Agents) >= 3` and `Ops` finite and non-empty; the Lean
  invariants do not need those assumptions, so they hold in the TLA+ instances too.
-/
open Classical

namespace HNOF

variable {Agent Op : Type}

structure St (Agent Op : Type) where
  parent : Agent → Option Agent
  anc : Agent → Agent → Prop
  auth : Agent → Op → Prop
  deleg : Agent → Op → Prop
  active : Agent → Prop
  revoked : Agent → Prop
  known : Agent → Agent → Prop
  links : Agent → Agent → Prop
  age : Agent → Nat
  comp : Agent → Prop
  events : Agent → Op → Prop
  obs : Agent → Op → Agent → Prop
  execs : Agent → Op → Prop
  gaps : Agent → Op → Prop
  stale : Agent → Op → Prop
  clock : Nat

def init (root : Agent) : St Agent Op where
  parent := fun _ => none
  anc := fun _ _ => False
  auth := fun a _ => a = root
  deleg := fun a _ => a = root
  active := fun a => a = root
  revoked := fun _ => False
  known := fun _ _ => False
  links := fun x y => x ≠ y
  age := fun _ => 0
  comp := fun _ => False
  events := fun _ _ => False
  obs := fun _ _ _ => False
  execs := fun _ _ => False
  gaps := fun _ _ => False
  stale := fun _ _ => False
  clock := 0

/-- The guard of Execute, as in the TLA+ action. -/
def ExecEnabled (root : Agent) (M : Nat) (s : St Agent Op) (a : Agent) (op : Op) : Prop :=
  s.active a ∧ (∀ b, (b = a ∨ s.anc a b) → ¬ s.known a b) ∧ s.auth a op ∧
    (a = root ∨ s.links a root ∨ s.age a ≤ M)

inductive Step (root : Agent) (M : Nat) : St Agent Op → St Agent Op → Prop
  | delegate (s : St Agent Op) (p c : Agent) (S : Op → Prop)
      (hc : c ≠ root) (hcp : c ≠ p) (hinact : ¬ s.active c) (hp : s.active p)
      (hrev : ¬ s.revoked p) (hanc : ∀ b, s.anc p b → ¬ s.revoked b)
      (hS : ∀ o, S o → s.auth p o) (hD : ∀ o, S o → s.deleg p o) :
      Step root M s
        { s with
          parent := fun x => if x = c then some p else s.parent x
          anc := fun x y => if x = c then (s.anc c y ∨ s.anc p y ∨ y = p) else s.anc x y
          auth := fun x o => if x = c then S o else s.auth x o
          deleg := fun x o => if x = c then S o else s.deleg x o
          active := fun x => x = c ∨ s.active x }
  | revoke (s : St Agent Op) (a : Agent) (ha : a ≠ root) (hnr : ¬ s.revoked a) :
      Step root M s { s with revoked := fun x => x = a ∨ s.revoked x }
  | deliver (s : St Agent Op) (o t : Agent) (ht : s.revoked t) (hl : s.links o t) :
      Step root M s
        { s with known := fun x y => (x = o ∧ y = t) ∨ s.known x y
                 age := fun x => if x = o then 0 else s.age x }
  | partition (s : St Agent Op) (x y : Agent) (hxy : x ≠ y) (hl : s.links x y) :
      Step root M s
        { s with links := fun u v => s.links u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) }
  | restore (s : St Agent Op) (x y : Agent) (hxy : x ≠ y) :
      Step root M s
        { s with links := fun u v => s.links u v ∨ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) }
  | tick (s : St Agent Op) :
      Step root M s
        { s with age := fun a => if s.age a < M + 1 then s.age a + 1 else M + 1
                 clock := s.clock + 1 }
  | compromise (s : St Agent Op) (a : Agent) (hn : ¬ s.comp a) :
      Step root M s { s with comp := fun x => x = a ∨ s.comp x }
  | execute (s : St Agent Op) (a : Agent) (op : Op) (hE : ExecEnabled root M s a op) :
      Step root M s
        { s with
          events := fun x p => (x = a ∧ p = op) ∨ s.events x p
          execs := fun x p => (x = a ∧ p = op) ∨ s.execs x p
          stale := fun x p => ((x = a ∧ p = op) ∧ ∃ b, (b = a ∨ s.anc a b) ∧ s.revoked b) ∨ s.stale x p }
  | observe (s : St Agent Op) (a : Agent) (op : Op) (t : Agent)
      (hev : s.events a op) (hnc : ¬ s.comp t) :
      Step root M s { s with obs := fun x p u => (x = a ∧ p = op ∧ u = t) ∨ s.obs x p u }
  | gap (s : St Agent Op) (a : Agent) (op : Op) (hev : s.events a op) :
      Step root M s { s with gaps := fun x p => (x = a ∧ p = op) ∨ s.gaps x p }

inductive Reach (root : Agent) (M : Nat) : St Agent Op → Prop
  | init : Reach root M (init root)
  | step {s s' : St Agent Op} : Reach root M s → Step root M s s' → Reach root M s'

structure Inv (root : Agent) (M : Nat) (s : St Agent Op) : Prop where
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
  ageB : ∀ a, s.age a ≤ M + 1

theorem inv_init (root : Agent) (M : Nat) : Inv root M (init (Op := Op) root) where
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
  ageB := by intro a; simp [init]

theorem inv_step {root : Agent} {M : Nat} {s s' : St Agent Op} (hI : Inv root M s)
    (hs : Step root M s s') : Inv root M s' := by
  cases hs with
  | delegate p c S hc hcp hinact hp hrev hanc hS hD =>
    have hpc : p ≠ c := fun h => hcp h.symm
    have hrc : root ≠ c := fun h => hc h.symm
    refine { hI with rootC := ?_, nonexp := ?_, parAct := ?_, ancCons := ?_, rootAuth := ?_ }
    · intro x o hx hax
      by_cases hxc : x = c
      · subst hxc
        simp at hax
        have h2 := hI.rootC p o hp (hS o hax)
        simpa [hrc] using h2
      · simp [hxc] at hx hax
        simpa [hrc] using hI.rootC x o hx hax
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
  | revoke a ha hnr =>
    refine { hI with knownSound := ?_ }
    intro x y h
    exact Or.inr (hI.knownSound x y h)
  | deliver o t ht hl =>
    refine { hI with knownSound := ?_, ageB := ?_ }
    · intro x y h
      rcases h with ⟨_, rfl⟩ | h
      · exact ht
      · exact hI.knownSound x y h
    · intro x
      by_cases hx : x = o
      · simp [hx]
      · simpa [hx] using hI.ageB x
  | partition x y hxy hl => exact { hI with }
  | restore x y hxy => exact { hI with }
  | tick =>
    refine { hI with ageB := ?_ }
    intro x
    by_cases h : s.age x < M + 1
    · simp [h]; omega
    · simp [h]
  | compromise a hn => exact { hI with }
  | execute a op hE =>
    refine { hI with noFalse := ?_, gapH := ?_, staleRec := ?_, execEv := ?_ }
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
    refine { hI with noFalse := ?_ }
    intro x p u h
    rcases h with ⟨hx, hp, _⟩ | h
    · subst hx; subst hp; exact hev
    · exact hI.noFalse x p u h
  | gap a op hev =>
    refine { hI with gapH := ?_ }
    intro x p h
    rcases h with ⟨hx, hp⟩ | h
    · subst hx; subst hp; exact hev
    · exact hI.gapH x p h

theorem inv_reach {root : Agent} {M : Nat} {s : St Agent Op} (h : Reach root M s) :
    Inv root M s := by
  induction h with
  | init => exact inv_init root M
  | step _ hs ih => exact inv_step ih hs

/-! ## Action properties (every transition) -/

theorem noExecUnderKnownRevocation {root : Agent} {M : Nat} {s s' : St Agent Op}
    (h : Step root M s s') :
    ∀ a op, s'.execs a op → ¬ s.execs a op →
      ∀ b, (b = a ∨ s.anc a b) → ¬ s.known a b := by
  cases h with
  | execute a' op' hE =>
    intro a op h1 h2
    rcases h1 with ⟨ha, hp⟩ | h1
    · subst ha; exact hE.2.1
    · exact absurd h1 h2
  | delegate p c S hc hcp hinact hp hrev hanc hS hD => intro a op h1 h2; exact absurd h1 h2
  | revoke a' ha hnr => intro a op h1 h2; exact absurd h1 h2
  | deliver o t ht hl => intro a op h1 h2; exact absurd h1 h2
  | partition x y hxy hl => intro a op h1 h2; exact absurd h1 h2
  | restore x y hxy => intro a op h1 h2; exact absurd h1 h2
  | tick => intro a op h1 h2; exact absurd h1 h2
  | compromise a' hn => intro a op h1 h2; exact absurd h1 h2
  | observe a' op' t hev hnc => intro a op h1 h2; exact absurd h1 h2
  | gap a' op' hev => intro a op h1 h2; exact absurd h1 h2

/-- A new execution needs the TLA+ offline guard: root, or a link to root, or age within M. -/
theorem execOfflineGuard {root : Agent} {M : Nat} {s s' : St Agent Op}
    (h : Step root M s s') :
    ∀ a op, s'.execs a op → ¬ s.execs a op → (a = root ∨ s.links a root ∨ s.age a ≤ M) := by
  cases h with
  | execute a' op' hE =>
    intro a op h1 h2
    rcases h1 with ⟨ha, hp⟩ | h1
    · subst ha; exact hE.2.2.2
    · exact absurd h1 h2
  | delegate p c S hc hcp hinact hp hrev hanc hS hD => intro a op h1 h2; exact absurd h1 h2
  | revoke a' ha hnr => intro a op h1 h2; exact absurd h1 h2
  | deliver o t ht hl => intro a op h1 h2; exact absurd h1 h2
  | partition x y hxy hl => intro a op h1 h2; exact absurd h1 h2
  | restore x y hxy => intro a op h1 h2; exact absurd h1 h2
  | tick => intro a op h1 h2; exact absurd h1 h2
  | compromise a' hn => intro a op h1 h2; exact absurd h1 h2
  | observe a' op' t hev hnc => intro a op h1 h2; exact absurd h1 h2
  | gap a' op' hev => intro a op h1 h2; exact absurd h1 h2

theorem noCompromisedSensorAtObservation {root : Agent} {M : Nat} {s s' : St Agent Op}
    (h : Step root M s s') :
    ∀ a op t, s'.obs a op t → ¬ s.obs a op t → ¬ s.comp t := by
  cases h with
  | observe a' op' t' hev hnc =>
    intro a op t h1 h2
    rcases h1 with ⟨_, _, ht⟩ | h1
    · subst ht; exact hnc
    · exact absurd h1 h2
  | delegate p c S hc hcp hinact hp hrev hanc hS hD => intro a op t h1 h2; exact absurd h1 h2
  | revoke a' ha hnr => intro a op t h1 h2; exact absurd h1 h2
  | deliver o t' ht hl => intro a op t h1 h2; exact absurd h1 h2
  | partition x y hxy hl => intro a op t h1 h2; exact absurd h1 h2
  | restore x y hxy => intro a op t h1 h2; exact absurd h1 h2
  | tick => intro a op t h1 h2; exact absurd h1 h2
  | compromise a' hn => intro a op t h1 h2; exact absurd h1 h2
  | execute a' op' hE => intro a op t h1 h2; exact absurd h1 h2
  | gap a' op' hev => intro a op t h1 h2; exact absurd h1 h2

theorem staleExposureRequiresUnknownRevocation {root : Agent} {M : Nat} {s s' : St Agent Op}
    (h : Step root M s s') :
    ∀ a op, s'.stale a op → ¬ s.stale a op →
      ∃ b, (b = a ∨ s.anc a b) ∧ s.revoked b ∧ ¬ s.known a b := by
  cases h with
  | execute a' op' hE =>
    intro a op h1 h2
    rcases h1 with ⟨⟨ha, hp⟩, b, hb, hrb⟩ | h1
    · subst ha
      exact ⟨b, hb, hrb, hE.2.1 b hb⟩
    · exact absurd h1 h2
  | delegate p c S hc hcp hinact hp hrev hanc hS hD => intro a op h1 h2; exact absurd h1 h2
  | revoke a' ha hnr => intro a op h1 h2; exact absurd h1 h2
  | deliver o t ht hl => intro a op h1 h2; exact absurd h1 h2
  | partition x y hxy hl => intro a op h1 h2; exact absurd h1 h2
  | restore x y hxy => intro a op h1 h2; exact absurd h1 h2
  | tick => intro a op h1 h2; exact absurd h1 h2
  | compromise a' hn => intro a op h1 h2; exact absurd h1 h2
  | observe a' op' t hev hnc => intro a op h1 h2; exact absurd h1 h2
  | gap a' op' hev => intro a op h1 h2; exact absurd h1 h2

/-! ## Closure: once an active agent has learned of a revocation in its own chain,
it never again records a new execution (for any number of further steps). -/

inductive Steps (root : Agent) (M : Nat) : St Agent Op → St Agent Op → Prop
  | refl (s : St Agent Op) : Steps root M s s
  | tail {s s' s'' : St Agent Op} : Steps root M s s' → Step root M s' s'' → Steps root M s s''

def Blocked (a : Agent) (s : St Agent Op) : Prop :=
  s.active a ∧ ∃ b, (b = a ∨ s.anc a b) ∧ s.known a b

theorem blocked_step {root : Agent} {M : Nat} {a : Agent} {s s' : St Agent Op}
    (hb : Blocked a s) (h : Step root M s s') :
    Blocked a s' ∧ ∀ op, s'.execs a op → s.execs a op := by
  obtain ⟨hact, b, hbc, hkn⟩ := hb
  cases h with
  | delegate p c S hc hcp hinact hp hrev hanc hS hD =>
    have hac : a ≠ c := fun h => hinact (h ▸ hact)
    refine ⟨⟨Or.inr hact, b, ?_, hkn⟩, fun op h => h⟩
    simpa [hac] using hbc
  | revoke a' ha hnr => exact ⟨⟨hact, b, hbc, hkn⟩, fun op h => h⟩
  | deliver o t ht hl => exact ⟨⟨hact, b, hbc, Or.inr hkn⟩, fun op h => h⟩
  | partition x y hxy hl => exact ⟨⟨hact, b, hbc, hkn⟩, fun op h => h⟩
  | restore x y hxy => exact ⟨⟨hact, b, hbc, hkn⟩, fun op h => h⟩
  | tick => exact ⟨⟨hact, b, hbc, hkn⟩, fun op h => h⟩
  | compromise a' hn => exact ⟨⟨hact, b, hbc, hkn⟩, fun op h => h⟩
  | observe a' op' t hev hnc => exact ⟨⟨hact, b, hbc, hkn⟩, fun op h => h⟩
  | gap a' op' hev => exact ⟨⟨hact, b, hbc, hkn⟩, fun op h => h⟩
  | execute x op' hE =>
    refine ⟨⟨hact, b, hbc, hkn⟩, ?_⟩
    intro op h
    rcases h with ⟨hx, _⟩ | h
    · subst hx
      exact absurd hkn (hE.2.1 b hbc)
    · exact h

theorem blocked_closure {root : Agent} {M : Nat} {a : Agent} {s s' : St Agent Op}
    (hb : Blocked a s) (h : Steps root M s s') :
    Blocked a s' ∧ ∀ op, s'.execs a op → s.execs a op := by
  induction h with
  | refl => exact ⟨hb, fun _ h => h⟩
  | tail _ hs ih =>
    obtain ⟨hb', hex⟩ := blocked_step ih.1 hs
    exact ⟨hb', fun op h => ih.2 op (hex op h)⟩

/-! ## No safety bound on the stale window without a fairness assumption

For the concrete instance Agent = Nat with root 0, Op = Unit and any M: root delegates to 1,
1 delegates to 2, then 1 is revoked and the clock ticks n times, for any n. In the resulting
reachable state agent 2 has agent 1 in its chain, 1 is revoked, and 2 is still enabled to
execute (the full TLA+ guard holds). So nothing in the transition relation alone bounds how
long a revoked chain keeps executing; a bound needs a fairness assumption on delivery. -/

theorem staleWindowUnbounded (M : Nat) : ∀ n : Nat, ∃ s : St Nat Unit,
    Reach 0 M s ∧ s.clock = n ∧ s.revoked 1 ∧ s.anc 2 1 ∧ s.links 2 0 ∧ ExecEnabled 0 M s 2 () := by
  intro n
  induction n with
  | zero =>
    refine ⟨_, Reach.step (Reach.step (Reach.step Reach.init
      (Step.delegate (init 0) 0 1 (fun _ => True) (by decide) (by decide) (by simp [init])
        (by simp [init]) (by simp [init]) (by simp [init]) (by simp [init]) (by simp [init])))
      (Step.delegate _ 1 2 (fun _ => True) (by decide) (by decide) (by simp [init])
        (by simp [init]) (by simp [init]) (by simp [init]) (by simp [init]) (by simp [init])))
      (Step.revoke _ 1 (by decide) (by simp [init])), ?_⟩
    simp [ExecEnabled, init]
  | succ k ih =>
    obtain ⟨s, hr, hc, hrev, han, hl, hE⟩ := ih
    refine ⟨_, Reach.step hr (Step.tick s), ?_, hrev, han, hl, ?_⟩
    · simp [hc]
    · obtain ⟨h1, h2, h3, _⟩ := hE
      exact ⟨h1, h2, h3, Or.inr (Or.inl hl)⟩

/-! ## Liveness-style result under an explicit fairness hypothesis

For an infinite run, if delivery of a revocation of `t` to `o` is weakly fair (continuously
enabled implies it eventually holds), then `o` eventually stops recording new executions,
provided `t` is in `o`'s chain. The fairness hypothesis `hfair` is an ASSUMPTION about the
run, not something the transition relation guarantees (see `staleWindowUnbounded`). -/

theorem active_anc_step {root : Agent} {M : Nat} {o b : Agent} {s s' : St Agent Op}
    (h : Step root M s s') (ha : s.active o) (hb : (o = b ∨ s.anc o b)) :
    s'.active o ∧ (o = b ∨ s'.anc o b) := by
  cases h with
  | delegate p c S hc hcp hinact hp hrev hanc hS hD =>
    have hoc : o ≠ c := fun h => hinact (h ▸ ha)
    refine ⟨Or.inr ha, ?_⟩
    rcases hb with hb | hb
    · exact Or.inl hb
    · right; simpa [hoc] using hb
  | revoke a' ha' hnr => exact ⟨ha, hb⟩
  | deliver o' t ht hl => exact ⟨ha, hb⟩
  | partition x y hxy hl => exact ⟨ha, hb⟩
  | restore x y hxy => exact ⟨ha, hb⟩
  | tick => exact ⟨ha, hb⟩
  | compromise a' hn => exact ⟨ha, hb⟩
  | execute a' op' hE => exact ⟨ha, hb⟩
  | observe a' op' t hev hnc => exact ⟨ha, hb⟩
  | gap a' op' hev => exact ⟨ha, hb⟩

theorem active_anc_steps {root : Agent} {M : Nat} {o b : Agent} {s s' : St Agent Op}
    (h : Steps root M s s') (ha : s.active o) (hb : (o = b ∨ s.anc o b)) :
    s'.active o ∧ (o = b ∨ s'.anc o b) := by
  induction h with
  | refl => exact ⟨ha, hb⟩
  | tail _ hs ih => exact active_anc_step hs ih.1 ih.2

theorem known_step {root : Agent} {M : Nat} {a b : Agent} {s s' : St Agent Op}
    (h : Step root M s s') (hk : s.known a b) : s'.known a b := by
  cases h with
  | deliver o t ht hl => exact Or.inr hk
  | _ => exact hk

theorem runSteps {root : Agent} {M : Nat} (run : Nat → St Agent Op)
    (hrun : ∀ n, Step root M (run n) (run (n + 1))) (n : Nat) :
    ∀ k, Steps root M (run n) (run (n + k)) := by
  intro k
  induction k with
  | zero => exact Steps.refl _
  | succ k ih => exact Steps.tail ih (hrun (n + k))

theorem eventually_no_new_exec {root : Agent} {M : Nat} (run : Nat → St Agent Op)
    (hrun : ∀ n, Step root M (run n) (run (n + 1))) (o t : Agent) (n0 : Nat)
    (hact : (run n0).active o) (hchain : o = t ∨ (run n0).anc o t)
    (hfair : ∀ n, (∀ m, n ≤ m → (run m).revoked t ∧ (run m).links o t) →
      ∃ m, n ≤ m ∧ (run m).known o t)
    (hen : ∀ m, n0 ≤ m → (run m).revoked t ∧ (run m).links o t) :
    ∃ m, ∀ k, m ≤ k → ∀ op, (run k).execs o op → (run m).execs o op := by
  obtain ⟨m, hm, hknown⟩ := hfair n0 hen
  obtain ⟨k0, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hS := runSteps run hrun n0 k0
  obtain ⟨hact', hch'⟩ := active_anc_steps hS hact hchain
  have hblk : Blocked o (run (n0 + k0)) := by
    refine ⟨hact', t, ?_, hknown⟩
    rcases hch' with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  refine ⟨n0 + k0, ?_⟩
  intro k hk op hex
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hS2 := runSteps (root := root) (M := M) run hrun (n0 + k0) j
  have := (blocked_closure hblk hS2).2 op
  exact this hex

#print axioms inv_reach
#print axioms staleWindowUnbounded
#print axioms blocked_closure
#print axioms eventually_no_new_exec

end HNOF
