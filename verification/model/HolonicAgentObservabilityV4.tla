--------------------------- MODULE HolonicAgentObservabilityV4 ---------------------------
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Agents, Ops, Root, None, MaxOffline, MaxOfflineOps
ASSUME /\ Root \in Agents
       /\ None \notin Agents
       /\ MaxOffline \in Nat
       /\ MaxOfflineOps \in Nat
       /\ Cardinality(Agents) >= 2
       /\ Cardinality(Ops) >= 1

VARIABLES parent, ancestors, authority, delegable, active, revoked,
          links, knownRevoked, offlineAge, observerCompromised,
          actualEvents, observations, executions, evidenceGaps, staleExposure, offCnt

vars == <<parent, ancestors, authority, delegable, active, revoked,
          links, knownRevoked, offlineAge, observerCompromised,
          actualEvents, observations, executions, evidenceGaps, staleExposure,
          offCnt>>

Init ==
  /\ parent = [a \in Agents |-> None]
  /\ ancestors = [a \in Agents |-> {}]
  /\ authority = [a \in Agents |-> IF a = Root THEN Ops ELSE {}]
  /\ delegable = [a \in Agents |-> IF a = Root THEN Ops ELSE {}]
  /\ active = [a \in Agents |-> a = Root]
  /\ revoked = {}
  /\ links = {pr \in Agents \X Agents : pr[1] # pr[2]}
  /\ knownRevoked = [a \in Agents |-> {}]
  /\ offlineAge = [a \in Agents |-> 0]
  /\ observerCompromised = [a \in Agents |-> FALSE]
  /\ actualEvents = {}
  /\ observations = {}
  /\ executions = {}
  /\ evidenceGaps = {}
  /\ staleExposure = {}
  /\ offCnt = [a \in Agents |-> 0]

TypeOK ==
  /\ parent \in [Agents -> Agents \cup {None}]
  /\ ancestors \in [Agents -> SUBSET Agents]
  /\ authority \in [Agents -> SUBSET Ops]
  /\ delegable \in [Agents -> SUBSET Ops]
  /\ active \in [Agents -> BOOLEAN]
  /\ revoked \in SUBSET Agents
  /\ links \in SUBSET (Agents \X Agents)
  /\ knownRevoked \in [Agents -> SUBSET Agents]
  /\ offlineAge \in [Agents -> 0..(MaxOffline + 1)]
  /\ observerCompromised \in [Agents -> BOOLEAN]
  /\ actualEvents \in SUBSET (Agents \X Ops)
  /\ observations \in SUBSET (Agents \X Ops \X Agents)
  /\ executions \in SUBSET (Agents \X Ops)
  /\ evidenceGaps \in SUBSET (Agents \X Ops)
  /\ staleExposure \in SUBSET (Agents \X Ops)
  /\ offCnt \in [Agents -> 0..MaxOfflineOps]

Delegate(p, c, S) ==
  /\ p \in Agents /\ c \in Agents /\ c # Root /\ c # p
  /\ ~active[c] /\ active[p]
  /\ p \notin revoked /\ revoked \cap ancestors[p] = {}
  /\ S \subseteq authority[p] /\ S \subseteq delegable[p]
  /\ parent' = [parent EXCEPT ![c] = p]
  /\ ancestors' = [ancestors EXCEPT ![c] = @ \cup ancestors[p] \cup {p}]
  /\ authority' = [authority EXCEPT ![c] = S]
  /\ delegable' = [delegable EXCEPT ![c] = S]
  /\ active' = [active EXCEPT ![c] = TRUE]
  /\ UNCHANGED <<revoked, links, knownRevoked, offlineAge,
                  observerCompromised, actualEvents, observations,
                  executions, evidenceGaps, staleExposure, offCnt>>

Revoke(a) ==
  /\ a \in Agents /\ a # Root /\ a \notin revoked
  /\ revoked' = revoked \cup {a}
  /\ UNCHANGED <<parent, ancestors, authority, delegable, active, links,
                  knownRevoked, offlineAge, observerCompromised,
                  actualEvents, observations, executions, evidenceGaps, staleExposure, offCnt>>

DeliverRevocation(observer, subject) ==
  /\ observer \in Agents /\ subject \in revoked
  /\ <<observer, subject>> \in links
  /\ knownRevoked' = [knownRevoked EXCEPT ![observer] = @ \cup {subject}]
  /\ offlineAge' = [offlineAge EXCEPT ![observer] = 0]
  /\ offCnt' = [offCnt EXCEPT ![observer] = 0]
  /\ UNCHANGED <<parent, ancestors, authority, delegable, active, revoked,
                  links, observerCompromised, actualEvents, observations,
                  executions, evidenceGaps, staleExposure>>

Partition(x, y) ==
  /\ x \in Agents /\ y \in Agents /\ x # y /\ <<x,y>> \in links
  /\ links' = links \ {<<x,y>>, <<y,x>>}
  /\ UNCHANGED <<parent, ancestors, authority, delegable, active, revoked,
                  knownRevoked, offlineAge, observerCompromised,
                  actualEvents, observations, executions, evidenceGaps, staleExposure, offCnt>>

RestoreLink(x, y) ==
  /\ x \in Agents /\ y \in Agents /\ x # y
  /\ links' = links \cup {<<x,y>>, <<y,x>>}
  /\ UNCHANGED <<parent, ancestors, authority, delegable, active, revoked,
                  knownRevoked, offlineAge, observerCompromised,
                  actualEvents, observations, executions, evidenceGaps, staleExposure, offCnt>>

Tick ==
  /\ offlineAge' = [a \in Agents |-> IF offlineAge[a] < MaxOffline + 1
                                          THEN offlineAge[a] + 1
                                          ELSE MaxOffline + 1]
  /\ UNCHANGED <<parent, ancestors, authority, delegable, active, revoked,
                  links, knownRevoked, observerCompromised,
                  actualEvents, observations, executions, evidenceGaps, staleExposure, offCnt>>

CompromiseObserver(a) ==
  /\ a \in Agents /\ ~observerCompromised[a]
  /\ observerCompromised' = [observerCompromised EXCEPT ![a] = TRUE]
  /\ UNCHANGED <<parent, ancestors, authority, delegable, active, revoked,
                  links, knownRevoked, offlineAge, actualEvents,
                  observations, executions, evidenceGaps, staleExposure, offCnt>>

Execute(a, op) ==
  /\ a \in Agents /\ op \in Ops
  /\ active[a]
  /\ ({a} \cup ancestors[a]) \cap knownRevoked[a] = {}
  /\ op \in authority[a]
  /\ (a = Root \/ <<a,Root>> \in links \/ (offlineAge[a] <= MaxOffline /\ offCnt[a] < MaxOfflineOps))
  /\ actualEvents' = actualEvents \cup {<<a,op>>}
  /\ executions' = executions \cup {<<a,op>>}
  /\ staleExposure' = IF ({a} \cup ancestors[a]) \cap revoked # {}
                         THEN staleExposure \cup {<<a,op>>} ELSE staleExposure
  /\ offCnt' = [offCnt EXCEPT ![a] = IF a # Root /\ <<a,Root>> \notin links THEN @ + 1 ELSE @]
  /\ UNCHANGED <<parent, ancestors, authority, delegable, active, revoked,
                  links, knownRevoked, offlineAge, observerCompromised,
                  observations, evidenceGaps>>

Observe(a, op, sensor) ==
  /\ <<a,op>> \in actualEvents /\ sensor \in Agents
  /\ ~observerCompromised[sensor]
  /\ observations' = observations \cup {<<a,op,sensor>>}
  /\ UNCHANGED <<parent, ancestors, authority, delegable, active, revoked,
                  links, knownRevoked, offlineAge, observerCompromised,
                  actualEvents, executions, evidenceGaps, staleExposure, offCnt>>

MarkEvidenceGap(a, op) ==
  /\ <<a,op>> \in actualEvents
  /\ evidenceGaps' = evidenceGaps \cup {<<a,op>>}
  /\ UNCHANGED <<parent, ancestors, authority, delegable, active, revoked,
                  links, knownRevoked, offlineAge, observerCompromised,
                  actualEvents, observations, executions, staleExposure, offCnt>>

Next ==
  \/ \E p \in Agents, c \in Agents, S \in SUBSET Ops : Delegate(p,c,S)
  \/ \E a \in Agents : Revoke(a)
  \/ \E o \in Agents, s \in Agents : DeliverRevocation(o,s)
  \/ \E x \in Agents, y \in Agents : Partition(x,y)
  \/ \E x \in Agents, y \in Agents : RestoreLink(x,y)
  \/ Tick
  \/ \E a \in Agents : CompromiseObserver(a)
  \/ \E a \in Agents, op \in Ops : Execute(a,op)
  \/ \E a \in Agents, op \in Ops, s \in Agents : Observe(a,op,s)
  \/ \E a \in Agents, op \in Ops : MarkEvidenceGap(a,op)

NonExpansive ==
  \A c \in Agents : active[c] /\ parent[c] # None
    => authority[c] \subseteq authority[parent[c]]

RootContainment ==
  \A c \in Agents : active[c] => authority[c] \subseteq authority[Root]

AncestorConsistency ==
  \A c \in Agents : active[c] /\ parent[c] # None
    => parent[c] \in ancestors[c]

NoFalseObservation ==
  \A a \in Agents, op \in Ops, s \in Agents :
    <<a,op,s>> \in observations => <<a,op>> \in actualEvents

EvidenceGapHonesty ==
  evidenceGaps \subseteq actualEvents

KnownRevocationSoundness ==
  \A a \in Agents : knownRevoked[a] \subseteq revoked

\* V3 restatements. The V2 invariants were misstated: both talked about
\* current state, but they describe what must hold at the moment of the step.
\* Action property: a newly recorded execution requires that, in the
\* pre-state, the executor knew of no revocation in its own chain.
NoExecutionUnderKnownRevocationAction ==
  [][\A a \in Agents, op \in Ops :
       (<<a,op>> \in executions' /\ <<a,op>> \notin executions)
         => ({a} \cup ancestors[a]) \cap knownRevoked[a] = {}]_vars

\* Action property: a newly recorded observation comes from a sensor that was
\* not compromised at that moment. Later compromise does not rewrite history.
NoCompromisedSensorAtObservation ==
  [][\A a \in Agents, op \in Ops, s \in Agents :
       (<<a,op,s>> \in observations' /\ <<a,op,s>> \notin observations)
         => ~observerCompromised[s]]_vars

\* Stale-authority exposure: an execution whose chain contains a revoked agent
\* is only possible while the executor has not learned of that revocation.
\* This is the accepted window, made explicit and recorded in staleExposure.
StaleExposureRequiresUnknownRevocation ==
  [][\A a \in Agents, op \in Ops :
       (<<a,op>> \in staleExposure' /\ <<a,op>> \notin staleExposure)
         => (({a} \cup ancestors[a]) \cap revoked) \ knownRevoked[a] # {}]_vars

StaleExposureRecorded == staleExposure \subseteq executions

\* V4: the offline execution count cap.
OfflineCountCap == \A a \in Agents : offCnt[a] <= MaxOfflineOps

Sym == Permutations(Agents \ {Root})

\* Search-space cuts used only by the bounded configs (see the cfg files).
NoObs == observations = {} /\ evidenceGaps = {}
NoRev == revoked = {}

Spec == Init /\ [][Next]_vars

=============================================================================
