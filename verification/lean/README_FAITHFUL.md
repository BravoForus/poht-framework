# HNOFaithful.lean: closer Lean mirror of the V3 TLA+ model

Lean 4.36.0, core library only. Compiles with 0 errors, no `sorry`. Axioms: propext, choice, Quot.sound.

Differences from HNOGeneral.lean: keeps every TLA+ action and guard (links, Partition, RestoreLink, offline age with Tick and bound M, the Delegate guard on revoked ancestors, the full Execute guard). An auxiliary counter `clock` (number of Tick steps) is added to state one result; it has no TLA+ counterpart.

## Proved (any number of agents and operations, any M)
1. `inv_reach`: all invariants of HNOGeneral plus the offline-age bound (age <= M+1) hold in every reachable state.
2. Step properties: `noExecUnderKnownRevocation`, `execOfflineGuard`, `noCompromisedSensorAtObservation`, `staleExposureRequiresUnknownRevocation`.
3. `blocked_closure`: once an active agent knows of a revocation in its own chain, it records no new execution in any later run of steps.
4. `staleWindowUnbounded` (negative result, concrete instance: agents 0,1,2, root 0): for every n there is a reachable state after n Tick steps where agent 1 is revoked, is in agent 2's chain, and agent 2 can still execute. So the transition relation alone gives NO bound on the stale window. A bound needs a fairness assumption on revocation delivery.
5. `eventually_no_new_exec` (conditional): for an infinite run, IF delivery of the revocation is weakly fair (hypothesis `hfair`) and the link stays up, THEN the affected agent eventually stops recording new executions. `hfair` is an assumption about the run, not proved.

## Not proved / limits
- The Lean model is hand-written from the TLA+ text; the mapping has not been independently reviewed and no tool checks the two against each other.
- No quantitative bound on the stale window (and item 4 shows none exists without fairness). MaxOffline bounds only how long an agent WITHOUT a link to root may keep executing, and that is just the Execute guard (`execOfflineGuard`).
- Fairness hypothesis in item 5 is not shown to hold for any particular deployment.
- Real network behaviour, evidence reconciliation after partition, and the HNO claims beyond the modelled fields are not covered.
