# PoHT verification pack

Model files and runner to re-run the machine checks behind the Proof of Holonic Trust (PoHT) agent-authority papers (Zenodo: Agentic Authority and Holonic Trust v2.7, https://zenodo.org/records/24680814; Formal Verification of Non-Expansive Delegation v1.1, https://zenodo.org/records/24679613).

Status of the work: proposed research, not peer reviewed. The largest model-check run is PARTIAL. The point of this pack is to finish it on a bigger machine.

## What is in the pack

| Path | What it is |
|---|---|
| model/HolonicAgentObservabilityV3.tla | The TLA+ model of the current design (V3): agents, delegation, revocation, offline links, observations, evidence gaps |
| model/HolonicAgentObservabilityV4.tla | V3 plus an enforced per-agent offline action budget (`MaxOfflineOps`). Adds the invariant `OfflineCountCap` |
| model/configs/*.cfg | TLC configurations (see the table below) |
| run_tlc.sh | Runner with checkpointing and automatic resume |
| lean/HNOGeneral.lean, lean/HNOFaithful.lean, lean/DelegationContainmentV2.lean | Lean 4 proofs (core library only) |
| lean/README_FAITHFUL.md | What HNOFaithful proves and its limits |

Not included: tla2tools.jar. Download it (public): https://github.com/tlaplus/tlaplus/releases (file `tla2tools.jar`). The version used for all published results is TLC 2.19 (08 Aug 2024, rev 5a47802). Needs Java 11 or newer. Put the jar in the pack folder (next to run_tlc.sh) or set `JAR=/path/to/tla2tools.jar`.

A V4 Lean proof (count cap) exists but is not in this pack yet. See "Open items".

## What is being checked

TLC explores every reachable state of the model for a fixed number of agents and operations and checks that each safety invariant holds in every state, and each action property holds on every step. Safety invariants: type correctness, non-expansive delegation (a child never holds more authority than its parent allowed), root containment, ancestor consistency, known-revocation soundness, no false observation, evidence-gap honesty, and that stale-authority executions are recorded. Action properties: an execution requires that the executor knows of no revocation in its own chain; an observation requires a sensor that was not compromised at the time; an execution under a revoked chain is only possible while the executor has not yet learned of the revocation.

The target run is the one that did not finish: 3 agents, 2 operations (Read, Write), MaxOffline = 1, config `core2op_3agents_2ops.cfg`. It checks the authority and revocation invariants. In the last attempt about 186 million distinct states had been explored, to depth 40, with no violation, and the queue was still about 11 million states. The total state space size is not known.

## Quick start (checks the setup, about 1 minute)

```sh
cd model
HEAP=2g ../run_tlc.sh configs/smoke_V3_2agents_1op.cfg HolonicAgentObservabilityV3
tail -5 run_smoke_V3_2agents_1op/log.txt
```

Expected: `Model checking completed. No error has been found.` and `14688 distinct states found, 0 states left on queue`. This matches the published 2 agents, 1 operation result.

V4 smoke test:

```sh
HEAP=2g ../run_tlc.sh configs/smoke_V4_2agents_budget2.cfg HolonicAgentObservabilityV4
```

Expected: no error, `38880 distinct states found`. This is a small instance (2 agents, 1 operation, MaxOffline 1, budget 2) written for this pack. It checks the original invariants plus `OfflineCountCap`. The configuration quoted in the paper (2 agents, budget 2) may differ in operations, so do not expect the same state count as the paper.

## The full run

```sh
cd model
HEAP=24g WORKERS=auto CKPT=10 nohup ../run_tlc.sh configs/core2op_3agents_2ops.cfg HolonicAgentObservabilityV3 &
tail -f run_core2op_3agents_2ops/log.txt
```

- Safe to stop and re-run. The runner resumes from the newest checkpoint (written every `CKPT` minutes, default 10). If the machine died during a checkpoint write and recovery fails, delete the newest folder under `run_core2op_3agents_2ops/meta/` and re-run to use the one before it.
- One run folder per config. Do not run two jobs with the same config name in parallel.

### Memory, disk and time guidance

- Earlier attempt: 1 core, 1 GB RAM, heap capped at 650 MB. The fingerprint set (about 186 million entries) filled that cap, and the machine was suspended about 13 times. Roughly 4.5 hours of real compute at about 10 million states per minute on one worker.
- Suggested start: 16 to 32 GB heap and all cores. TLC stores each distinct state as an 8 byte fingerprint, so 1 billion states needs about 8 GB for fingerprints alone, plus the live queue. If the log shows heap pressure, raise `HEAP` and resume from the checkpoint.
- Disk: allow 50 GB or more. The earlier run's checkpoint folder was 5.1 GB at 185 million states and grows with the state count.
- Do not use `-workers` above the core count. Check progress lines: "states left on queue" falling over time means the run is converging.
- If the queue keeps growing past a few billion states, stop and report. The model may need a tighter bound rather than more hardware.

## Reading the result

| TLC output | Meaning |
|---|---|
| `Model checking completed. No error has been found.` | The invariants and properties hold for every reachable state of this instance (3 agents, 2 operations, MaxOffline 1). First time this run has finished, so it would upgrade the PARTIAL label to COMPLETE for this instance only. |
| `Error: Invariant X is violated` plus a trace | A real finding. Keep the log and the trace. Do not edit the model to make it pass. |
| `OutOfMemoryError` | Raise `HEAP`, then re-run to resume. |
| Run stops, no completion line | Re-run the same command. It resumes. |

A completed run says nothing about more agents, more operations, partitions or real traffic. Results hold only for the stated instance.

## Other configs

| Config | Model | Instance | Scope |
|---|---|---|---|
| smoke_V3_2agents_1op.cfg | V3 | 2 agents, 1 op | All invariants and properties. Expected 14,688 states |
| smoke_V4_2agents_budget2.cfg | V4 | 2 agents, 1 op, budget 2 | Original invariants plus OfflineCountCap |
| configs/full_2a_1op_m1.cfg, full_2a_2op_m1.cfg | V3 | 2 agents, 1 or 2 ops | All checks. Published: 14,688 and 2,091,744 states, no violation |
| configs/core.cfg | V3 | 3 agents, 1 op | Authority and revocation checks. Published: 855,744 states |
| configs/obs.cfg | V3 | 3 agents, 1 op | Observation and evidence checks. Published: 1,595,304 states |
| configs/core2op_3agents_2ops.cfg | V3 | 3 agents, 2 ops | The unfinished run |

To run any of these: `HEAP=8g ../run_tlc.sh configs/<file>.cfg HolonicAgentObservabilityV3`.

## Lean proofs

Install Lean 4 via elan (https://github.com/leanprover/elan) and use Lean 4.36.0, the version used. No Mathlib is needed.

```sh
cd lean
lean HNOGeneral.lean
lean HNOFaithful.lean
lean DelegationContainmentV2.lean
```

A file that compiles prints nothing (or only warnings). Any `error:` line is a failure. Reported: 0 errors, no `sorry`, axioms limited to propext, choice and Quot.sound. You can confirm with `#print axioms` on the main theorems.

Limits that matter: the Lean models are hand-written to mirror the TLA+ model. The match was checked by inspection only, and nobody independent has reviewed it. Independent review of that match is the most useful thing a second reader can do.

## Open items

1. Full 3-agent, 2-operation V3 run (above).
2. V4 at larger sizes (3 agents, budget 2 and 3).
3. V4 Lean proof file for the count cap: to be added.
4. Independent review of the Lean to TLA+ correspondence.

## Reporting back

Send to Chris Prinsloo (chris@forus.coop):
- Machine: CPU cores, RAM, heap, Java version.
- TLC version line from the top of the log.
- The config and module name used.
- The last 30 lines of `run_<config>/log.txt`, and the full log if the result is an error.
- Total wall time and whether the run resumed from checkpoints.
- For Lean: the output of `lean <file>` and the Lean version.

Please state results as the label they earn: complete for the stated instance, partial, or a violation with trace. Please do not describe any result as proof beyond that.
