# PoHT Profile B and C prototypes

**Status: prototype. Not peer reviewed. Not a production implementation.**

Licensed under Apache 2.0 (see the LICENSE file in the repository root).

These files are small reference prototypes written from the PoHT 3.0 Profile B and Profile C specifications. The specifications are in the papers linked from the main README.

| File | What it is |
|---|---|
| `profile_c_merkle_log.py` | SHA-256 append-only Merkle audit log with inclusion proofs, consistency proofs and tamper detection. Fields are encoded with 4-byte big-endian length prefixes, because the specification's concatenation does not fix field boundaries. |
| `profile_b_acyclicity.py` | Transparent acyclicity and threshold check: a topological-order witness, a SHA-256 graph commitment, finite-field AIR-style constraint checks and a threshold projection. |
| `test_poht_profiles.py` | Unit tests for both profiles. |

## Important limits

- **Profile B here is NOT a zk-STARK.** It is not zero-knowledge and does not implement FRI. It only shows the checks that a real STARK circuit would prove.
- Profile C is a plain reference implementation and has not been audited.

## Run the tests

```bash
cd prototype
python3 -m unittest -v
```

Last local run: 8 tests, all passed.
