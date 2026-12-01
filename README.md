# Proof-of-Holonic-Trust (PoHT)

**The canonical, immutable trust primitive for autonomous systems, AI governance, and institutional oversight.**

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.19033056.svg)](https://doi.org/10.5281/zenodo.19033056)

### Core Stack (all in one record)
- **RC1** — Immutable canonical DAG specification (foundation)
- **PoHT 3.0** — Operational semantics, temporal graph embeddings, runnable demo
- **Profile B** — zk-STARK circuits for verifiable acyclicity + threshold projection (specified in the papers; a [prototype](prototype/) is provided, and it is not a real zk-STARK)
- **Profile C** — Merkle audit logs for institutional oversight & reproducibility (specified in the papers; a [prototype](prototype/) is provided)

**All extensions are strictly neutral and reference RC1 verbatim.**

### Quick Start
```bash
git clone https://github.com/BravoForus/poht-framework.git
cd poht-framework
```

### What is in this repository
- `code/poht_demo.py`: a small illustrative demo from the PoHT 3.0 paper (a 6-holon DAG, acyclicity check, 4D embeddings with a weighted projection). Run it with `pip install networkx numpy` then `python code/poht_demo.py`. It is an illustration only. The collusion flag in it does not trigger on this example graph, so it is not evidence of detection.
- `verification/`: TLA+ models and Lean 4 proofs for the agent-authority papers, with a runner and instructions. This is proposed research and not peer reviewed. The largest model-check run is partial. See `verification/README.md` for exact status and limits.

Not included: reference implementations of the zk-STARK (Profile B) or Merkle audit log (Profile C) profiles. Those are described in the papers only.

### Papers
The specifications and papers are published on Zenodo, mostly under CC BY-ND 4.0, and are linked rather than copied here. See [AUTHOR.md](AUTHOR.md) for the full list.

### Author and licence
Created and owned by Christiaan (Chris) Prinsloo. See [AUTHORS.md](AUTHORS.md). Licensed under the [Apache License 2.0](LICENSE).
