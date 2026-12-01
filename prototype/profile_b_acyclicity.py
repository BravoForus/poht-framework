"""PoHT 3.0 Profile B: transparent acyclicity/threshold prototype.

IMPORTANT:
This is NOT a zero-knowledge proof.
This is NOT a zk-STARK.
This is NOT a FRI implementation.
This makes NO post-quantum security claim.

It implements:
- Topological-order witnesses
- SHA-256 graph commitments
- AIR-style finite-field constraint checks
- Threshold projection

Witnesses, graph, embeddings and projection remain visible.
Range checks and integer threshold comparisons are host-side checks.
"""

from __future__ import annotations

from collections import deque
from hashlib import sha256
import json
from typing import Iterable


# Convenient prime field; not a cryptographic security parameter.
FIELD_PRIME = 2**61 - 1


def canonical_edge_commitment(
    nodes: Iterable[str],
    edges: Iterable[tuple[str, str]]
) -> str:

    ns = sorted(set(nodes))
    es = sorted((str(u), str(v)) for u, v in edges)

    payload = json.dumps(
        {"nodes": ns, "edges": es},
        separators=(",", ":"),
        ensure_ascii=False
    ).encode("utf-8")

    return sha256(payload).hexdigest()


def topological_order(
    nodes: Iterable[str],
    edges: Iterable[tuple[str, str]]
) -> list[str]:

    ns = list(dict.fromkeys(nodes))

    if len(ns) != len(set(ns)):
        raise ValueError("duplicate node")

    node_set = set(ns)

    indegree = {v: 0 for v in ns}
    outgoing = {v: [] for v in ns}

    for u, v in edges:

        if u not in node_set or v not in node_set:
            raise ValueError(
                f"edge references unknown node: {(u, v)}"
            )

        outgoing[u].append(v)
        indegree[v] += 1

    queue = deque(
        v for v in ns if indegree[v] == 0
    )

    result = []

    while queue:

        u = queue.popleft()
        result.append(u)

        for v in outgoing[u]:

            indegree[v] -= 1

            if indegree[v] == 0:
                queue.append(v)

    if len(result) != len(ns):
        raise ValueError("graph contains a directed cycle")

    return result


def make_witness(
    nodes: Iterable[str],
    edges: Iterable[tuple[str, str]]
) -> dict:

    ns, es = list(nodes), list(edges)

    order = topological_order(ns, es)

    rank = {
        node: i for i, node in enumerate(order)
    }

    ordered_edges = sorted(
        (str(u), str(v)) for u, v in es
    )

    slacks = [
        rank[v] - rank[u] - 1
        for u, v in ordered_edges
    ]

    return {
        "order": order,
        "edge_slacks": slacks,
        "edge_commitment": canonical_edge_commitment(ns, es)
    }


def check_acyclicity_air(
    nodes: Iterable[str],
    edges: Iterable[tuple[str, str]],
    witness: dict,
    prime: int = FIELD_PRIME
) -> bool:

    """
    Check rank(v)-rank(u)-1-slack = 0 in F_p.

    Rank values are unique and range from 0 to n-1.
    Each edge slack is independently supplied by the witness.
    The Python verifier also range-checks each slack.
    """

    ns, es = list(nodes), list(edges)

    if prime <= len(ns) + 1:
        raise ValueError(
            "field too small for unambiguous rank range"
        )

    order = witness.get("order")

    if (
        not isinstance(order, list)
        or len(order) != len(ns)
        or set(order) != set(ns)
    ):
        return False

    rank = {
        node: i for i, node in enumerate(order)
    }

    if len(rank) != len(ns):
        return False

    ordered_edges = sorted(
        (str(u), str(v)) for u, v in es
    )

    slacks = witness.get("edge_slacks")

    if (
        not isinstance(slacks, list)
        or len(slacks) != len(ordered_edges)
    ):
        return False

    for (u, v), slack in zip(ordered_edges, slacks):

        if u not in rank or v not in rank:
            return False

        if not isinstance(slack, int):
            return False

        if not (
            0 <= slack <= max(0, len(ns) - 2)
        ):
            return False

        # AIR-style algebraic transition constraint.
        if (
            rank[v] - rank[u] - 1 - slack
        ) % prime != 0:
            return False

    return True


def threshold_projection(
    embeddings: Iterable[int],
    weights: Iterable[int],
    threshold: int,
    prime: int = FIELD_PRIME,
    claimed_tau: int | None = None
) -> dict:

    """
    Compute tau = sum(weight[i] * embedding[i]).

    Check a field equation using the supplied tau witness.
    Check exact integer equality and ordinary integer threshold.

    This is not a cryptographic proof of the projection.
    """

    e = list(embeddings)
    w = list(weights)

    if len(e) != len(w):
        raise ValueError(
            "embeddings and weights must have equal length"
        )

    if prime <= 2:
        raise ValueError("prime must exceed 2")

    if any(
        not isinstance(x, int) or x < 0 or x >= prime
        for x in e + w
    ):
        raise ValueError(
            "embedding and weight values must be integers in [0, p)"
        )

    if not isinstance(threshold, int) or threshold < 0:
        raise ValueError(
            "threshold must be a non-negative integer"
        )

    computed_tau = sum(
        a * b for a, b in zip(e, w)
    )

    tau = (
        computed_tau
        if claimed_tau is None
        else claimed_tau
    )

    if not isinstance(tau, int) or tau < 0:
        raise ValueError(
            "claimed_tau must be a non-negative integer"
        )

    # Field equation using supplied projection witness.
    field_check = (
        sum(a * b for a, b in zip(e, w)) - tau
    ) % prime == 0

    # Additional integer check prevents modularly equivalent
    # but incorrect projection values being accepted.
    integer_check = tau == computed_tau

    return {
        "tau": tau,
        "meets_threshold": tau >= threshold,
        "field_value": tau % prime,
        "field_constraint_satisfied": field_check,
        "integer_projection_matches": integer_check
    }


def verify_profile_b(
    nodes: Iterable[str],
    edges: Iterable[tuple[str, str]],
    witness: dict,
    embeddings: Iterable[int],
    weights: Iterable[int],
    threshold: int,
    prime: int = FIELD_PRIME
) -> dict:

    ns, es = list(nodes), list(edges)

    commitment_ok = (
        witness.get("edge_commitment")
        == canonical_edge_commitment(ns, es)
    )

    dag_ok = check_acyclicity_air(
        ns, es, witness, prime
    )

    projection = threshold_projection(
        embeddings,
        weights,
        threshold,
        prime,
        witness.get("projection_tau")
    )

    accepted = (
        commitment_ok
        and dag_ok
        and projection["meets_threshold"]
        and projection["field_constraint_satisfied"]
        and projection["integer_projection_matches"]
    )

    return {
        "accepted": accepted,
        "edge_commitment_ok": commitment_ok,
        "acyclicity_constraints_ok": dag_ok,
        "projection": projection
    }
