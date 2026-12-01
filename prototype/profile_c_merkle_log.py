"""PoHT 3.0 Profile C: SHA-256 append-only Merkle audit-log prototype.

The specification's concatenation of variable-length fields is ambiguous.
This implementation uses 4-byte big-endian length prefixes for each field.

Leaves: SHA256(encoded_transition)
Nodes:  SHA256(left_digest || right_digest)

This is a local reference implementation, not a certified production system.
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from typing import Union

BytesLike = Union[str, bytes]


def _field(value: BytesLike) -> bytes:
    raw = value.encode("utf-8") if isinstance(value, str) else bytes(value)
    if len(raw) >= 2**32:
        raise ValueError("field too large")
    return len(raw).to_bytes(4, "big") + raw


@dataclass(frozen=True)
class Transition:
    timestamp: BytesLike
    obs_hash: BytesLike
    val_hash: BytesLike
    pol_hash: BytesLike
    tau: BytesLike

    def encode(self) -> bytes:
        return b"".join(
            _field(v) for v in (
                self.timestamp,
                self.obs_hash,
                self.val_hash,
                self.pol_hash,
                self.tau
            )
        )

    def leaf_hash(self) -> bytes:
        return sha256(self.encode()).digest()


def _node_hash(left: bytes, right: bytes) -> bytes:
    if len(left) != 32 or len(right) != 32:
        raise ValueError("Merkle nodes must be 32-byte SHA-256 digests")
    return sha256(left + right).digest()


def _largest_power_of_two_less_than(n: int) -> int:
    if n < 2:
        raise ValueError("n must be at least 2")
    return 1 << ((n - 1).bit_length() - 1)


def _mth(leaves: list[bytes]) -> bytes:
    n = len(leaves)

    if n == 0:
        return sha256(b"").digest()

    if n == 1:
        return leaves[0]

    k = _largest_power_of_two_less_than(n)

    return _node_hash(
        _mth(leaves[:k]),
        _mth(leaves[k:])
    )


def _inclusion_path(leaves: list[bytes], index: int) -> list[bytes]:
    n = len(leaves)

    if n == 1:
        return []

    k = _largest_power_of_two_less_than(n)

    if index < k:
        return (
            _inclusion_path(leaves[:k], index)
            + [_mth(leaves[k:])]
        )

    return (
        _inclusion_path(leaves[k:], index - k)
        + [_mth(leaves[:k])]
    )


def verify_inclusion(
    leaf_hash: bytes,
    index: int,
    tree_size: int,
    proof: list[bytes],
    root: bytes
) -> bool:

    if (
        len(leaf_hash) != 32
        or len(root) != 32
        or not (0 <= index < tree_size)
    ):
        return False

    fn = index
    sn = tree_size - 1
    value = leaf_hash

    for sibling in proof:

        if len(sibling) != 32 or sn == 0:
            return False

        if (fn & 1) or fn == sn:
            value = _node_hash(sibling, value)

            while fn and not (fn & 1):
                fn >>= 1
                sn >>= 1

        else:
            value = _node_hash(value, sibling)

        fn >>= 1
        sn >>= 1

    return sn == 0 and value == root


def _consistency_subproof(
    leaves: list[bytes],
    m: int,
    complete: bool
) -> list[bytes]:

    n = len(leaves)

    if m == n:
        return [] if complete else [_mth(leaves)]

    k = _largest_power_of_two_less_than(n)

    if m <= k:
        return (
            _consistency_subproof(leaves[:k], m, complete)
            + [_mth(leaves[k:])]
        )

    return (
        _consistency_subproof(leaves[k:], m - k, False)
        + [_mth(leaves[:k])]
    )


def consistency_proof(
    leaves: list[bytes],
    old_size: int
) -> list[bytes]:

    n = len(leaves)

    if not (0 <= old_size <= n):
        raise ValueError("old_size must be between zero and current size")

    if old_size == 0 or old_size == n:
        return []

    return _consistency_subproof(leaves, old_size, True)


def verify_consistency(
    old_size: int,
    new_size: int,
    old_root: bytes,
    new_root: bytes,
    proof: list[bytes]
) -> bool:

    if (
        old_size < 0
        or new_size < old_size
        or len(old_root) != 32
        or len(new_root) != 32
    ):
        return False

    if old_size == 0:
        return len(proof) == 0

    if old_size == new_size:
        return len(proof) == 0 and old_root == new_root

    fn = old_size - 1
    sn = new_size - 1

    while fn & 1:
        fn >>= 1
        sn >>= 1

    if fn == 0:
        fr = sr = old_root
        pos = 0
    else:
        if not proof:
            return False

        fr = sr = proof[0]
        pos = 1

    for sibling in proof[pos:]:

        if len(sibling) != 32 or sn == 0:
            return False

        if (fn & 1) or fn == sn:
            fr = _node_hash(sibling, fr)
            sr = _node_hash(sibling, sr)

            while fn and not (fn & 1):
                fn >>= 1
                sn >>= 1

        else:
            sr = _node_hash(sr, sibling)

        fn >>= 1
        sn >>= 1

    return sn == 0 and fr == old_root and sr == new_root


class MerkleAuditLog:
    """Append-only in-memory log."""

    def __init__(self) -> None:
        self._transitions: list[Transition] = []
        self._leaves: list[bytes] = []

    @property
    def size(self) -> int:
        return len(self._leaves)

    @property
    def root(self) -> bytes:
        return _mth(self._leaves)

    @property
    def transitions(self) -> tuple[Transition, ...]:
        return tuple(self._transitions)

    def append(self, transition: Transition) -> bytes:

        if not isinstance(transition, Transition):
            raise TypeError("append expects a Transition")

        leaf = transition.leaf_hash()

        self._transitions.append(transition)
        self._leaves.append(leaf)

        return self.root

    def get_inclusion_proof(
        self,
        index: int
    ) -> tuple[list[bytes], bytes, int]:

        if not (0 <= index < self.size):
            raise IndexError("transition index out of range")

        return (
            _inclusion_path(self._leaves, index),
            self.root,
            self.size
        )

    def get_consistency_proof(
        self,
        old_size: int
    ) -> tuple[list[bytes], bytes, bytes, int]:

        if not (0 <= old_size <= self.size):
            raise ValueError("old_size out of range")

        old_root = _mth(self._leaves[:old_size])

        return (
            consistency_proof(self._leaves, old_size),
            old_root,
            self.root,
            self.size
        )

    def verify_stored_transition(self, index: int) -> bool:
        """Detect in-memory transition/leaf mismatch."""

        if not (0 <= index < self.size):
            return False

        return (
            self._transitions[index].leaf_hash()
            == self._leaves[index]
        )
