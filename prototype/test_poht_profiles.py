import unittest

from profile_c_merkle_log import (
    MerkleAuditLog,
    Transition,
    verify_inclusion,
    verify_consistency
)

from profile_b_acyclicity import (
    make_witness,
    verify_profile_b,
    check_acyclicity_air,
    threshold_projection
)


class ProfileCTests(unittest.TestCase):

    def make_transition(self, i):
        return Transition(
            str(1700000000 + i),
            f"obs{i}",
            f"val{i}",
            f"pol{i}",
            str(i * 10)
        )

    def test_append_and_inclusion_proofs(self):

        log = MerkleAuditLog()

        for i in range(9):
            log.append(self.make_transition(i))

        for i in range(log.size):

            proof, root, size = log.get_inclusion_proof(i)

            self.assertTrue(
                verify_inclusion(
                    log.transitions[i].leaf_hash(),
                    i,
                    size,
                    proof,
                    root
                )
            )

            self.assertFalse(
                verify_inclusion(
                    b"x" * 32,
                    i,
                    size,
                    proof,
                    root
                )
            )

    def test_consistency_proofs_all_prefixes(self):

        log = MerkleAuditLog()

        for i in range(12):
            log.append(self.make_transition(i))

        for old_size in range(log.size + 1):

            (
                proof,
                old_root,
                new_root,
                new_size
            ) = log.get_consistency_proof(old_size)

            self.assertTrue(
                verify_consistency(
                    old_size,
                    new_size,
                    old_root,
                    new_root,
                    proof
                )
            )

            if old_size not in (0, new_size):

                self.assertFalse(
                    verify_consistency(
                        old_size,
                        new_size,
                        b"x" * 32,
                        new_root,
                        proof
                    )
                )

    def test_tampering_detected(self):

        log = MerkleAuditLog()

        log.append(self.make_transition(0))

        self.assertTrue(
            log.verify_stored_transition(0)
        )

        # Simulate illicit internal mutation.
        log._transitions[0] = self.make_transition(99)

        self.assertFalse(
            log.verify_stored_transition(0)
        )

    def test_append_only_public_view(self):

        log = MerkleAuditLog()

        log.append(self.make_transition(0))

        exposed = log.transitions

        self.assertIsInstance(exposed, tuple)

        with self.assertRaises(AttributeError):
            exposed.append(self.make_transition(1))


class ProfileBTests(unittest.TestCase):

    def test_valid_dag_and_threshold(self):

        nodes = ["root", "a", "b", "leaf"]

        edges = [
            ("root", "a"),
            ("root", "b"),
            ("a", "leaf"),
            ("b", "leaf")
        ]

        witness = make_witness(nodes, edges)
        witness["projection_tau"] = 26

        result = verify_profile_b(
            nodes,
            edges,
            witness,
            [3, 4],
            [2, 5],
            25
        )

        self.assertTrue(result["accepted"])

        self.assertEqual(
            result["projection"]["tau"],
            26
        )

    def test_cycle_rejected(self):

        nodes = ["a", "b"]

        edges = [
            ("a", "b"),
            ("b", "a")
        ]

        with self.assertRaises(ValueError):
            make_witness(nodes, edges)

    def test_bad_witness_and_commitment_rejected(self):

        nodes = ["a", "b", "c"]

        edges = [
            ("a", "b"),
            ("b", "c")
        ]

        witness = make_witness(nodes, edges)

        witness["order"] = ["c", "b", "a"]

        self.assertFalse(
            check_acyclicity_air(
                nodes,
                edges,
                witness
            )
        )

        witness = make_witness(nodes, edges)
        witness["projection_tau"] = 1

        result = verify_profile_b(
            nodes,
            edges + [("c", "a")],
            witness,
            [1],
            [1],
            1
        )

        self.assertFalse(
            result["edge_commitment_ok"]
        )

    def test_threshold_failure(self):

        result = threshold_projection(
            [2, 3],
            [2, 2],
            11
        )

        self.assertEqual(result["tau"], 10)

        self.assertFalse(
            result["meets_threshold"]
        )


if __name__ == "__main__":
    unittest.main()
