# Verification notes

Use the `palomar` branch at a recorded commit. The original paper and the release asset are separate objects. The source archive for the port was `Kanaan-Fibonacci-Lean-v1.zip` with SHA-256 `3ceb85a3e026d332737d0495bc7797850e5076bc1ef4c1731784979d7991d11b`. This branch contains all ported proof modules. No original archive is needed to build them.

1. Check the source files with `sha256sum -c SHA256SUMS.txt` on Linux.
2. Install the toolchain named in `lean-toolchain`. Use the pinned dependency revisions from `lake-manifest.json`.
3. Run `lake exe cache get` and `lake build`. The challenge contains one intentional placeholder. The solution does not import the challenge.
4. Run `lake comparator --config comparator.json` on a Linux host with working Bubblewrap. The target is `FibAffine.Canonical.fibonacci_count`. This command is separate from the registry's own complete workflow.

The challenge should be read first. It fixes the graph, the count and the length locus. The solution refers to the stronger statement `FibAffine.Canonical.paper` in [Referee.lean](Referee.lean). The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. The precise scope and provenance are in [formalization.yaml](formalization.yaml).
