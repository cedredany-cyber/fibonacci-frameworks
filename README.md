# A Fibonacci maximum for real frameworks

Daniel Kanaan · [ORCID](https://orcid.org/0009-0006-5641-1345) · [Hexagon 2612.11401v1](https://hexagonmath.org/2612.11401v1)

How many different shapes can the same set of bars make? Label the vertices of the octahedron. Choose a binary word, split the current pivot once per letter as specified below, and join the resulting graph to a clique on $d-3$ new vertices. For each such graph with $N$ vertices in dimension $d\ge 3$, the maximum over single assignments of positive lengths is

$$2^{N-d} F_{N-d},\qquad F_0=0,\quad F_1=1,\quad F_{j+2}=F_{j+1}+F_j.$$

For example, the octahedron gives 16 classes in dimension three. After three splits the graph has nine vertices, and the maximum is $2^6 F_6=512$. Each word has its own maximum problem. Achieving the maximum for a graph requires all the counted placements to satisfy one common length vector on that graph.

## The statement to audit

Read [FibChallenge.lean](FibChallenge.lean), then [FibSolution.lean](FibSolution.lean). The named statement is `FibAffine.Canonical.fibonacci_count`. The two modules are checked separately.

* **Graph.** In the Lean numbering the initial opposite pairs are (5,2), (0,4) and (1,3). The first pivot and ordered neighbours are (a,b,c,d,e) = (5,0,4,1,3). For E swap the last two entries. For D keep them. Remove the edge ad and connect a new vertex y to a,b,c,d. Continue with (y,a,d,b,c). Finally join the extra clique. See Section 7 of the paper for the relabelling. The theorem specifies every edge endpoint and excludes repeated edges and loops.
* **Counting.** Distinct labels must occupy distinct real points. Regularity means that the differential of the vector of squared edge lengths is onto. Dividing the differential by two leaves its rank unchanged. The equivalence relation identifies translations and orthogonal transformations of determinant one. Reflections of full-dimensional configurations therefore count separately. A length vector is squared entrywise before evaluating the fibre.
* **Quantifiers.** For every word, including the empty word, and every integer dimension at least three, each squared-data fibre has a finite set of regular injective classes. `IsGreatest` asserts a bound on all counts and the existence of an assignment attaining it. All maximizing positive length vectors form a nonempty open set. One such vector has pairwise distinct positive integer entries.
* **Scope.** This target selects the real counting and length-locus conclusions of Theorem 1. The source theorem [`FibAffine.Canonical.paper`](Referee.lean) also addresses minimal rigidity and a pinned projective system. Those additional conclusions lie outside the selected Comparator statement. No maximum over all graphs is asserted.

## Proof route

The lower bound starts with a marked octahedral seed. At a split, common lengths yield two continuations of each retained placement and two further ones in an aligned state. Counting these states gives the recurrence. The upper bound comes from a multihomogeneous degree count for a pinned system. The same recurrence appears in the endpoint assignments. Equality of the bounds gives the maximum. The open locus and integer attainment require additional arguments in the full development.

[Classes.lean](Classes.lean) gives finiteness and the passage to the quotient. [TheoremOne.lean](TheoremOne.lean) assembles the estimates. [Referee.lean](Referee.lean) states the dimension-indexed result. The solution uses its projections and the explicit edge list. The challenge imports only Mathlib. Its single deliberate `sorry` marks the target. No such placeholder occurs in the solution or its local proof dependencies.

## Reproduction

Use Linux, Git, Lean and Mathlib v4.36.0, and a working installation of Bubblewrap. Run at the root of a clean copy.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The configuration permits only `propext`, `Quot.sound` and `Classical.choice`. The [Palomar workflow](https://github.com/PalomarRegistry/PalomarSubmission) manages the external checkers independently. Local checks do not imply registration.

## Origin and contributions

The [archived companion](https://github.com/cedredany-cyber/fibonacci-frameworks/releases/tag/v1.0.0) is identified by the SHA-256 digest on page 14 of the paper. All 120 proof modules are ported to the Lean module system. Diagnostic commands have been removed from the port. The challenge and solution supply the separate statement and proof entry points.

Daniel Kanaan conceived and directed the research. He required a single set of lengths for each graph, generalization beyond examples, counterexample searches, and formal verification. Under his direction, OpenAI’s ChatGPT and Codex developed the mathematical arguments, prepared the Lean development, scripts and manuscript, and performed checks. Codex prepared this port. The preprint records partial human understanding. No independent human review is claimed.

The paper is separately distributed on Hexagon under [HEX NOAI 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib-no-ai-training/1.0/). The manuscript is excluded from this source project. Lean and Mathlib retain their own licences.

## Licence for the port

© 2026 Daniel Kanaan. The source and documentation of this port on the `palomar` branch are licensed under [CC BY-NC-SA 4.0](LICENSE). Credit Daniel Kanaan, cite the source and identify your changes. The port uses Lean's module system and adds an independent statement and its proof entry point. The article and the original release remain separate.

[Français](README.fr.md) · [Verification notes](REPRODUCIBILITY.md)
