# Vertex splits attaining a Fibonacci count of real frameworks in dimensions d ≥ 3

[Hexagon 2612.11401v1](https://hexagonmath.org/2612.11401v1) · [PDF](2612.11401v1.pdf) · [Source ZIP](2612.11401v1.zip) · [BibTeX](2612.11401v1.bib) · [SHA-256](SHA256-HEXAGON.txt)

The PDF and source archive reproduce the public Hexagon files. The [record](https://hexagonmath.org/2612.11401v1) documents AI use, human review and distribution terms (HEX NOAI 1.0). No additional licence is granted for these files. Run `sha256sum -c SHA256-HEXAGON.txt` from this directory to verify both files.

**Daniel Kanaan** · [ORCID 0009-0006-5641-1345](https://orcid.org/0009-0006-5641-1345) · [Français](README.fr.md)

How many configurations can one set of bar lengths produce? Start with the octahedron, apply the paper’s sequence of vertex splits, then take the join with a clique on $d-3$ vertices. For each resulting labelled graph on $N$ vertices in dimension $d\ge 3$, the maximum number of regular, injective realisations is

$$2^{N-d} F_{N-d}, \qquad F_0=0,\quad F_1=1,\quad F_{j+2}=F_{j+1}+F_j.$$

Each graph attains its maximum with a single assignment of positive edge lengths. We identify translations and rotations and count mirror images separately. The octahedron in three dimensions gives $2^3 F_3=16$.

## Paper and citation

Daniel Kanaan. *Vertex splits attaining a Fibonacci count of real frameworks in dimensions d ≥ 3*. [Hexagon 2612.11401v1](https://hexagonmath.org/2612.11401v1), 29 December 2026. [PDF](https://hexagonmath.org/pdf/2612.11401v1) · [Sources](https://hexagonmath.org/src/2612.11401v1/files) · [Citation](CITATION.cff).

Cite the paper for the result. For computational work, identify the Lean supplement v1.0.0, its [SHA-256 digest](SHA256SUMS.txt) and any modifications.

## Lean proof archive

Download [**Kanaan-Fibonacci-Lean-v1.zip**](https://github.com/cedredany-cyber/fibonacci-frameworks/releases/download/v1.0.0/Kanaan-Fibonacci-Lean-v1.zip) from [release v1.0.0](https://github.com/cedredany-cyber/fibonacci-frameworks/releases/tag/v1.0.0). GitHub’s automatic source archives contain only this guide and its metadata. Compare the named ZIP with the digest on page 14 of the paper. Follow the [verification instructions](REPRODUCIBILITY.md) with Lean and Mathlib 4.36.0. You can also reconstruct the archive from the Hexagon sources.

Theorem 1 is `FibAffine.Canonical.paper` in `Lean/Referee.lean`. The recorded verification compiled 120 local modules and replayed 2,489 declarations in Lean’s kernel.

## Contributions and terms

Daniel Kanaan conceived and directed the project. He guided the move from individual examples to a general theorem and required a single set of lengths for each graph. Under his direction, OpenAI’s ChatGPT and Codex developed the mathematical arguments, wrote the Lean proofs and verification scripts, ran the checks, searched the literature and prepared the manuscript. These checks were part of the same research process. No independent review is claimed.

The Hexagon deposit carries [HEX NOAI 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib-no-ai-training/1.0/). This guide grants no additional licence to the paper or proofs. Lean and Mathlib retain their own terms.

[Earlier work on convex polytopes](https://github.com/cedredany-cyber/winter-polytopes) · [Spatial rigidity](https://github.com/cedredany-cyber/spatial-rigidity-v4) · [All preprints](https://hexagonmath.org/users/user_a40399c6-9101-4e17-8327-a3421d6d1769)
