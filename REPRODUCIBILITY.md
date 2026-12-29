# Reproducing the Lean checks

[Daniel Kanaan, Hexagon 2612.11401v1](https://hexagonmath.org/2612.11401v1) · Section 7 · Lean and Mathlib 4.36.0 · [Guide en français](README.fr.md)

## 1. Obtain the exact supplement

Save [the named ZIP](https://github.com/cedredany-cyber/fibonacci-frameworks/releases/download/v1.0.0/Kanaan-Fibonacci-Lean-v1.zip) and [SHA256SUMS.txt](SHA256SUMS.txt) in the same clean directory. Compare the following digest independently with page 14 of the [PDF](https://hexagonmath.org/pdf/2612.11401v1).

```text
3ceb85a3e026d332737d0495bc7797850e5076bc1ef4c1731784979d7991d11b  Kanaan-Fibonacci-Lean-v1.zip
```

Alternatively, unpack the [Hexagon sources](https://hexagonmath.org/src/2612.11401v1/files) in a fresh directory and run `python3 -IB anc/restore.py` from the directory containing `anc`. The Fibonacci ZIP uses compression. A different zlib version may produce different ZIP bytes. If that happens, compare the individual file digests reported by the script and use the named release asset for an exact archive comparison.

## 2. Verify and extract

Run each command in order and stop if a check fails. The examples use a POSIX shell and GNU tools.

```sh
sha256sum -c SHA256SUMS.txt
unzip Kanaan-Fibonacci-Lean-v1.zip -d fibonacci-frameworks-v1
cd fibonacci-frameworks-v1
sha256sum -c SHA256SUMS
```

## 3. Replay the checks

Use Linux x86-64, Python 3.10 or later, Git, elan and Lean 4.36.0. The Python driver uses the standard library. Run the following in the extracted directory, with a fresh sibling directory available for Mathlib.

```sh
export FIB="$PWD"
cd ..
git clone --branch v4.36.0 --depth 1 https://github.com/leanprover-community/mathlib4.git mathlib-fibonacci
cd mathlib-fibonacci
cmp lake-manifest.json "$FIB/lake-manifest.json"
lake exe cache get
FIB_JOBS=4 lake env python3 -IB "$FIB/reproduce.py"
```

The driver checks the source hashes, compiles all 120 local modules with warnings treated as errors, runs `leanchecker` and checks axiom dependencies. `KernelReplay.lean` replays the local declarations using the external dependencies. Look for `120 modules, 2489 declarations.` and `Kernel replay complete`. See `logs/Rebuild.log` and `environment.txt`. Compilation order may vary.

Compare `FibAffine.Canonical.paper` in `Lean/Referee.lean` with Theorem 1 and the relabelling explained in Section 7. The reported dependencies of the theorem are `propext`, `Classical.choice` and `Quot.sound`.

## 4. Interpret the result

File hashes identify the exact inputs. A successful Lean run checks the formal statements with the stated dependencies. Readers should compare the definitions and hypotheses with Section 7 of the paper. Priority claims and the correspondence between the mathematical text and the encoding require separate assessment.
