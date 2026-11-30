# Archive: "The knot 5_2 needs 36 steps on the cubic lattice"

This branch is a frozen copy of the files that the paper cites. It contains nothing else. The paper
(`research/exact/paper/len52.pdf`, source `len52.tex`) links every Lean name, every record of the
computation and every script it quotes to a file of the first commit of this branch: the name or path
itself, printed in orange, is the link, and the link carries the commit hash, so it cannot change.

Files are at the same paths as in the main repository.

| path | what it is |
|---|---|
| `research/exact/lean/` | the Lean 4.25.0 development `Len52` (no Mathlib). `Len52/Main.lean` has `no_short`; `Spec.lean` the definitions (`IsPolygon`, `Survive`, `KnotClass`); `Statement.lean` `TopHyp`; `Search.lean` the search program and `SearchProof.lean` its completeness; `NormalForm.lean` and `NF/` the normal form; `Diagram.lean` the diagrams; `Coloring.lean` the certificates and the 36-step polygon; `Cert.lean` `CompCert`; `PD.lean` and `Figure.lean` the PD codes. `CheckMain.lean` is the executable `checkpart` |
| `research/exact/lean42/` | the follow-up development `Lean42` (Lean 4.25.2 and Mathlib): `Knot.lean` has `knotClass`, `Delta.lean` the Delta-moves and their equivalence |
| `research/exact/out/lean/parts/` | the output and the log of each of the 1358 parts of the computation, and the runs of the C++ program that they were compared with |
| `research/exact/out/lean/gha_runs/` | the archived job logs of the GitHub runs |
| `research/exact/out/lean/COMPCERT.txt` | the result of `verify_comp.py`: the table of the paper, part by part |
| `research/exact/formal/` | `verify_comp.py` (re-checks all 1358 parts), the independent Python checks, `PROOF_RIGOROUS.md` |
| `research/exact/enum.cpp` | the C++ implementation of the search, used as the second implementation |
| `.github/workflows/lean-enum.yml`, `lean-proof.yml` | the workflows that ran the computation and that rebuild the Lean proof |
| `LICENSE` | MIT for code, CC BY 4.0 for the paper and data |
| `MANIFEST.sha256` | the SHA-256 of every file of the first archive commit |

The second commit of this branch adds the paper (`research/exact/paper/`: TeX source, bibliography, figures
and the scripts that draw them, PDF). The links of the paper point to the first commit,
`3f1ccefff59996486b93a2e10ce981a663ead563`, which has everything they refer to; the paper cannot be part of
the commit that it names. To check a link, compare the file with `MANIFEST.sha256` (this file, `ARCHIVE.md`, was edited after the manifest was made).

## What to run

All three need the full git history of this branch (`git fetch --unshallow` in a shallow clone), because
the GitHub runs are identified by their commits.

1. The Lean proof: `cd research/exact/lean && lake build Len52`, with Lean 4.25.0 from
   <https://github.com/leanprover/lean4/releases/tag/v4.25.0>. Then `#print axioms Len52.no_short` prints
   `propext`, `Classical.choice`, `Quot.sound`.
2. The computation: `python3 research/exact/formal/verify_comp.py` prints `COMPCERT ... HOLDS` when all
   1358 parts are accepted. It rewrites `out/lean/COMPCERT.txt` and `out/lean/all_words.txt`.
3. Any single part: `cd research/exact/lean && lake build checkpart && .lake/build/bin/checkpart N R`,
   then compare the SHA-256 of its output with the log of that part in `out/lean/parts/`.

## Not included

Everything else in the repository: the searches for other knots and lengths, the other scripts, the
interactive web version, the notes and the data of other projects. The history of this branch is the
history of the repository (the GitHub runs are identified by commits in it), so those files remain
reachable in older commits.
