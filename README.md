# -K-NOT_THEORY
SS and CC picks up a few knots again.

## The knot 5₂ needs 36 steps on the cubic lattice

- **Interactive edition** (the paper with full proofs and interactive 3D figures):
  <https://srinjoysom11.github.io/-K-NOT_THEORY/site/>, published from
  [`research/exact/site/`](research/exact/site/) by the `pages` workflow on `main`.
  To read it locally: `python3 -m http.server -d research/exact` and open
  <http://localhost:8000/site/>.
- **Paper (PDF, arXiv format):** [`research/exact/paper/len52.pdf`](research/exact/paper/len52.pdf)
  (source `len52.tex`).
- **Lean formalisation:** [`research/exact/lean/Len52/`](research/exact/lean/Len52/) (main theorem
  `no_short` in `Main.lean`).
- **Computation record:** [`research/exact/out/lean/COMPCERT.txt`](research/exact/out/lean/COMPCERT.txt);
  how to check it: [`research/exact/HANDOFF.md`](research/exact/HANDOFF.md).

## Licence

Code is MIT-licensed; papers, figures, documentation and data are CC BY 4.0. Third-party files keep
their own terms. See [LICENSE](LICENSE).
