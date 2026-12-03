# Lean model of the Rust search, made by Aeneas

`U2rs/Types.lean` and `U2rs/Funs.lean` are generated (not committed; 600 KB). `U2rs/FunsExternal.lean` is
written by hand (committed): it is the template that Aeneas writes, with the 16 axioms left as they are.

Regenerate and build (needs the toolchain of `../../aeneas/SETUP.md`):

    cd research/exact/u2rs && ./aeneas.sh            # Rust -> Charon -> Aeneas -> lean/U2rs/
    cd lean && lake exe cache get && lake build      # first run downloads Mathlib v4.36.0

`lakefile.toml` requires the Aeneas Lean library from GitHub at commit bdd300b (subdirectory
`backends/lean`). To use a local checkout instead (as done in the cloud session), change the `require` to
`path = ".../aeneas-src/backends/lean"`.

`Axioms.lean` prints the axioms of the top-level functions; the output of 2026-12-03 is `axioms.txt`.
