# Erdős Problem 274 — the finite abelian case, in Lean 4

[![CI](https://github.com/Jostamon/erdos274-hs-abelian/actions/workflows/ci.yml/badge.svg)](https://github.com/Jostamon/erdos274-hs-abelian/actions/workflows/ci.yml)

A formal proof of the [Herzog–Schönheim conjecture](https://en.wikipedia.org/wiki/Herzog%E2%80%93Sch%C3%B6nheim_conjecture)
for **finite abelian groups** ([Erdős Problem 274](https://www.erdosproblems.com/274)):
if a finite abelian group is partitioned into more than one coset of subgroups,
then two of the cosets have the same size.

The main result, `Erdos274.erdos_274.variants.abelian` in
[`Erdos274/Main.lean`](Erdos274/Main.lean), states the theorem exactly as in the
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
repository (`FormalConjectures/ErdosProblems/274.lean`), and is proved with no
`sorry` and no extra axioms.

The proof follows a simplified Berger–Felzenbaum–Fraenkel argument
(*The Herzog-Schönheim conjecture for finite nilpotent groups*, Canad. Math.
Bull. 29 (1986), 329–333) by strong induction on the group order; see the
module docstring of
[`Erdos274/HerzogSchonheimAbelian.lean`](Erdos274/HerzogSchonheimAbelian.lean)
for an outline.

## Building

Requires [elan](https://leanprover-community.github.io/get_started.html).

```
lake exe cache get
lake build
```

Toolchain: Lean 4 `v4.27.0`, Mathlib `v4.27.0`.

## License

Apache 2.0. The `Group.ExactCovering` definition is adapted from the
Formal Conjectures project (Apache 2.0).
