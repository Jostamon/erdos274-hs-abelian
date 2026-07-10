/-
Copyright 2026 Murali Menon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos274.HerzogSchonheimAbelian
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Erdős Problem 274, abelian case: `erdos_274.variants.abelian`

A proof of the Herzog–Schönheim conjecture for finite abelian groups, stated
exactly as `Erdos274.erdos_274.variants.abelian` in the Formal Conjectures
repository (`FormalConjectures/ErdosProblems/274.lean`):
<https://github.com/google-deepmind/formal-conjectures>

*References:*
* [erdosproblems.com/274](https://www.erdosproblems.com/274)
* [Wikipedia](https://en.wikipedia.org/wiki/Herzog%E2%80%93Sch%C3%B6nheim_conjecture)
-/

open scoped Pointwise Cardinal

namespace Erdos274

/--
If `G` is a finite abelian group then there cannot exist an exact covering of `G` by more
than one cosets of different sizes? (i.e. each element is contained in exactly one
of the cosets.)
-/
theorem erdos_274.variants.abelian {G : Type*} [Fintype G] [CommGroup G]
    (_hG : 1 < Fintype.card G) {ι : Type*} [Fintype ι] (P : Group.ExactCovering G ι)
    (hι : 1 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ #(P.parts i) = #(P.parts j) := by
  obtain ⟨i, j, hij, hcard⟩ := exists_card_parts_eq_of_commGroup hι P
  refine ⟨i, j, hij, ?_⟩
  haveI : Fintype (P.parts i) := Fintype.ofFinite _
  haveI : Fintype (P.parts j) := Fintype.ofFinite _
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype]
  simpa [Nat.card_eq_fintype_card] using hcard

attribute [nolint unusedArguments] erdos_274.variants.abelian

end Erdos274
