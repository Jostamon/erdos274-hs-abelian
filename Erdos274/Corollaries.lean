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

@[expose] public section

/-!
# Corollaries of the finite abelian Herzog–Schönheim proof

This module packages the index-based corollary of the main cardinality
theorem. The Formal Conjectures bridge remains in `Erdos274.Main`.
-/

namespace Erdos274

universe u v

/-- **The Herzog–Schönheim conjecture for finite abelian groups**: in a
partition of a finite abelian group into more than one coset, two of the
subgroups have the same index. -/
theorem herzog_schonheim_of_commGroup {G : Type u} [CommGroup G] [Finite G]
    {ι : Type v} [Fintype ι] (hι : 1 < Fintype.card ι)
    (C : Group.ExactCovering G ι) :
    ∃ i j, i ≠ j ∧ (C.parts i).index = (C.parts j).index := by
  obtain ⟨i, j, hij, hcards⟩ := exists_card_parts_eq_of_commGroup hι C
  refine ⟨i, j, hij, ?_⟩
  have hi := Subgroup.card_mul_index (C.parts i)
  have hj := Subgroup.card_mul_index (C.parts j)
  rw [hcards] at hi
  have hpos : 0 < Nat.card (C.parts j) := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpos (hi.trans hj.symm)

end Erdos274
