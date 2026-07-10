/-
Copyright 2026 Murali Menon.

The `Group.ExactCovering` structure below is adapted from the Formal
Conjectures project, https://github.com/google-deepmind/formal-conjectures
(FormalConjectures/ErdosProblems/274.lean),
Copyright 2025 The Formal Conjectures Authors, Apache License 2.0.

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

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Exact coverings by cosets

A finite partition of a group into left cosets of subgroups.
-/

open scoped Pointwise

namespace Group

/-- An exact covering of a group `G` is a finite collection of subgroups
`H i` with representatives `g i` such that the cosets `g i • H i` are pairwise
disjoint and cover `G`. -/
structure ExactCovering (G : Type*) [Group G] (ι : Type*) [Fintype ι] where
  /-- The subgroups whose cosets form the partition. -/
  parts : ι → Subgroup G
  /-- A representative for each coset. -/
  reps : ι → G
  /-- Each part is nonempty. This field is redundant for subgroups, but retained
  for compatibility with the Formal Conjectures problem statement. -/
  nonempty (i : ι) : (parts i : Set G).Nonempty
  /-- The cosets are pairwise disjoint. -/
  disjoint : (Set.univ (α := ι)).PairwiseDisjoint fun i ↦ reps i • (parts i : Set G)
  /-- The cosets cover the whole group. -/
  covers : ⋃ i, reps i • (parts i : Set G) = Set.univ

namespace ExactCovering

variable {G ι : Type*} [Group G] [Fintype ι] (P : ExactCovering G ι)

/-- Every element of `G` lies in one of the cosets of an exact covering. -/
lemma exists_mem (x : G) : ∃ i, x ∈ P.reps i • (P.parts i : Set G) := by
  simpa [← Set.mem_iUnion] using P.covers ▸ Set.mem_univ x

end ExactCovering

end Group
