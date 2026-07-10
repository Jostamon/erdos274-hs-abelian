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
public import Mathlib.GroupTheory.QuotientGroup.Basic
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

section Quotient

variable {G ι : Type*} [Group G] [Fintype ι] (P : ExactCovering G ι)

/-- Cosets absorb right multiplication by subgroup elements. -/
private lemma mul_mem_smul_coset {g y h : G} {H : Subgroup G}
    (hy : y ∈ g • (H : Set G)) (hh : h ∈ H) : y * h ∈ g • (H : Set G) := by
  rw [mem_leftCoset_iff] at hy ⊢
  simpa [mul_assoc] using H.mul_mem hy hh

/-- A monoid hom maps a coset onto a coset of the image subgroup. -/
private lemma image_smul_coset {G' : Type*} [Group G'] (f : G →* G') (x : G)
    (L : Subgroup G) :
    f '' (x • (L : Set G)) = f x • ((L.map f : Subgroup G') : Set G') := by
  rw [Set.image_smul_distrib, Subgroup.coe_map]

/-- Descend an exact covering to a quotient by a subgroup contained in every
part. -/
def quotient (N : Subgroup G) [N.Normal] (hfull : ∀ j, N ≤ P.parts j) :
    ExactCovering (G ⧸ N) ι where
  parts j := (P.parts j).map (QuotientGroup.mk' N)
  reps j := QuotientGroup.mk (P.reps j)
  nonempty j := ⟨1, ((P.parts j).map (QuotientGroup.mk' N)).one_mem⟩
  disjoint := by
    have habs : ∀ (j : ι) (y x : G),
        y ∈ P.reps j • ((P.parts j : Subgroup G) : Set G) →
        (QuotientGroup.mk x : G ⧸ N) = QuotientGroup.mk y →
        x ∈ P.reps j • ((P.parts j : Subgroup G) : Set G) := by
      intro j y x hy hxy
      have h1 : y⁻¹ * x ∈ N := (QuotientGroup.eq).mp hxy.symm
      have := mul_mem_smul_coset hy (hfull j h1)
      simpa using this
    rintro i - j - hij
    refine Set.disjoint_left.mpr fun {c} hci hcj ↦ ?_
    have hci' : c ∈ (QuotientGroup.mk' N) '' (P.reps i •
        ((P.parts i : Subgroup G) : Set G)) := by
      rw [image_smul_coset]
      exact hci
    have hcj' : c ∈ (QuotientGroup.mk' N) '' (P.reps j •
        ((P.parts j : Subgroup G) : Set G)) := by
      rw [image_smul_coset]
      exact hcj
    obtain ⟨x, hx, hcx⟩ := hci'
    obtain ⟨y, hy, hcy⟩ := hcj'
    have hx' : x ∈ P.reps j • ((P.parts j : Subgroup G) : Set G) :=
      habs j y x hy (by rw [show (QuotientGroup.mk x : G ⧸ N) =
        (QuotientGroup.mk' N) x from rfl, hcx, ← hcy]; rfl)
    exact Set.disjoint_left.mp
      (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) hx hx'
  covers := by
    rw [Set.eq_univ_iff_forall]
    intro c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    have hx : x ∈ ⋃ j, P.reps j • ((P.parts j : Subgroup G) : Set G) :=
      P.covers ▸ Set.mem_univ x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    show QuotientGroup.mk x ∈ (QuotientGroup.mk (P.reps j) : G ⧸ N) •
      (((P.parts j).map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) :
        Set (G ⧸ N))
    rw [show (QuotientGroup.mk (P.reps j) : G ⧸ N) =
        (QuotientGroup.mk' N) (P.reps j) from rfl, ← image_smul_coset]
    exact ⟨x, hj, rfl⟩

end Quotient

end ExactCovering

end Group
