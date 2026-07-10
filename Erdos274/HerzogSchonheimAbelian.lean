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

public import Erdos274.ExactCovering
public import Erdos274.UnionBound

@[expose] public section

/-!
# The Herzog–Schönheim conjecture for finite abelian groups

We prove the Herzog–Schönheim conjecture (see `Erdos274.herzog_schonheim`) for
finite abelian groups, following a simplified Berger-Felzenbaum-Fraenkel
argument.

Strong induction on `|G|`.  Let `p` be the largest prime factor of `|G|`,
`s` the `p`-part of `|G|` and `P = ker (·^s)` the Sylow `p`-subgroup.  If
every part of the partition contains `P`, the partition descends to `G ⧸ P`
and the inductive hypothesis applies.  Otherwise let `𝒯₁` be the parts not
containing `P`; their union `U₁` is saturated for `G ⧸ P` (a `P`-fiber
meeting a full part lies inside it), so `|U₁| = s·|B₁|` with `B₁` the image
of `U₁` in `G ⧸ P`.  The union bound `sum_totient_le_ncard_iUnion` bounds
`|B₁|` from below by a totient sum, while distinctness of the part sizes
bounds `∑_{𝒯₁} |Hⱼ|` from above via a geometric series; the two bounds
contradict each other.

## Main result

* `Erdos274.herzog_schonheim_of_commGroup`: the Herzog–Schönheim conjecture
  for finite abelian groups.

*Reference:* Berger, Felzenbaum, and Fraenkel, "The Herzog-Schonheim conjecture
for finite nilpotent groups", Canadian Mathematical Bulletin 29 (1986), 329-333.
-/

namespace Erdos274

open Finset
open scoped Pointwise

universe u v

section Helpers

variable {G : Type*} [CommGroup G] [Finite G]

omit [Finite G] in
/-- Cosets absorb right multiplication by subgroup elements. -/
private lemma mul_mem_smul_coset {g y h : G} {H : Subgroup G}
    (hy : y ∈ g • (H : Set G)) (hh : h ∈ H) : y * h ∈ g • (H : Set G) := by
  rw [mem_leftCoset_iff] at hy ⊢
  simpa [mul_assoc] using H.mul_mem hy hh

omit [Finite G] in
/-- Descend an exact covering along the quotient by a subgroup contained in
every part. -/
private def quotientCovering {ι : Type*} [Fintype ι]
    (C : Group.ExactCovering G ι) (P : Subgroup G) (hfull : ∀ j, P ≤ C.parts j) :
    Group.ExactCovering (G ⧸ P) ι where
  parts j := (C.parts j).map (QuotientGroup.mk' P)
  reps j := QuotientGroup.mk (C.reps j)
  nonempty j := ⟨1, ((C.parts j).map (QuotientGroup.mk' P)).one_mem⟩
  disjoint := by
    have habs : ∀ (j : ι) (y x : G),
        y ∈ C.reps j • ((C.parts j : Subgroup G) : Set G) →
        (QuotientGroup.mk x : G ⧸ P) = QuotientGroup.mk y →
        x ∈ C.reps j • ((C.parts j : Subgroup G) : Set G) := by
      intro j y x hy hxy
      have h1 : y⁻¹ * x ∈ P := (QuotientGroup.eq).mp hxy.symm
      have := mul_mem_smul_coset hy (hfull j h1)
      simpa using this
    rintro i - j - hij
    refine Set.disjoint_left.mpr fun {c} hci hcj ↦ ?_
    have hci' : c ∈ (QuotientGroup.mk' P) '' (C.reps i •
        ((C.parts i : Subgroup G) : Set G)) := by
      rw [image_smul_coset]
      exact hci
    have hcj' : c ∈ (QuotientGroup.mk' P) '' (C.reps j •
        ((C.parts j : Subgroup G) : Set G)) := by
      rw [image_smul_coset]
      exact hcj
    obtain ⟨x, hx, hcx⟩ := hci'
    obtain ⟨y, hy, hcy⟩ := hcj'
    have hx' : x ∈ C.reps j • ((C.parts j : Subgroup G) : Set G) :=
      habs j y x hy (by rw [show (QuotientGroup.mk x : G ⧸ P) =
        (QuotientGroup.mk' P) x from rfl, hcx, ← hcy]; rfl)
    exact Set.disjoint_left.mp
      (C.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) hx hx'
  covers := by
    rw [Set.eq_univ_iff_forall]
    intro c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    have hx : x ∈ ⋃ j, C.reps j • ((C.parts j : Subgroup G) : Set G) :=
      C.covers ▸ Set.mem_univ x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    show QuotientGroup.mk x ∈ (QuotientGroup.mk (C.reps j) : G ⧸ P) •
      (((C.parts j).map (QuotientGroup.mk' P) : Subgroup (G ⧸ P)) :
        Set (G ⧸ P))
    rw [show (QuotientGroup.mk (C.reps j) : G ⧸ P) =
        (QuotientGroup.mk' P) (C.reps j) from rfl, ← image_smul_coset]
    exact ⟨x, hj, rfl⟩

end Helpers

/-- **Herzog–Schönheim for finite abelian groups**, auxiliary induction form,
phrased with subgroup cardinalities. -/
private theorem hs_comm_aux :
    ∀ (n : ℕ) (G : Type u) [CommGroup G] [Finite G], Nat.card G = n →
      ∀ (ι : Type v) [Fintype ι], 1 < Fintype.card ι →
      ∀ (C : Group.ExactCovering G ι),
      ∃ i j, i ≠ j ∧ Nat.card (C.parts i) = Nat.card (C.parts j) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn ι _ hι C
    classical
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective fun j ↦ Nat.card (C.parts j) := fun i j hij ↦
      by_contra fun hne ↦ hcon i j hne hij
    have hnpos : 0 < n := hn ▸ Nat.card_pos
    obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card hι
    -- `|G| ≥ 2`: two disjoint nonempty cosets cannot fit in a point.
    have hn2 : 2 ≤ n := by
      by_contra h
      have hone : Nat.card G = 1 := by omega
      haveI := (Nat.card_eq_one_iff_unique.mp hone).1
      have h1 : C.reps i₀ ∈ C.reps i₀ • ((C.parts i₀ : Subgroup G) : Set G) :=
        ⟨1, (C.parts i₀).one_mem, mul_one _⟩
      have h2 : C.reps i₀ ∈ C.reps j₀ • ((C.parts j₀ : Subgroup G) : Set G) :=
        ⟨1, (C.parts j₀).one_mem, Subsingleton.elim _ _⟩
      exact Set.disjoint_left.mp
        (C.disjoint (Set.mem_univ i₀) (Set.mem_univ j₀) hij₀) h1 h2
    -- Split off the largest prime factor.
    have hn0 : n ≠ 0 := by omega
    have hpne : n.primeFactors.Nonempty :=
      Nat.nonempty_primeFactors.mpr (by omega)
    set p := n.primeFactors.max' hpne with hp_def
    have hp : p.Prime :=
      Nat.prime_of_mem_primeFactors (n.primeFactors.max'_mem hpne)
    have hp_dvd : p ∣ n :=
      Nat.dvd_of_mem_primeFactors (n.primeFactors.max'_mem hpne)
    have hpmax : ∀ q ∈ n.primeFactors, q ≤ p := fun q hq ↦
      n.primeFactors.le_max' q hq
    set l := n.factorization p with hl_def
    set s := p ^ l with hs_def
    set t := ordCompl[p] n with ht_def
    have hst : s * t = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hco : s.Coprime t :=
      Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hn0)
    have hs1 : 1 < s :=
      Nat.one_lt_pow (hp.factorization_pos_of_dvd hn0 hp_dvd).ne' hp.one_lt
    have ht_pos : 0 < t := Nat.ordCompl_pos p hn0
    have ht_lt : t < n := by
      rw [← hst]
      calc t = 1 * t := (one_mul t).symm
        _ < s * t := Nat.mul_lt_mul_of_lt_of_le hs1 le_rfl ht_pos
    set P := (powMonoidHom s : G →* G).ker with hP_def
    have hcardP : Nat.card P = s := card_ker_powMonoidHom (hn ▸ hst) hco
    haveI : Fintype (G ⧸ P) := Fintype.ofFinite _
    have hcardGP : Nat.card (G ⧸ P) = t :=
      card_quotient_ker_powMonoidHom (hn ▸ hst) hco
    -- Per-part data: `|H j| = p ^ a j * m j`.
    set m : ι → ℕ := fun j ↦ Nat.card ((C.parts j).map (QuotientGroup.mk' P))
      with hm_def
    set 𝔞 : ι → ℕ := fun j ↦ Nat.card (C.parts j ⊓ P : Subgroup G) with h𝔞_def
    have hsplitj : ∀ j, 𝔞 j * m j = Nat.card (C.parts j) := fun j ↦
      card_inf_mul_card_map (C.parts j) P
    have h𝔞_dvd : ∀ j, 𝔞 j ∣ p ^ l := fun j ↦ by
      have h := Subgroup.card_dvd_of_le
        (inf_le_right : C.parts j ⊓ P ≤ P)
      rwa [hcardP] at h
    choose a ha_le ha_eq using fun j ↦ (Nat.dvd_prime_pow hp).mp (h𝔞_dvd j)
    have hm_dvd : ∀ j, m j ∣ t := fun j ↦ by
      have h := Subgroup.card_subgroup_dvd_card
        ((C.parts j).map (QuotientGroup.mk' P))
      rwa [hcardGP] at h
    have hm_pos : ∀ j, 0 < m j := fun _ ↦ Nat.card_pos
    have hm_fac : ∀ j, ∀ q ∈ (m j).primeFactors, q ≤ p - 1 := by
      intro j q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      obtain ⟨-, hq_dvd, -⟩ := Nat.mem_primeFactors.mp hq
      have hqt : q ∣ t := hq_dvd.trans (hm_dvd j)
      have htn : t ∣ n := Nat.ordCompl_dvd n p
      have hdvd_n : q ∣ n := dvd_trans hqt htn
      have hqn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hqp, hdvd_n, hn0⟩
      have hqne : q ≠ p := by
        rintro rfl
        exact Nat.not_dvd_ordCompl hp hn0 hqt
      have := hpmax q hqn
      omega
    -- "Full" parts contain `P`.
    have hfull_iff : ∀ j, P ≤ C.parts j ↔ 𝔞 j = s := by
      intro j
      constructor
      · intro hle
        have : C.parts j ⊓ P = P := inf_eq_right.mpr hle
        rw [h𝔞_def]
        simp only [this, hcardP]
      · intro heq
        have h1 : (C.parts j ⊓ P : Subgroup G) = P :=
          Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hcardP, ← heq])
        rw [← h1]
        exact inf_le_left
    set 𝒯 : Finset ι := univ.filter (fun j ↦ ¬ P ≤ C.parts j) with h𝒯_def
    rcases 𝒯.eq_empty_or_nonempty with h𝒯 | h𝒯
    -- Case A: every part contains `P`; descend to `G ⧸ P`.
    · have hfull : ∀ j, P ≤ C.parts j := by
        intro j
        by_contra h
        exact absurd (h𝒯 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          (Finset.notMem_empty j)
      obtain ⟨i, j, hij, hcards⟩ := ih t ht_lt (G ⧸ P) hcardGP ι hι
        (quotientCovering C P hfull)
      refine absurd (hinj ?_) hij
      change Nat.card (C.parts i) = Nat.card (C.parts j)
      calc Nat.card (C.parts i) = 𝔞 i * m i := (hsplitj i).symm
        _ = s * m i := by rw [(hfull_iff i).mp (hfull i)]
        _ = s * m j := by rw [show m i = m j from hcards]
        _ = 𝔞 j * m j := by rw [(hfull_iff j).mp (hfull j)]
        _ = Nat.card (C.parts j) := hsplitj j
    -- Case B: some part misses `P`; count `U₁` two ways.
    · obtain ⟨j₁, hj₁⟩ := h𝒯
      haveI : Nonempty {j // j ∈ 𝒯} := ⟨⟨j₁, hj₁⟩⟩
      -- Non-full parts have `a j < l`.
      have ha_lt : ∀ j ∈ 𝒯, a j < l := by
        intro j hj
        have hnfull : ¬ P ≤ C.parts j := (Finset.mem_filter.mp hj).2
        rcases Nat.lt_or_ge (a j) l with h | h
        · exact h
        · exact absurd ((hfull_iff j).mpr
            (by rw [ha_eq j, le_antisymm (ha_le j) h])) hnfull
      set U₁ : Set G := ⋃ j : {j // j ∈ 𝒯},
        C.reps j • ((C.parts (j : ι) : Subgroup G) : Set G) with hU₁_def
      -- `U₁` is a union of whole `P`-fibers.
      have hsat : ∀ x ∈ U₁, ∀ y : G,
          (QuotientGroup.mk y : G ⧸ P) = QuotientGroup.mk x → y ∈ U₁ := by
        intro x hx y hxy
        have hy : y ∈ ⋃ j, C.reps j • ((C.parts j : Subgroup G) : Set G) :=
          C.covers ▸ Set.mem_univ y
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
        obtain ⟨⟨j, hj⟩, hxj⟩ := Set.mem_iUnion.mp hx
        by_cases hfk : P ≤ C.parts k
        · exfalso
          have h1 : y⁻¹ * x ∈ P := (QuotientGroup.eq).mp hxy
          have h2 : x ∈ C.reps k • ((C.parts k : Subgroup G) : Set G) := by
            have := mul_mem_smul_coset hk (hfk h1)
            simpa using this
          have hjk : j = k := by
            by_contra hne
            exact Set.disjoint_left.mp
              (C.disjoint (Set.mem_univ j) (Set.mem_univ k) hne) hxj h2
          exact ((Finset.mem_filter.mp hj).2) (hjk ▸ hfk)
        · exact Set.mem_iUnion.mpr
            ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hfk⟩⟩, hk⟩
      set B₁ : Set (G ⧸ P) := QuotientGroup.mk '' U₁ with hB₁_def
      -- (4): `|U₁| = s * |B₁|`.
      have h4 : U₁.ncard = s * B₁.ncard := by
        rw [hB₁_def, ← hcardP]
        exact ncard_eq_card_mul_ncard_image hsat
      -- `|U₁| = ∑_{j ∈ 𝒯} |H j|`.
      have hdisj₁ : (Set.univ : Set {j // j ∈ 𝒯}).PairwiseDisjoint
          (fun j ↦ C.reps j • ((C.parts (j : ι) : Subgroup G) : Set G)) := by
        rintro ⟨i, hi⟩ - ⟨j, hj⟩ - hij
        exact C.disjoint (Set.mem_univ i) (Set.mem_univ j) (by simpa using hij)
      have hUsum : U₁.ncard = ∑ j ∈ 𝒯, Nat.card (C.parts j) := by
        rw [hU₁_def, Set.ncard_iUnion_of_finite (fun j ↦ Set.toFinite _)
          (Set.pairwise_univ.mp hdisj₁), finsum_eq_sum_of_fintype,
          ← Finset.sum_coe_sort 𝒯]
        exact Finset.sum_congr rfl fun j _ ↦ ncard_smul_coset _ _
      -- (6): the union bound in `G ⧸ P`.
      have hB₁_eq : B₁ = ⋃ j : {j // j ∈ 𝒯},
          (QuotientGroup.mk (C.reps j) : G ⧸ P) •
            (((C.parts (j : ι)).map (QuotientGroup.mk' P) :
              Subgroup (G ⧸ P)) : Set (G ⧸ P)) := by
        rw [hB₁_def, hU₁_def, Set.image_iUnion]
        exact Set.iUnion_congr fun j ↦ image_smul_coset (QuotientGroup.mk' P) _ _
      have h6 : ∑ d ∈ 𝒯.biUnion (fun j ↦ (m j).divisors), d.totient ≤
          B₁.ncard := by
        have h := sum_totient_le_ncard_iUnion
          (fun j : {j // j ∈ 𝒯} ↦ (QuotientGroup.mk (C.reps j) : G ⧸ P))
          (fun j : {j // j ∈ 𝒯} ↦ (C.parts (j : ι)).map (QuotientGroup.mk' P))
        rw [biUnion_subtype_univ 𝒯 (fun j ↦ (m j).divisors)] at h
        rw [hB₁_eq]
        exact h
      set Φ := ∑ d ∈ 𝒯.biUnion (fun j ↦ (m j).divisors), d.totient with hΦ_def
      have hΦ1 : 1 ≤ Φ := by
        have h1D : 1 ∈ 𝒯.biUnion (fun j ↦ (m j).divisors) :=
          Finset.mem_biUnion.mpr ⟨j₁, hj₁,
            Nat.one_mem_divisors.mpr (hm_pos j₁).ne'⟩
        calc 1 = Nat.totient 1 := Nat.totient_one.symm
          _ ≤ Φ := Finset.single_le_sum (fun d _ ↦ Nat.zero_le _) h1D
      -- (5): the geometric-series bound from distinct part sizes.
      have h5 : (p - 1) * ∑ j ∈ 𝒯, Nat.card (C.parts j) ≤
          (s - 1) * ∑ m' ∈ 𝒯.image m, m' := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (fun j hj ↦ Finset.mem_image_of_mem m hj)
          (fun j ↦ Nat.card (C.parts j)), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun m' hm' ↦ ?_
        have hfib_eq : ∀ j ∈ 𝒯.filter (fun j ↦ m j = m'),
            Nat.card (C.parts j) = p ^ a j * m' := by
          intro j hj
          obtain ⟨-, hjm⟩ := Finset.mem_filter.mp hj
          rw [← hsplitj j, ha_eq j, hjm]
        rw [Finset.sum_congr rfl hfib_eq, ← Finset.sum_mul]
        have hainj : ∀ x ∈ 𝒯.filter (fun j ↦ m j = m'),
            ∀ y ∈ 𝒯.filter (fun j ↦ m j = m'), a x = a y → x = y := by
          intro x hx y hy hxy
          obtain ⟨-, hxm⟩ := Finset.mem_filter.mp hx
          obtain ⟨-, hym⟩ := Finset.mem_filter.mp hy
          refine hinj (?_ : Nat.card (C.parts x) = Nat.card (C.parts y))
          rw [← hsplitj x, ← hsplitj y, ha_eq x, ha_eq y, hxy, hxm, hym]
        have hsum_a : ∑ j ∈ 𝒯.filter (fun j ↦ m j = m'), p ^ a j =
            ∑ c ∈ (𝒯.filter (fun j ↦ m j = m')).image a, p ^ c := by
          rw [Finset.sum_image hainj]
        have hgeom : ∑ c ∈ (𝒯.filter (fun j ↦ m j = m')).image a, p ^ c ≤
            ∑ c ∈ Finset.range l, p ^ c := by
          refine Finset.sum_le_sum_of_subset fun c hc ↦ ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
          exact Finset.mem_range.mpr (ha_lt j (Finset.mem_filter.mp hj).1)
        have hgeom_id : (p - 1) * ∑ c ∈ Finset.range l, p ^ c = s - 1 := by
          have h := geom_sum_mul_add (p - 1) l
          rw [Nat.sub_add_cancel (show 1 ≤ p from hp.pos), mul_comm] at h
          omega
        calc (p - 1) * ((∑ j ∈ 𝒯.filter (fun j ↦ m j = m'), p ^ a j) * m')
            = ((p - 1) * ∑ j ∈ 𝒯.filter (fun j ↦ m j = m'), p ^ a j) * m' := by
              ring
          _ ≤ ((p - 1) * ∑ c ∈ Finset.range l, p ^ c) * m' := by
              refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
              rw [hsum_a]
              exact hgeom
          _ = (s - 1) * m' := by rw [hgeom_id]
      -- (7): `m' ≤ (p-1)·φ(m')`, summed over the distinct values.
      have h7 : ∑ m' ∈ 𝒯.image m, m' ≤ (p - 1) * Φ := by
        have h71 : ∀ m' ∈ 𝒯.image m, m' ≤ (p - 1) * m'.totient := by
          intro m' hm'
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm'
          exact le_mul_totient (hm_pos j) (by have := hp.two_le; omega) (hm_fac j)
        have hsub : 𝒯.image m ⊆ 𝒯.biUnion (fun j ↦ (m j).divisors) := by
          intro m' hm'
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm'
          exact Finset.mem_biUnion.mpr ⟨j, hj,
            Nat.mem_divisors.mpr ⟨dvd_rfl, (hm_pos j).ne'⟩⟩
        calc ∑ m' ∈ 𝒯.image m, m'
            ≤ ∑ m' ∈ 𝒯.image m, (p - 1) * m'.totient := Finset.sum_le_sum h71
          _ = (p - 1) * ∑ m' ∈ 𝒯.image m, m'.totient := by
              rw [Finset.mul_sum]
          _ ≤ (p - 1) * Φ := Nat.mul_le_mul_left _
              (Finset.sum_le_sum_of_subset hsub)
      -- Chain the bounds into `s ≤ s - 1`.
      have hchain : (p - 1) * (s * Φ) ≤ (p - 1) * ((s - 1) * Φ) := by
        calc (p - 1) * (s * Φ)
            ≤ (p - 1) * (s * B₁.ncard) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h6)
          _ = (p - 1) * U₁.ncard := by rw [h4]
          _ = (p - 1) * ∑ j ∈ 𝒯, Nat.card (C.parts j) := by rw [hUsum]
          _ ≤ (s - 1) * ∑ m' ∈ 𝒯.image m, m' := h5
          _ ≤ (s - 1) * ((p - 1) * Φ) := Nat.mul_le_mul_left _ h7
          _ = (p - 1) * ((s - 1) * Φ) := by ring
      have hp1 : 0 < p - 1 := by have := hp.two_le; omega
      have hfinal : s * Φ ≤ (s - 1) * Φ :=
        Nat.le_of_mul_le_mul_left hchain hp1
      have : s ≤ s - 1 := Nat.le_of_mul_le_mul_right hfinal (by omega)
      omega

/-- **Herzog–Schönheim for finite abelian groups**, cardinality form: in a
partition of a finite abelian group into more than one coset, two of the
subgroups have the same cardinality.  This matches the upstream
formal-conjectures statement `erdos_274.variants.abelian`. -/
theorem exists_card_parts_eq_of_commGroup {G : Type u} [CommGroup G] [Finite G]
    {ι : Type v} [Fintype ι] (hι : 1 < Fintype.card ι)
    (C : Group.ExactCovering G ι) :
    ∃ i j, i ≠ j ∧ Nat.card (C.parts i) = Nat.card (C.parts j) :=
  hs_comm_aux (Nat.card G) G rfl ι hι C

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
