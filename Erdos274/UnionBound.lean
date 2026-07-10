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

public import Erdos274.PrimaryPart
public import Erdos274.PhiBound

@[expose] public section

/-!
# The union bound for cosets in a finite abelian group

The key lemma of the simplified Berger-Felzenbaum-Fraenkel argument: for any
nonempty finite family of cosets
`gⱼHⱼ` in a finite abelian group,

  `∑_{d ∈ ⋃ⱼ divisors |Hⱼ|} φ(d) ≤ |⋃ⱼ gⱼHⱼ|`.

The proof is by strong induction on `|G|`: fiber the union over the cosets of
the `t`-torsion subgroup `Q` (where `|G| = s·t`, `s` the `p`-part for the
largest prime `p`), inject each fiber into `G ⧸ P` (`P` the `s`-torsion),
apply the inductive hypothesis there, and conclude with the totient
regrouping lemma `sum_totient_biUnion_le`.

*Reference:* Berger, Felzenbaum, and Fraenkel, "The Herzog-Schonheim conjecture
for finite nilpotent groups", Canadian Mathematical Bulletin 29 (1986), 329-333.
-/

namespace Erdos274

open Finset
open scoped Pointwise

universe u v

/-- Double-counting swap: weighting each `d ∈ D` by the number of indices `b`
whose finset `E b ⊆ D` contains it equals summing over the `E b`. -/
private theorem sum_mul_card_filter_eq_sum_sum {α β : Type*} [DecidableEq α] [Fintype β]
    (D : Finset α) (E : β → Finset α) (f : α → ℕ) (hE : ∀ b, E b ⊆ D) :
    ∑ d ∈ D, f d * (Finset.univ.filter fun b ↦ d ∈ E b).card =
      ∑ b : β, ∑ d ∈ E b, f d := by
  have h1 : ∀ d ∈ D, f d * (Finset.univ.filter fun b ↦ d ∈ E b).card =
      ∑ _b ∈ Finset.univ.filter fun b ↦ d ∈ E b, f d := by
    intro d _
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_comm' fun d b ↦ by
    constructor
    · rintro ⟨hd, hb⟩
      exact ⟨(Finset.mem_filter.mp hb).2, Finset.mem_univ b⟩
    · rintro ⟨hb, -⟩
      exact ⟨hE b hb, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩

/-- **The union bound (★)**, auxiliary induction form: in a finite abelian
group, the union of a nonempty finite family of cosets `gⱼHⱼ` has at least
`∑ φ(d)` elements, the sum over all divisors of all the `|Hⱼ|`. -/
private theorem sum_totient_le_ncard_iUnion_aux :
    ∀ (n : ℕ) (G : Type u) [CommGroup G] [Finite G], Nat.card G = n →
      ∀ (κ : Type v) [Fintype κ] [Nonempty κ] (g : κ → G) (H : κ → Subgroup G),
      ∑ d ∈ univ.biUnion (fun j ↦ (Nat.card (H j)).divisors), d.totient ≤
        (⋃ j, g j • ((H j : Subgroup G) : Set G)).ncard := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn κ _ _ g H
    classical
    -- Base case: the trivial group.
    have hnpos : 0 < n := hn ▸ Nat.card_pos
    rcases Nat.lt_or_ge n 2 with hn1 | hn1
    · have hHj : ∀ j : κ, Nat.card (H j) = 1 := fun j ↦ by
        have h1 : Nat.card (H j) ∣ n := hn ▸ Subgroup.card_subgroup_dvd_card (H j)
        have h2 : 0 < Nat.card (H j) := Nat.card_pos
        have h3 := Nat.le_of_dvd hnpos h1
        omega
      have hD : univ.biUnion (fun j ↦ (Nat.card (H j)).divisors) = {1} := by
        ext d
        simp [hHj, Nat.divisors_one, exists_const]
      rw [hD, Finset.sum_singleton, Nat.totient_one]
      have hne : (⋃ j, g j • ((H j : Subgroup G) : Set G)).Nonempty :=
        ⟨g (Classical.arbitrary κ), Set.mem_iUnion.mpr
          ⟨_, ⟨1, (H _).one_mem, mul_one _⟩⟩⟩
      exact (Set.ncard_pos (Set.toFinite _)).mpr hne
    -- Main step: split off the largest prime.
    have hn0 : n ≠ 0 := by omega
    have hpne : n.primeFactors.Nonempty :=
      Nat.nonempty_primeFactors.mpr (by omega)
    set p := n.primeFactors.max' hpne with hp_def
    have hp : p.Prime :=
      Nat.prime_of_mem_primeFactors (n.primeFactors.max'_mem hpne)
    have hp_dvd : p ∣ n :=
      Nat.dvd_of_mem_primeFactors (n.primeFactors.max'_mem hpne)
    set s := p ^ n.factorization p with hs_def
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
    set Q := (powMonoidHom t : G →* G).ker with hQ_def
    have hcardP : Nat.card P = s := card_ker_powMonoidHom (hn ▸ hst) hco
    have hcardQ : Nat.card Q = t :=
      card_ker_powMonoidHom (hn ▸ (mul_comm t s ▸ hst)) hco.symm
    have hPQ : P ⊓ Q = ⊥ := inf_ker_powMonoidHom_eq_bot hco
    haveI : Fintype (G ⧸ Q) := Fintype.ofFinite _
    have hcardGP : Nat.card (G ⧸ P) = t :=
      card_quotient_ker_powMonoidHom (hn ▸ hst) hco
    have hcardGQ : Nat.card (G ⧸ Q) = s :=
      card_quotient_ker_powMonoidHom (hn ▸ (mul_comm t s ▸ hst)) hco.symm
    -- Per-index data: `|H j| = m j * p ^ a j`.
    set m : κ → ℕ := fun j ↦ Nat.card (H j ⊓ Q : Subgroup G) with hm_def
    set 𝔞 : κ → ℕ := fun j ↦ Nat.card ((H j).map (QuotientGroup.mk' Q))
      with h𝔞_def
    have hsplitj : ∀ j, m j * 𝔞 j = Nat.card (H j) := fun j ↦
      card_inf_mul_card_map (H j) Q
    have hm_dvd : ∀ j, m j ∣ t := fun j ↦
      hcardQ ▸ Subgroup.card_dvd_of_le inf_le_right
    have hm_pos : ∀ j, 0 < m j := fun _ ↦ Nat.card_pos
    have hmp : ∀ j, ¬ p ∣ m j := fun j hdvd ↦
      Nat.not_dvd_ordCompl hp hn0 (hdvd.trans (hm_dvd j))
    have h𝔞_dvd : ∀ j, 𝔞 j ∣ p ^ n.factorization p := fun j ↦ by
      have h1 := Subgroup.card_subgroup_dvd_card ((H j).map (QuotientGroup.mk' Q))
      rwa [hcardGQ] at h1
    choose a ha_le ha_eq using fun j ↦ (Nat.dvd_prime_pow hp).mp (h𝔞_dvd j)
    -- Rewrite the divisor sum via `|H j| = m j * p ^ a j` and apply the
    -- totient regrouping bound.
    have hDrw : (univ.biUnion fun j ↦ (Nat.card (H j)).divisors) =
        univ.biUnion fun j ↦ (m j * p ^ a j).divisors := by
      refine Finset.biUnion_congr rfl fun j _ ↦ ?_
      rw [← hsplitj j, ha_eq j]
    rw [hDrw]
    refine le_trans (sum_totient_biUnion_le hp m a hmp hm_pos) ?_
    -- Count the union fiberwise over `G ⧸ Q`.
    rw [ncard_eq_sum_fiber_ncard (⋃ j, g j • ((H j : Subgroup G) : Set G)) Q]
    set U := ⋃ j, g j • ((H j : Subgroup G) : Set G) with hU_def
    set J : (G ⧸ Q) → Finset κ := fun c ↦ univ.filter
      (fun j ↦ ((g j • ((H j : Subgroup G) : Set G)) ∩
        QuotientGroup.mk ⁻¹' {c}).Nonempty) with hJ_def
    -- Per-fiber lower bound, from the inductive hypothesis in `G ⧸ P`.
    have hfib_bound : ∀ c : G ⧸ Q, (J c).Nonempty →
        ∑ d' ∈ (J c).biUnion (fun j ↦ (m j).divisors), d'.totient ≤
          (U ∩ QuotientGroup.mk ⁻¹' {c}).ncard := by
      intro c hc
      obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective c
      have hfibz : (QuotientGroup.mk ⁻¹' {c} : Set G) = z • (Q : Set G) := by
        rw [← hz]
        exact preimage_mk_singleton_eq Q z
      -- Each coset meets the fiber `z • Q` in a coset of `H j ⊓ Q`.
      have hxw : ∀ j : (J c), ∃ x, x ∈ (g j • ((H (j : κ) : Subgroup G) : Set G)) ∩
          QuotientGroup.mk ⁻¹' {c} := fun j ↦ (Finset.mem_filter.mp j.2).2
      choose x hx using hxw
      have hcoset : ∀ j : (J c),
          (g j • ((H (j : κ) : Subgroup G) : Set G)) ∩ z • (Q : Set G) =
            x j • ((H (j : κ) ⊓ Q : Subgroup G) : Set G) := fun j ↦ by
        refine smul_set_inter_smul_set_eq ?_
        have := hx j
        rwa [hfibz] at this
      -- Decompose the fiber intersection as a union over `J c`.
      have hUfib : U ∩ QuotientGroup.mk ⁻¹' {c} =
          ⋃ j : (J c), x j • ((H (j : κ) ⊓ Q : Subgroup G) : Set G) := by
        rw [hU_def, Set.iUnion_inter, hfibz]
        ext y
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨j, hy⟩
          have hj : j ∈ J c := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            ⟨y, by rwa [hfibz]⟩⟩
          exact ⟨⟨j, hj⟩, (hcoset ⟨j, hj⟩) ▸ hy⟩
        · rintro ⟨j, hy⟩
          exact ⟨j, (hcoset j).symm ▸ hy⟩
      rw [hUfib]
      -- Inject the fiber into `G ⧸ P`.
      have hsub : ∀ j : (J c), x j • ((H (j : κ) ⊓ Q : Subgroup G) : Set G) ⊆
          z • (Q : Set G) := fun j ↦ by
        rw [← hcoset j]
        exact Set.inter_subset_right
      have hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ P) (z • (Q : Set G)) :=
        injOn_mk_smul_coset_of_inf_eq_bot hPQ z
      have hinj' : Set.InjOn (QuotientGroup.mk : G → G ⧸ P)
          (⋃ j : (J c), x j • ((H (j : κ) ⊓ Q : Subgroup G) : Set G)) :=
        hinj.mono (Set.iUnion_subset hsub)
      rw [← Set.ncard_image_of_injOn hinj', Set.image_iUnion]
      -- The image is a union of cosets in `G ⧸ P`; apply the IH there.
      haveI : Nonempty (J c) := ⟨⟨hc.choose, hc.choose_spec⟩⟩
      have hIH := ih t ht_lt (G ⧸ P) hcardGP (J c)
        (fun j ↦ QuotientGroup.mk (x j))
        (fun j ↦ (H (j : κ) ⊓ Q).map (QuotientGroup.mk' P))
      -- Identify the summation sets and the union.
      have hmap_card : ∀ j : (J c),
          Nat.card ((H (j : κ) ⊓ Q).map (QuotientGroup.mk' P)) = m (j : κ) := by
        intro j
        refine card_map_mk'_of_inf_eq_bot ?_
        rw [eq_bot_iff, ← hPQ]
        exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
      -- The image union consists of cosets of the mapped subgroups.
      have hset : (⋃ j : (J c), (QuotientGroup.mk ''
            (x j • ((H (j : κ) ⊓ Q : Subgroup G) : Set G)) : Set (G ⧸ P))) =
          ⋃ j : (J c), QuotientGroup.mk (x j) •
            (((H (j : κ) ⊓ Q).map (QuotientGroup.mk' P) :
              Subgroup (G ⧸ P)) : Set (G ⧸ P)) :=
        Set.iUnion_congr fun j ↦ image_smul_coset (QuotientGroup.mk' P) (x j) _
      rw [hset]
      have hsum_eq : ∑ d' ∈ (J c).biUnion (fun j ↦ (m j).divisors), d'.totient =
          ∑ d' ∈ univ.biUnion (fun j : (J c) ↦
            (Nat.card ((H (j : κ) ⊓ Q).map (QuotientGroup.mk' P))).divisors),
            d'.totient := by
        congr 1
        rw [← biUnion_subtype_univ (J c) (fun j ↦ (m j).divisors)]
        exact (Finset.biUnion_congr rfl fun j _ ↦ by rw [hmap_card j]).symm
      rw [hsum_eq]
      exact hIH
    -- Pointwise bound: `p ^ sup` counts the fibers meeting the maximizing
    -- coset.
    have hpoint : ∀ d' ∈ univ.biUnion (fun j ↦ (m j).divisors),
        d'.totient * p ^ ((univ.filter fun j ↦ d' ∣ m j).sup a) ≤
          d'.totient * (univ.filter (fun c : G ⧸ Q ↦
            d' ∈ (J c).biUnion (fun j ↦ (m j).divisors))).card := by
      intro d' hd'
      refine Nat.mul_le_mul_left _ ?_
      have hne : (univ.filter fun j ↦ d' ∣ m j).Nonempty := by
        obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hd'
        exact ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, (Nat.mem_divisors.mp hj).1⟩⟩
      obtain ⟨j₀, hj₀mem, hj₀⟩ := Finset.exists_mem_eq_sup _ hne a
      rw [hj₀]
      have hsubset : (univ.filter fun c : G ⧸ Q ↦ j₀ ∈ J c) ⊆
          univ.filter (fun c ↦ d' ∈ (J c).biUnion (fun j ↦ (m j).divisors)) := by
        intro c hcmem
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, Finset.mem_biUnion.mpr
          ⟨j₀, (Finset.mem_filter.mp hcmem).2, Nat.mem_divisors.mpr
            ⟨(Finset.mem_filter.mp hj₀mem).2, (hm_pos j₀).ne'⟩⟩⟩
      refine le_trans (le_of_eq ?_) (Finset.card_le_card hsubset)
      -- The fibers meeting coset `j₀` are the image of that coset in `G ⧸ Q`.
      have himg : (univ.filter fun c : G ⧸ Q ↦ j₀ ∈ J c) =
          (QuotientGroup.mk '' (g j₀ • ((H j₀ : Subgroup G) : Set G))).toFinset := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hJ_def,
          Set.mem_toFinset, Set.mem_image]
        constructor
        · intro hj
          obtain ⟨y, hy1, hy2⟩ := hj
          exact ⟨y, hy1, hy2⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, hy, rfl⟩
      rw [← ha_eq j₀, himg, ← Set.ncard_eq_toFinset_card',
        ncard_image_mk_smul_coset]
    refine le_trans (Finset.sum_le_sum hpoint) ?_
    -- Swap the double count and conclude fiber by fiber.
    have hswap : ∑ d' ∈ univ.biUnion (fun j ↦ (m j).divisors),
        d'.totient * (univ.filter (fun c : G ⧸ Q ↦
          d' ∈ (J c).biUnion (fun j ↦ (m j).divisors))).card =
        ∑ c : G ⧸ Q, ∑ d' ∈ (J c).biUnion (fun j ↦ (m j).divisors),
          d'.totient :=
      sum_mul_card_filter_eq_sum_sum _ _ _ fun c ↦
        Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ (J c))
    rw [hswap]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rcases (J c).eq_empty_or_nonempty with hJc | hJc
    · simp [hJc]
    · exact hfib_bound c hJc

/-- **The union bound (★)**: in a finite abelian group, the union of a
nonempty finite family of cosets `gⱼHⱼ` has at least `∑ φ(d)` elements, where
`d` ranges over all divisors of all the subgroup cardinalities `|Hⱼ|`. -/
theorem sum_totient_le_ncard_iUnion {G : Type u} [CommGroup G] [Finite G]
    {κ : Type v} [Fintype κ] [Nonempty κ] (g : κ → G) (H : κ → Subgroup G) :
    ∑ d ∈ univ.biUnion (fun j ↦ (Nat.card (H j)).divisors), d.totient ≤
      (⋃ j, g j • ((H j : Subgroup G) : Set G)).ncard :=
  sum_totient_le_ncard_iUnion_aux (Nat.card G) G rfl κ g H

end Erdos274
