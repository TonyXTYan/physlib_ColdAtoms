/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.BoxEnergy

/-!
# A gas divided into cells

## Overview

A gas of any number of atoms in a large cube is divided into cells of side `ℓ`. The repulsion between
atoms of different cells is dropped, which only lowers the energy, and no condition is put on the wave at
the walls of the cells. If `n ≤ p` atoms in one cell have at least the energy `κ n(n-1)`, then `N` atoms
in `M³` cells have at least

  `κ N (k - 1)`, with `k = N/M³` atoms per cell on average,

however the atoms are spread over the cells, provided `p ≥ 2k`. Atoms cannot save energy by crowding into
some cells: a crowded cell is divided into groups of `p` atoms.

## Key results

* `groupDensity` : the energy density of a group of atoms, without the rest.
* `group_ge` : a group in one cell, whatever the other atoms do.
* `cell_ge` : any number of atoms in one cell, `≥ κ ((2k-1)n - k²)`.
* `restrict_boxes` : the large cube as a union of cells.
* `gas_ge` : **the bound above.**

## References

* E. H. Lieb, J. Yngvason, Phys. Rev. Lett. 80, 2504 (1998), for the division into cells.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function
open ManyAtoms (Pos gradSq partialD)
open Scattering (ShortRange Space3)
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ShortRange} {ℓ : ℝ}

/-! ## A. Groups of atoms -/

/-- Atom `i` in the cube of side `ℓ` with its corner at `t i`. -/
def region (t : ι → Pos 3) (ℓ : ℝ) : Set (ι → Pos 3) := {X | ∀ i, X i - t i ∈ cube ℓ}

omit [Fintype ι] [DecidableEq ι] in
lemma region_eq (t : ι → Pos 3) :
    region t ℓ = Set.univ.pi fun i => Set.univ.pi fun a => Set.Icc (t i a) (t i a + ℓ) := by
  ext X
  simp only [region, cube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
    Pi.sub_apply, sub_nonneg, sub_le_iff_le_add']

omit [Fintype ι] [DecidableEq ι] in
lemma isCompact_region (t : ι → Pos 3) : IsCompact (region t ℓ) := by
  rw [region_eq]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

omit [DecidableEq ι] in
lemma measurableSet_region (t : ι → Pos 3) : MeasurableSet (region t ℓ) :=
  (isCompact_region t).isClosed.measurableSet

/-- The energy density of the atoms in `A`: their kinetic energy and the repulsion among them. A share `d`
of the kinetic energy is left out where an atom is farther than `R` from all others in `A`. -/
noncomputable def groupDensity (S : ShortRange) (d R : ℝ) (Ψ : (ι → Pos 3) → ℂ)
    (A : Finset ι) (X : ι → Pos 3) : ℝ :=
  ∑ i ∈ A, (share d R (A.erase i) X (X i) * gradAt i Ψ X +
    ∑ j ∈ A.erase i, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2)

section Density

variable (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ)
variable {d R : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
include hU hΨ hd0 hd1

omit hd0 in
lemma groupDensity_nonneg (A : Finset ι) (X : ι → Pos 3) : 0 ≤ groupDensity S d R Ψ A X :=
  sum_nonneg fun i _ => add_nonneg (mul_nonneg (share_nonneg hd1 _ _ _ _) (gradAt_nonneg Ψ i X))
    (sum_nonneg fun _ hj => hΨ.repulsion_nonneg hU X (ne_of_mem_erase hj).symm)

omit hd1 in
/-- Dropping the repulsion between two groups lowers the energy. -/
lemma groupDensity_union {A B : Finset ι} (hAB : Disjoint A B) (X : ι → Pos 3) :
    groupDensity S d R Ψ A X + groupDensity S d R Ψ B X ≤ groupDensity S d R Ψ (A ∪ B) X := by
  rw [groupDensity, groupDensity, groupDensity, sum_union hAB]
  refine add_le_add (sum_le_sum fun i _ => add_le_add (mul_le_mul_of_nonneg_right (share_mono hd0 R
      (erase_subset_erase i subset_union_left) _ _) (gradAt_nonneg Ψ i X)) ?_)
    (sum_le_sum fun i _ => add_le_add (mul_le_mul_of_nonneg_right (share_mono hd0 R
      (erase_subset_erase i subset_union_right) _ _) (gradAt_nonneg Ψ i X)) ?_)
  · exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase i subset_union_left) fun j hj _ =>
      hΨ.repulsion_nonneg hU X (ne_of_mem_erase hj).symm
  · exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase i subset_union_right) fun j hj _ =>
      hΨ.repulsion_nonneg hU X (ne_of_mem_erase hj).symm

omit hd1 in
/-- Dropping the repulsion between atoms with different labels. -/
lemma sum_groupDensity_le {Q : Type*} [Fintype Q] [DecidableEq Q] (c : ι → Q) (X : ι → Pos 3) :
    ∑ q, groupDensity S d R Ψ (univ.filter fun i => c i = q) X ≤
      ∑ i, partDensity S d R Ψ i X := by
  have h1 : ∀ q, groupDensity S d R Ψ (univ.filter fun i => c i = q) X =
      ∑ i ∈ univ.filter (fun i => c i = q),
        (share d R ((univ.filter fun j => c j = c i).erase i) X (X i) * gradAt i Ψ X +
        ∑ j ∈ (univ.filter fun j => c j = c i).erase i, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2) := fun q => by
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.1 hi).2]
  simp only [h1]
  rw [sum_fiberwise]
  refine sum_le_sum fun i _ => add_le_add (mul_le_mul_of_nonneg_right (share_mono hd0 R
    (erase_subset_erase i (filter_subset _ _)) _ _) (gradAt_nonneg Ψ i X)) ?_
  exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (filter_subset _ _)) fun j hj _ =>
    hΨ.repulsion_nonneg hU X (ne_of_mem_erase hj).symm

omit hU hd0 hd1 in
lemma measurable_groupDensity (A : Finset ι) : Measurable (groupDensity S d R Ψ A) := by
  refine Finset.measurable_sum _ fun i _ =>
    ((measurable_share_at d R _ i).mul (continuous_gradAt hΨ.contDiff i).measurable).add
    (Finset.measurable_sum _ fun j _ => ?_)
  exact (S.boundedBy.meas.comp (continuous_eucl.comp (by fun_prop)).measurable).mul
    (hΨ.contDiff.continuous.norm.pow 2).measurable

omit hU in
lemma integrableOn_groupDensity {P : Set (ι → Pos 3)} (hP : IsCompact P) (A : Finset ι) :
    IntegrableOn (groupDensity S d R Ψ A) P := by
  refine integrable_finsetSum _ fun i _ => Integrable.add ?_ (integrable_finsetSum _ fun j _ => ?_)
  · refine ((continuous_gradAt hΨ.contDiff i).continuousOn.integrableOn_compact hP).bdd_mul (c := 1)
      (measurable_share_at d R _ i).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    change ‖share d R _ X (X i)‖ ≤ 1
    rw [Real.norm_of_nonneg (share_nonneg hd1 _ _ _ _)]
    exact share_le hd0 _ _ _ _
  have h1 : IntegrableOn (fun X => ‖Ψ X‖ ^ 2) P :=
    (hΨ.contDiff.continuous.norm.pow 2).continuousOn.integrableOn_compact hP
  refine h1.bdd_mul (c := S.bound) ?_ (ae_of_all _ fun X => ?_)
  · exact (S.boundedBy.meas.comp (continuous_eucl.comp (by fun_prop)).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact S.boundedBy.abs_le _

end Density

/-- The gradient of a shifted wave. -/
lemma gradSq_comp_add (φ : Pos 3 → ℂ) (s x : Pos 3) : gradSq (fun y => φ (y + s)) x = gradSq φ (x + s) := by
  simp only [gradSq, partialD, fderiv_comp_add_right]

/-- **A group of atoms in one cell**, whatever the others do: a bound for waves of the group alone holds
for the group as a part of the gas. -/
theorem group_ge (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {d R : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ)
    {t : ι → Pos 3} {A : Finset ι} {s : Pos 3} (hA : ∀ i ∈ A, t i = s) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ Φ : (A → Pos 3) → ℂ, IsWave S Φ → κ * ∫ Y in boxes A ℓ, ‖Φ Y‖ ^ 2 ≤
      ∫ Y in boxes A ℓ, ∑ k, partDensity S d R Φ k Y) :
    κ * ∫ X in region t ℓ, ‖Ψ X‖ ^ 2 ≤ ∫ X in region t ℓ, groupDensity S d R Ψ A X := by
  have hP := measurableSet_region (ℓ := ℓ) t
  have hc := hΨ.contDiff.continuous
  have i1 : IntegrableOn (fun X => ‖Ψ X‖ ^ 2) (region t ℓ) :=
    (hc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_region t)
  have m1 : Measurable fun X => ENNReal.ofReal (κ * ‖Ψ X‖ ^ 2) :=
    ((hc.norm.pow 2).const_mul κ).measurable.ennreal_ofReal
  have m2 : Measurable fun X => ENNReal.ofReal (groupDensity S d R Ψ A X) :=
    (measurable_groupDensity hΨ A).ennreal_ofReal
  rw [← integral_const_mul]
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun X => groupDensity_nonneg hU hΨ hd1 A X)).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal (i1.const_mul κ) (ae_of_all _ fun X => by positivity),
    ofReal_integral_eq_lintegral_ofReal (integrableOn_groupDensity hΨ hd0 hd1 (isCompact_region t) A)
      (ae_of_all _ fun X => groupDensity_nonneg hU hΨ hd1 A X),
    ← lintegral_indicator hP, ← lintegral_indicator hP, volume_pi]
  refine lintegral_le_of_lmarginal_le A (m1.indicator hP) (m2.indicator hP) fun X => ?_
  by_cases hX : ∀ i ∉ A, X i - t i ∈ cube ℓ
  swap
  · push Not at hX
    obtain ⟨i, hi, hiX⟩ := hX
    refine lintegral_mono fun Y => ?_
    rw [Set.indicator_of_notMem]
    · exact zero_le
    · intro h2
      have := h2 i
      rw [updateFinset, dite_eq_right hi] at this
      exact hiX this
  -- the group, for fixed other atoms, with the corner of the cell at the origin
  set Z : (A → Pos 3) → ι → Pos 3 := fun Y => updateFinset X A (fun k => Y k + s) with hZ
  have hZin : ∀ Y (k : A), Z Y k = Y k + s := fun Y k => by
    rw [hZ]; simp [updateFinset, k.2]
  have hZmem : ∀ Y, Z Y ∈ region t ℓ ↔ Y ∈ boxes A ℓ := fun Y => by
    constructor
    · intro h2 k _
      have := h2 k
      rwa [hZin, hA k k.2, add_sub_cancel_right] at this
    · intro h2 i
      by_cases hi : i ∈ A
      · have := h2 ⟨i, hi⟩ (Set.mem_univ _)
        rwa [show Z Y i = Y ⟨i, hi⟩ + s from hZin Y ⟨i, hi⟩, hA i hi, add_sub_cancel_right]
      · rw [hZ]
        simp only [updateFinset, dite_eq_right hi]
        exact hX i hi
  have hZc : ContDiff ℝ 1 Z := by
    refine contDiff_pi.2 fun i => ?_
    by_cases hi : i ∈ A
    · have : (fun Y => Z Y i) = fun Y : A → Pos 3 => Y ⟨i, hi⟩ + s := funext fun Y => hZin Y ⟨i, hi⟩
      rw [this]
      exact (contDiff_apply ℝ (fun _ : A => Pos 3) ⟨i, hi⟩).add contDiff_const
    · have : (fun Y => Z Y i) = fun _ : A → Pos 3 => X i := by
        ext Y : 1; rw [hZ]; simp [updateFinset, hi]
      rw [this]
      exact contDiff_const
  have hshift : ∀ F : (ι → Pos 3) → ℝ≥0∞, (∫⋯∫⁻_A, (region t ℓ).indicator F) X =
      ∫⁻ Y in boxes A ℓ, F (Z Y) := fun F => by
    rw [lmarginal, ← volume_pi, ← lintegral_add_right_eq_self _ (fun _ : A => s),
      ← lintegral_indicator measurableSet_boxes]
    refine lintegral_congr fun Y => ?_
    have e : updateFinset X A (Y + fun _ => s) = Z Y := rfl
    rw [e]
    by_cases hY : Y ∈ boxes A ℓ
    · rw [Set.indicator_of_mem hY, Set.indicator_of_mem ((hZmem Y).2 hY)]
    · rw [Set.indicator_of_notMem hY, Set.indicator_of_notMem fun h2 => hY ((hZmem Y).1 h2)]
  change (∫⋯∫⁻_A, (region t ℓ).indicator fun X => ENNReal.ofReal (κ * ‖Ψ X‖ ^ 2)) X ≤
    (∫⋯∫⁻_A, (region t ℓ).indicator fun X => ENNReal.ofReal (groupDensity S d R Ψ A X)) X
  rw [hshift, hshift]
  have hΦ : IsWave S fun Y => Ψ (Z Y) := by
    refine ⟨hΨ.contDiff.comp hZc, fun Y k l hkl hY => hΨ.core _ k l (fun h2 => hkl (Subtype.ext h2)) ?_⟩
    rwa [hZin, hZin, add_sub_add_right_eq_sub]
  have hdens : ∀ Y, ∑ k, partDensity S d R (fun Y => Ψ (Z Y)) k Y = groupDensity S d R Ψ A (Z Y) := fun Y => by
    rw [groupDensity, ← sum_coe_sort A]
    refine sum_congr rfl fun k _ => ?_
    rw [partDensity]
    have hsh : share d R (univ.erase k) Y (Y k) = share d R (A.erase k) (Z Y) (Z Y k) := by
      classical
      unfold share
      refine ite_congr (propext ⟨?_, ?_⟩) (fun _ => rfl) fun _ => rfl
      · rintro ⟨l, hl, h2⟩
        refine ⟨l, mem_erase.2 ⟨fun h3 => ne_of_mem_erase hl (Subtype.ext h3), l.2⟩, ?_⟩
        rwa [hZin, hZin, add_sub_add_right_eq_sub]
      · rintro ⟨j, hj, h2⟩
        refine ⟨⟨j, mem_of_mem_erase hj⟩, mem_erase.2 ⟨fun h3 => ne_of_mem_erase hj
          (congrArg Subtype.val h3), mem_univ _⟩, ?_⟩
        rwa [hZin, show Z Y j = _ from hZin Y ⟨j, mem_of_mem_erase hj⟩, add_sub_add_right_eq_sub] at h2
    rw [hsh]
    congr 1
    · congr 1
      rw [gradAt, gradAt, hZin, ← gradSq_comp_add]
      congr 1
      ext y
      congr 1
      ext i : 1
      by_cases hi : i = k
      · subst hi
        rw [hZin, update_self, update_self]
      · rw [update_of_ne hi]
        by_cases hiA : i ∈ A
        · have hne : (⟨i, hiA⟩ : A) ≠ k := fun h2 => hi (congrArg Subtype.val h2)
          rw [show Z (update Y k y) i = _ from hZin _ ⟨i, hiA⟩, show Z Y i = _ from hZin _ ⟨i, hiA⟩,
            update_of_ne hne]
        · rw [hZ]; simp only [updateFinset, dite_eq_right hiA]
    · refine sum_bij (fun l _ => (l : ι)) (fun l hl => ?_) (fun l _ l' _ h2 => Subtype.ext h2)
        (fun j hj => ?_) fun l _ => ?_
      · exact mem_erase.2 ⟨fun h2 => ne_of_mem_erase hl (Subtype.ext h2), l.2⟩
      · exact ⟨⟨j, mem_of_mem_erase hj⟩, mem_erase.2 ⟨fun h2 => ne_of_mem_erase hj
          (congrArg Subtype.val h2), mem_univ _⟩, rfl⟩
      · rw [hZin, hZin, add_sub_add_right_eq_sub]
  have h1 := h _ hΦ
  have h2 : ∀ Y, 0 ≤ ∑ k, partDensity S d R (fun Y => Ψ (Z Y)) k Y := fun Y => by
    rw [hdens]; exact groupDensity_nonneg hU hΨ hd1 A _
  rw [← integral_const_mul] at h1
  have h3 := ENNReal.ofReal_le_ofReal h1
  rw [ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_boxes (g := fun Y => ‖Ψ (Z Y)‖ ^ 2) (hΦ.contDiff.continuous.norm.pow 2)).const_mul κ)
      (ae_of_all _ fun Y => by positivity),
    ofReal_integral_eq_lintegral_ofReal
      (integrable_finsetSum _ fun k _ => integrableOn_partDensity hΦ hd0 hd1 R k) (ae_of_all _ h2)] at h3
  simpa only [hdens] using h3

/-! ## B. One cell -/

/-- **Any number of atoms in one cell.** If `n ≤ p` atoms have at least the energy `κ n(n-1)`, then `n`
atoms of any number have at least `κ ((2k-1)n - k²)`, for every `k` with `2k ≤ p`. -/
theorem cell_ge (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {d R : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ)
    {t : ι → Pos 3} {s : Pos 3} {κ k : ℝ} (hκ : 0 ≤ κ) {p : ℕ} (hp : 0 < p)
    (hkp : 2 * k ≤ p)
    (h : ∀ A : Finset ι, A.card ≤ p → ∀ Φ : (A → Pos 3) → ℂ, IsWave S Φ →
      κ * (A.card * (A.card - 1)) * ∫ Y in boxes A ℓ, ‖Φ Y‖ ^ 2 ≤
        ∫ Y in boxes A ℓ, ∑ i, partDensity S d R Φ i Y) (A : Finset ι) (hA : ∀ i ∈ A, t i = s) :
    κ * ((2 * k - 1) * A.card - k ^ 2) * ∫ X in region t ℓ, ‖Ψ X‖ ^ 2 ≤
      ∫ X in region t ℓ, groupDensity S d R Ψ A X := by
  have hI : 0 ≤ ∫ X in region t ℓ, ‖Ψ X‖ ^ 2 := integral_nonneg fun X => sq_nonneg _
  -- a group of at most `p` atoms
  have base : ∀ A : Finset ι, A.card ≤ p → (∀ i ∈ A, t i = s) →
      κ * (A.card * (A.card - 1)) * ∫ X in region t ℓ, ‖Ψ X‖ ^ 2 ≤
        ∫ X in region t ℓ, groupDensity S d R Ψ A X := fun A hAp hA => by
    refine group_ge hU hd0 hd1 hΨ hA (mul_nonneg hκ ?_) (h A hAp)
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ A.card := by exact_mod_cast h0
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rcases le_or_gt n p with hnp | hnp
    · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hκ) hI)
        (base A (hn ▸ hnp) hA)
      rw [hn]
      nlinarith [sq_nonneg ((n : ℝ) - k)]
    · obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (hn ▸ hnp.le : p ≤ A.card)
      have h1 := base B hB.le fun i hi => hA i (hBA hi)
      have hcard : (A \ B).card = n - p := by rw [card_sdiff_of_subset hBA, hn, hB]
      have h2 := ih (n - p) (by omega) (A \ B) (fun i hi => hA i (mem_sdiff.1 hi).1) hcard
      have h3 : (∫ X in region t ℓ, groupDensity S d R Ψ B X) +
          ∫ X in region t ℓ, groupDensity S d R Ψ (A \ B) X ≤ ∫ X in region t ℓ, groupDensity S d R Ψ A X := by
        rw [← integral_add (integrableOn_groupDensity hΨ hd0 hd1 (isCompact_region t) B)
          (integrableOn_groupDensity hΨ hd0 hd1 (isCompact_region t) (A \ B))]
        refine integral_mono ((integrableOn_groupDensity hΨ hd0 hd1 (isCompact_region t) B).add
          (integrableOn_groupDensity hΨ hd0 hd1 (isCompact_region t) (A \ B)))
          (integrableOn_groupDensity hΨ hd0 hd1 (isCompact_region t) A) fun X => ?_
        have := groupDensity_union hU hΨ (R := R) hd0 (disjoint_sdiff (s := B) (t := A)) X
        rwa [union_sdiff_of_subset hBA] at this
      refine le_trans ?_ ((add_le_add h1 h2).trans h3)
      rw [hB, ← add_mul, ← mul_add]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hκ) hI
      rw [Nat.cast_sub hnp.le]
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
      nlinarith

/-! ## C. The large cube as a union of cells -/

/-- The corner of a cell. -/
def corner (ℓ : ℝ) {M : ℕ} (q : Fin 3 → Fin M) : Pos 3 := fun a => (q a : ℝ) * ℓ

omit [DecidableEq ι] in
/-- **The large cube is a union of cells**: an integral over the positions of all atoms is a sum over all
ways to spread them over the cells. -/
theorem restrict_boxes (hℓ : 0 < ℓ) (M : ℕ) : (volume : Measure (ι → Pos 3)).restrict (boxes ι (M * ℓ)) =
    Measure.sum fun c : ι → Fin 3 → Fin M => volume.restrict (region (fun i => corner ℓ (c i)) ℓ) := by
  -- half-open versions
  set P : (ι → Fin 3 → Fin M) → Set (ι → Pos 3) := fun c =>
    Set.univ.pi fun i => Set.univ.pi fun a => Set.Ico ((c i a : ℝ) * ℓ) ((c i a : ℝ) * ℓ + ℓ) with hP
  have hae : ∀ f g : ι → Pos 3, (Set.univ.pi fun i => Set.univ.pi fun a => Set.Ico (f i a) (g i a)) =ᵐ[
      (volume : Measure (ι → Pos 3))] Set.univ.pi fun i => Set.univ.pi fun a => Set.Icc (f i a) (g i a) :=
    fun f g => by
      rw [volume_pi]
      refine Measure.ae_eq_set_pi fun i _ => ?_
      rw [volume_pi]
      exact Measure.ae_eq_set_pi fun a _ => Ico_ae_eq_Icc
  have h1 : ∀ c, volume.restrict (region (fun i => corner ℓ (c i)) ℓ) = volume.restrict (P c) := fun c => by
    rw [region_eq]
    exact (Measure.restrict_congr_set (hae _ _)).symm
  have h2 : (volume : Measure (ι → Pos 3)).restrict (boxes ι (M * ℓ)) = volume.restrict (⋃ c, P c) := by
    have h3 : (⋃ c, P c) = Set.univ.pi fun _ : ι => Set.univ.pi fun _ : Fin 3 => Set.Ico (0 : ℝ) (M * ℓ) := by
      ext X
      simp only [hP, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
      constructor
      · rintro ⟨c, hc⟩ i a
        obtain ⟨h4, h5⟩ := hc i a
        have h6 : (c i a : ℝ) + 1 ≤ M := by exact_mod_cast (c i a).2
        exact ⟨(by positivity : (0 : ℝ) ≤ (c i a : ℝ) * ℓ).trans h4, h5.trans_le (by nlinarith)⟩
      · intro hX
        have h4 : ∀ i a, ⌊X i a / ℓ⌋₊ < M := fun i a => by
          rw [Nat.floor_lt (div_nonneg (hX i a).1 hℓ.le), div_lt_iff₀ hℓ]
          exact (hX i a).2
        refine ⟨fun i a => ⟨_, h4 i a⟩, fun i a => ⟨?_, ?_⟩⟩
        · exact (le_div_iff₀ hℓ).1 (Nat.floor_le (div_nonneg (hX i a).1 hℓ.le))
        · have := (div_lt_iff₀ hℓ).1 (Nat.lt_floor_add_one (X i a / ℓ))
          simp only
          linarith
    rw [h3, boxes]
    exact (Measure.restrict_congr_set (hae (fun _ _ => 0) fun _ _ => M * ℓ)).symm
  rw [h2, Measure.restrict_iUnion]
  · exact congrArg _ (funext fun c => (h1 c).symm)
  · intro c c' hcc
    refine Set.disjoint_left.2 fun X hX hX' => hcc ?_
    ext i a : 3
    have h4 := hX i (Set.mem_univ i) a (Set.mem_univ a)
    have h5 := hX' i (Set.mem_univ i) a (Set.mem_univ a)
    simp only [Set.mem_Ico] at h4 h5
    have h6 : (c i a : ℝ) < c' i a + 1 := by
      have : (c i a : ℝ) * ℓ < (c' i a + 1) * ℓ := by linarith
      exact lt_of_mul_lt_mul_right this hℓ.le
    have h7 : (c' i a : ℝ) < c i a + 1 := by
      have : (c' i a : ℝ) * ℓ < (c i a + 1) * ℓ := by linarith
      exact lt_of_mul_lt_mul_right this hℓ.le
    have h8 : (c i a : ℕ) < c' i a + 1 := by exact_mod_cast h6
    have h9 : (c' i a : ℕ) < c i a + 1 := by exact_mod_cast h7
    omega
  · exact fun c => MeasurableSet.univ_pi fun i => MeasurableSet.univ_pi fun a => measurableSet_Ico

lemma integral_boxes_cells (hℓ : 0 < ℓ) (M : ℕ) {g : (ι → Pos 3) → ℝ}
    (hg : ∀ P : Set (ι → Pos 3), IsCompact P → IntegrableOn g P) :
    ∫ X in boxes ι (M * ℓ), g X = ∑ c : ι → Fin 3 → Fin M,
      ∫ X in region (fun i => corner ℓ (c i)) ℓ, g X := by
  rw [restrict_boxes hℓ, Measure.sum_fintype, integral_finsetSum_measure]
  exact fun c _ => hg _ (isCompact_region _)

/-! ## D. The gas -/

/-- **A gas in a large cube.** If `n ≤ p` atoms in a cell of side `ℓ` have at least the energy `κ n(n-1)`,
then `N` atoms in `M³` cells have at least `κ N (N/M³ - 1)`, provided `p ≥ 2N/M³`. The bound holds for any
`N`, for every wave and however the atoms are spread. -/
theorem gas_ge (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {d R : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ)
    (hℓ : 0 < ℓ) {M : ℕ} (hM : 0 < M) {κ : ℝ} (hκ : 0 ≤ κ) {p : ℕ} (hp : 0 < p)
    (hkp : 2 * (Fintype.card ι / (M : ℝ) ^ 3) ≤ p)
    (h : ∀ A : Finset ι, A.card ≤ p → ∀ Φ : (A → Pos 3) → ℂ, IsWave S Φ →
      κ * (A.card * (A.card - 1)) * ∫ Y in boxes A ℓ, ‖Φ Y‖ ^ 2 ≤
        ∫ Y in boxes A ℓ, ∑ i, partDensity S d R Φ i Y) :
    κ * (Fintype.card ι * (Fintype.card ι / (M : ℝ) ^ 3 - 1)) *
        ∫ X in boxes ι (M * ℓ), ‖Ψ X‖ ^ 2 ≤
      ∫ X in boxes ι (M * ℓ), ∑ i, partDensity S d R Ψ i X := by
  set k : ℝ := Fintype.card ι / (M : ℝ) ^ 3 with hk
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hk0 : 0 ≤ k := by positivity
  have hD : ∀ P : Set (ι → Pos 3), IsCompact P → IntegrableOn (fun X => ∑ i, partDensity S d R Ψ i X) P :=
    fun P hP => by
      refine (integrableOn_groupDensity (R := R) hΨ hd0 hd1 hP univ).congr (ae_of_all _ fun X => ?_)
      rfl
  rw [integral_boxes_cells (g := fun X => ‖Ψ X‖ ^ 2) hℓ M fun P hP =>
      (hΨ.contDiff.continuous.norm.pow 2).continuousOn.integrableOn_compact hP,
    integral_boxes_cells hℓ M hD, mul_sum]
  refine sum_le_sum fun c _ => ?_
  set t : ι → Pos 3 := fun i => corner ℓ (c i) with ht
  have h1 : ∀ q : Fin 3 → Fin M, κ * ((2 * k - 1) * (univ.filter fun i => c i = q).card - k ^ 2) *
      ∫ X in region t ℓ, ‖Ψ X‖ ^ 2 ≤ ∫ X in region t ℓ, groupDensity S d R Ψ (univ.filter fun i => c i = q) X :=
    fun q => cell_ge hU hd0 hd1 hΨ (s := corner ℓ q) hκ hp hkp h _ fun i hi => by
      rw [ht]; simp only; rw [(mem_filter.1 hi).2]
  have h2 := sum_le_sum fun q (_ : q ∈ (univ : Finset (Fin 3 → Fin M))) => h1 q
  have h3 : ∑ q : Fin 3 → Fin M, ((univ.filter fun i => c i = q).card : ℝ) = Fintype.card ι := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun i _ => mem_univ (c i), card_univ]
  have h4 : ∑ q : Fin 3 → Fin M, κ * ((2 * k - 1) * (univ.filter fun i => c i = q).card - k ^ 2) *
      ∫ X in region t ℓ, ‖Ψ X‖ ^ 2 = κ * (Fintype.card ι * (k - 1)) * ∫ X in region t ℓ, ‖Ψ X‖ ^ 2 := by
    rw [← sum_mul, ← mul_sum, sum_sub_distrib, ← mul_sum, h3]
    congr 2
    simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_fin, prod_const, nsmul_eq_mul]
    have : (((M ^ 3 : ℕ) : ℝ)) * k ^ 2 = Fintype.card ι * k := by
      rw [hk]
      push_cast
      field_simp
    rw [this]
    ring
  rw [h4] at h2
  refine h2.trans ?_
  rw [← integral_finsetSum _ fun q _ => integrableOn_groupDensity hΨ hd0 hd1 (isCompact_region t) _]
  exact integral_mono (integrable_finsetSum _ fun q _ =>
    integrableOn_groupDensity hΨ hd0 hd1 (isCompact_region t) _) (hD _ (isCompact_region t)) fun X =>
      sum_groupDensity_le hU hΨ hd0 c X

end PhyslibColdAtoms.DiluteGas
