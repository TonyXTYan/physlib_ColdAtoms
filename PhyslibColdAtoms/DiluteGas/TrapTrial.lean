/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.GasTrial
import PhyslibColdAtoms.DiluteGas.TrapWave

/-!
# A wave of a trapped gas

## Overview

The wave is `Ψ = ∏ Φ(xᵢ) θ(xᵢ) ∏_{pairs} f(|xᵢ - xⱼ|)`, with the condensate `Φ`, a cut-off `θ` that is one
except far out, and the wave `f` of `PairTrial` for each pair. With the condensate taken out (`TrapWave`),
what is left is the wave of `GasTrial` with `χ = θ`, and its energy has the weight `∏ Φ²`.

## Idea

* A pair costs `∫ e₂(xᵢ - xⱼ) Φ(xᵢ)²`, with `e₂` of short range. There `Φ(xᵢ)² ≤ Φ(xⱼ)² + ω`. So atom `i`
  can be taken out as in `GasTrial`, and the pairs cost at most `(4πa N/J) ∑ⱼ ⟨Φ(xⱼ)² + ω⟩`.
* The condensate equation gives `-2b ∑ⱼ ⟨Φ(xⱼ)²⟩`, twice as much with the other sign. So a bound from below
  for `⟨Φ(xⱼ)²⟩` is all that is needed, and that is one more atom taken out.

## Key results

* `lintegral_weighted_le` : the energy of one atom with the weight.
* `density_ge` : the mean of `Φ²` at an atom.
* `trapWave_energy_le` : **the energy of the wave in the trap**, for any number of atoms.

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, Phys. Rev. A 61, 043602 (2000).
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function
open ManyAtoms (Pos partialD gradSq)
open Scattering (ShortRange Space3)
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] (S : ShortRange) {η : ℝ} {Φ θ : Pos 3 → ℝ}

lemma groupWave_mul (A : Finset ι) (X : ι → Pos 3) :
    groupWave S η (fun x => Φ x * θ x) A X = (∏ i ∈ A, Φ (X i)) * groupWave S η θ A X := by
  rw [groupWave, groupWave, prod_mul_distrib, mul_assoc]

variable [Fintype ι]

/-- With the condensate taken out, the wave in the trap is a wave without a trap. -/
lemma quot_gasWave (h0 : ∀ x, 0 < Φ x) :
    quot Φ (gasWave (ι := ι) S η fun x => Φ x * θ x) = gasWave S η θ := by
  ext X
  have := (allIn_pos (ι := ι) h0 X).ne'
  rw [quot, gasWave_eq, gasWave_eq, groupWave_mul, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  rw [← allIn]
  field_simp

section Bounds

variable (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1)
  (hΦ : ContDiff ℝ 2 Φ) (h0 : ∀ x, 0 < Φ x) (h1 : ∀ x, Φ x ≤ 1)
  (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) (hθ0 : ∀ x, 0 ≤ θ x) (hθ1 : ∀ x, θ x ≤ 1)

/-- The square of the wave of the gas in the trap. -/
noncomputable abbrev trapSq (S : ShortRange) (η : ℝ) (Φ θ : Pos 3 → ℝ) (X : ι → Pos 3) : ℝ≥0∞ :=
  ENNReal.ofReal (groupWave S η (fun x => Φ x * θ x) univ X ^ 2)

include hθc in
omit [DecidableEq ι] [Fintype ι] in
lemma compactSupport_mul : HasCompactSupport fun x => Φ x * θ x :=
  hθc.mono fun x hx => by
    simp only [mem_support] at hx ⊢
    exact fun h => hx (by simp [h])

include hθc in
omit [DecidableEq ι] [Fintype ι] in
lemma integrable_sq_mul (hΦ : Continuous Φ) (hθ : Continuous θ) : Integrable fun x => (Φ x * θ x) ^ 2 := by
  refine ((hΦ.mul hθ).pow 2).integrable_of_hasCompactSupport (hθc.mono fun x hx => ?_)
  simp only [mem_support] at hx ⊢
  exact fun h => hx (by simp [h])

include hU hη hη4 in
/-- `remove_atom` in the whole space. -/
lemma remove_atom_space {χ : Pos 3 → ℝ} (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hχ : Continuous χ)
    (hχi : Integrable fun x => χ x ^ 2) {J : ℝ} (hJ : 0 < J)
    (hJN : J ≤ (∫ x, χ x ^ 2) - Fintype.card ι * pairVolume S η) {A : Finset ι} {i : ι} (hi : i ∉ A)
    {K' : ℝ} (hK' : 0 ≤ K') {F H : (ι → Pos 3) → ℝ≥0∞} (hF : Measurable F) (hH : Measurable H)
    (hFi : ∀ X y, F (update X i y) = F X) (hHi : ∀ X, ∫⁻ x, H (update X i x) ≤ ENNReal.ofReal K') :
    ∫⁻ X, H X * (F X * ENNReal.ofReal (groupWave S η χ A X ^ 2)) ≤
      ENNReal.ofReal (K' / J) * ∫⁻ X, F X * ENNReal.ofReal (groupWave S η χ (insert i A) X ^ 2) := by
  have hJA : J ≤ (∫ x in Set.univ, χ x ^ 2) - A.card * pairVolume S η := by
    rw [setIntegral_univ]
    refine hJN.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right ?_ (pairVolume_nonneg S)) _)
    exact Nat.cast_le.2 (card_le_univ A)
  have hvol : (Measure.pi fun _ : ι => (volume : Measure (Pos 3)).restrict Set.univ) = volume := by
    simp only [Measure.restrict_univ]; rfl
  have h := remove_atom S hU hη hη4 hχ0 hχ1 (Λ := Set.univ) hχ (integrableOn_univ.2 hχi) hi hJ hJA hK' hF hH
    hFi (fun X => by rw [setLIntegral_univ]; exact hHi X)
  rwa [hvol] at h

include hU hη hη4 in
/-- The wave of a gas that has room is not zero. -/
lemma lintegral_groupWave_ne_zero {χ : Pos 3 → ℝ} (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hχ : Continuous χ) (hχi : Integrable fun x => χ x ^ 2) {J : ℝ} (hJ : 0 < J)
    (hJN : J ≤ (∫ x, χ x ^ 2) - Fintype.card ι * pairVolume S η) :
    ∫⁻ X : ι → Pos 3, ENNReal.ofReal (groupWave S η χ univ X ^ 2) ≠ 0 := by
  -- the atoms that are not in the wave are kept in a small cube
  set B : ι → (ι → Pos 3) → ℝ≥0∞ := fun j X => (cube 1).indicator 1 (X j) with hB
  have mB : ∀ j, Measurable (B j) := fun j =>
    (measurable_one.indicator measurableSet_cube).comp (measurable_pi_apply j)
  suffices h : ∀ A : Finset ι, ∫⁻ X, (∏ j ∈ univ \ A, B j X) * ENNReal.ofReal (groupWave S η χ A X ^ 2) ≠ 0 by
    simpa using h univ
  intro A
  induction A using Finset.induction_on with
  | empty =>
    simp only [groupWave_empty, one_pow, ENNReal.ofReal_one, mul_one, sdiff_empty]
    have h1 : ∀ X, ∏ j, B j X = (boxes ι 1).indicator 1 X := fun X => by
      by_cases hX : X ∈ boxes ι 1
      · rw [Set.indicator_of_mem hX, Pi.one_apply]
        exact prod_eq_one fun j _ => by rw [hB]; simp only; rw [Set.indicator_of_mem (hX j trivial)]; rfl
      · rw [Set.indicator_of_notMem hX]
        simp only [boxes, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hX
        obtain ⟨j, hj⟩ := hX
        exact prod_eq_zero (mem_univ j) (by rw [hB]; simp only; rw [Set.indicator_of_notMem hj])
    simp only [h1]
    rw [lintegral_indicator_one measurableSet_boxes, boxes, volume_pi (α := fun _ : ι => Pos 3), Measure.pi_pi]
    refine prod_ne_zero_iff.2 fun i _ => ?_
    rw [volume_cube 1 zero_le_one]
    simp
  | insert i A hi ih =>
    intro h3
    have h4 := remove_atom_space S hU hη hη4 hχ0 hχ1 hχ hχi hJ hJN hi zero_le_one
      (F := fun X => ∏ j ∈ univ \ insert i A, B j X) (H := B i) (Finset.measurable_prod _ fun j _ => mB j) (mB i)
      (fun X y => prod_congr rfl fun j hj => by
        have hji : j ≠ i := fun h => (mem_sdiff.1 hj).2 (h ▸ mem_insert_self i A)
        simp only [hB, update_of_ne hji]) fun X => by
        simp only [hB, update_self]
        rw [lintegral_indicator_one measurableSet_cube, volume_cube 1 zero_le_one, one_pow]
    rw [h3, mul_zero] at h4
    refine ih (le_antisymm (le_trans (le_of_eq ?_) h4) zero_le)
    refine lintegral_congr fun X => ?_
    have h5 : univ \ A = insert i (univ \ insert i A) := by
      ext j
      simp only [mem_sdiff, mem_univ, true_and, mem_insert]
      constructor
      · intro hj
        by_cases h : j = i
        · exact Or.inl h
        · exact Or.inr fun h6 => h6.elim h hj
      · rintro (rfl | hj)
        · exact hi
        · exact fun h6 => hj (Or.inr h6)
    rw [h5, prod_insert (by simp), mul_assoc]

include hU hη hη4 hΦ h0 h1 hθ hθc hθ0 hθ1 in
/-- **The energy of one atom, with the weight `∏ Φ²`.** -/
lemma lintegral_weighted_le {δ J ω : ℝ} (hδ : 0 < δ) (hJ : 0 < J) (hω : 0 ≤ ω)
    (hJN : J ≤ (∫ x, (Φ x * θ x) ^ 2) - Fintype.card ι * pairVolume S η)
    (hωΦ : ∀ x y, eucl (x - y) ≤ trialRange S η → Φ x ^ 2 ≤ Φ y ^ 2 + ω) (i : ι) :
    ∫⁻ X, ENNReal.ofReal (allIn Φ X ^ 2 * atomDensity S (gasWave S η θ) i X) ≤
      ENNReal.ofReal ((1 + δ⁻¹) * ((∫ x, Φ x ^ 2 * gradSq (fun y => (θ y : ℂ)) x) / J) +
        (1 + δ) * (Fintype.card ι * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J * ω) +
          Fintype.card ι ^ 2 * (slopeMass S η / J) ^ 2)) * (∫⁻ X : ι → Pos 3, trapSq S η Φ θ X) +
      ENNReal.ofReal ((1 + δ) * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J)) *
        ∑ j : ι, ∫⁻ X : ι → Pos 3, ENNReal.ofReal (Φ (X j) ^ 2) * trapSq S η Φ θ X := by
  classical
  set χ : Pos 3 → ℝ := fun x => Φ x * θ x with hχdef
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => mul_nonneg (h0 x).le (hθ0 x)
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => (mul_le_of_le_one_left (hθ0 x) (h1 x)).trans (hθ1 x)
  have hχc : Continuous χ := hΦ.continuous.mul hθ.continuous
  have hχi : Integrable fun x => χ x ^ 2 := integrable_sq_mul hθc hΦ.continuous hθ.continuous
  set D := ∫ x, Φ x ^ 2 * gradSq (fun y => (θ y : ℂ)) x with hD
  set P := 4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) with hP
  set K := slopeMass S η with hKdef
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  set Z := ∫⁻ X : ι → Pos 3, trapSq S η Φ θ X with hZ
  set E₀ : ι → ℝ≥0∞ := fun j => ∫⁻ X : ι → Pos 3, ENNReal.ofReal (Φ (X j) ^ 2) * trapSq S η Φ θ X with hE₀
  have ha := scatteringLength_nonneg S hU
  have hP0 : 0 ≤ P := by positivity
  have hK0 : 0 ≤ K := slopeMass_nonneg S hU hη4
  have hV := pairVolume_nonneg S (η := η)
  have hgr : Continuous (gradSq fun y => (θ y : ℂ)) := continuous_gradSq_ofReal hθ
  have hg0 : ∀ x, 0 ≤ gradSq (fun y => (θ y : ℂ)) x := fun x => sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : 0 ≤ D := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hg0 x)
  have iD : Integrable fun x => Φ x ^ 2 * gradSq (fun y => (θ y : ℂ)) x := by
    refine ((hΦ.continuous.pow 2).mul hgr).integrable_of_hasCompactSupport ((hθc.fderiv ℝ).mono fun x hx => ?_)
    simp only [mem_support] at hx ⊢
    refine fun h => hx ?_
    have h2 : gradSq (fun y => (θ y : ℂ)) x = 0 := by
      rw [gradSq]
      refine sum_eq_zero fun a _ => ?_
      rw [partialD_ofReal (hθ.differentiable one_ne_zero x), h]
      simp
    rw [Pi.mul_apply, h2, mul_zero]
  -- one atom taken out, in the whole space
  have rem : ∀ {A : Finset ι} {i : ι} (_ : i ∉ A) {K' : ℝ} (_ : 0 ≤ K') {F H : (ι → Pos 3) → ℝ≥0∞}
      (_ : Measurable F) (_ : Measurable H) (_ : ∀ X y, F (update X i y) = F X)
      (_ : ∀ X, ∫⁻ x, H (update X i x) ≤ ENNReal.ofReal K'),
      ∫⁻ X, H X * (F X * ENNReal.ofReal (groupWave S η χ A X ^ 2)) ≤
        ENNReal.ofReal (K' / J) * ∫⁻ X, F X * ENNReal.ofReal (groupWave S η χ (insert i A) X ^ 2) :=
    fun hi => remove_atom_space S hU hη hη4 hχ0 hχ1 hχc hχi hJ hJN hi
  -- measurability
  set q : (ι → Pos 3) → ℝ≥0∞ := fun X => ENNReal.ofReal (groupWave S η χ (univ.erase i) X ^ 2) with hq
  have mq : Measurable q := ((measurable_groupWave S hχc.measurable _).pow_const 2).ennreal_ofReal
  have mG : Measurable fun X : ι → Pos 3 => trapSq S η Φ θ X :=
    ((measurable_groupWave S hχc.measurable _).pow_const 2).ennreal_ofReal
  have md : ∀ j k : ι, Measurable fun X : ι → Pos 3 => eucl (X j - X k) := fun j k =>
    continuous_eucl.measurable.comp ((measurable_pi_apply j).sub (measurable_pi_apply k))
  have me2 : Measurable (pairDensity S η) := ((measurable_pairTrialSlope S).pow_const 2).add
    (S.boundedBy.meas.mul ((measurable_pairTrial' S).pow_const 2))
  have ms2 : Measurable fun r => |pairTrialSlope S η r| := (measurable_pairTrialSlope S).norm
  set W : (ι → Pos 3) → ℝ≥0∞ := fun X =>
    ENNReal.ofReal (Φ (X i) ^ 2 * gradSq (fun y => (θ y : ℂ)) (X i)) with hW
  set E : ι → (ι → Pos 3) → ℝ≥0∞ := fun j X => ENNReal.ofReal (pairDensity S η (eucl (X i - X j))) with hE
  set w : ι → (ι → Pos 3) → ℝ≥0∞ := fun j X => ENNReal.ofReal (Φ (X j) ^ 2 + ω) with hw
  set s : ι → (ι → Pos 3) → ℝ≥0∞ := fun j X => ENNReal.ofReal |pairTrialSlope S η (eucl (X i - X j))|
    with hs
  have mW : Measurable W :=
    (((hΦ.continuous.pow 2).mul hgr).measurable.comp (measurable_pi_apply i)).ennreal_ofReal
  have mE : ∀ j, Measurable (E j) := fun j => (me2.comp (md i j)).ennreal_ofReal
  have mw : ∀ j, Measurable (w j) := fun j =>
    (((hΦ.continuous.pow 2).add continuous_const).measurable.comp (measurable_pi_apply j)).ennreal_ofReal
  have ms : ∀ j, Measurable (s j) := fun j => (ms2.comp (md i j)).ennreal_ofReal
  -- the integral of a function of the distance, over one atom
  have hdist : ∀ (h : ℝ → ℝ) (C : ℝ), ∫⁻ x : Pos 3, ENNReal.ofReal (h (eucl x)) ≤ ENNReal.ofReal C →
      ∀ z : Pos 3, ∫⁻ x, ENNReal.ofReal (h (eucl (x - z))) ≤ ENNReal.ofReal C := fun h C hC z => by
    rwa [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (h (eucl x))) z]
  have hins : insert i (univ.erase i) = (univ : Finset ι) := insert_erase (mem_univ i)
  -- the three kinds of terms
  have t1 : ∫⁻ X, W X * q X ≤ ENNReal.ofReal (D / J) * Z := by
    have h := rem (notMem_erase i univ) hD0 (F := fun _ => 1) (H := W) measurable_const mW
      (fun _ _ => rfl) fun X => by
        simp only [hW, update_self]
        rw [hD, ofReal_integral_eq_lintegral_ofReal iD (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hg0 x))]
    simpa only [one_mul, hins] using h
  have t2 : ∀ j ∈ univ.erase i, ∫⁻ X, E j X * (w j X * q X) ≤
      ENNReal.ofReal (P / J) * (E₀ j + ENNReal.ofReal ω * Z) := fun j hj => by
    have h := rem (notMem_erase i univ) hP0 (F := w j) (H := E j) (mw j) (mE j)
      (fun X y => by simp only [hw, update_of_ne (ne_of_mem_erase hj)]) fun X => by
        simp only [hE, update_self, update_of_ne (ne_of_mem_erase hj)]
        exact hdist (pairDensity S η) P (lintegral_pairTrial_le S hU hη hη4) (X j)
    rw [hins] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    simp only [hw]
    have m1 : Measurable fun X : ι → Pos 3 => ENNReal.ofReal (Φ (X j) ^ 2) * trapSq S η Φ θ X :=
      ((hΦ.continuous.pow 2).measurable.comp (measurable_pi_apply j)).ennreal_ofReal.mul mG
    rw [hE₀, hZ, ← lintegral_const_mul _ mG, ← lintegral_add_left m1]
    refine lintegral_congr fun X => ?_
    rw [ENNReal.ofReal_add (sq_nonneg _) hω, add_mul]
  have t3 : ∀ j ∈ univ.erase i, ∀ k ∈ (univ.erase i).erase j,
      ∫⁻ X, s j X * (s k X * q X) ≤ ENNReal.ofReal ((K / J) ^ 2) * Z := fun j hj k hk => by
    have hij := ne_of_mem_erase hj
    have hkj := ne_of_mem_erase hk
    have hki := ne_of_mem_erase (mem_of_mem_erase hk)
    have h2 : ∀ X, q X ≤ ENNReal.ofReal (groupWave S η χ ((univ.erase i).erase j) X ^ 2) := fun X => by
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := groupWave_insert S (η := η) (χ := χ) (notMem_erase j (univ.erase i)) X
      rw [insert_erase hj] at h3
      have h4 := others_mem S hη hη4 ((univ.erase i).erase j) X (X j)
      rw [h3, mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (mul_nonneg (hχ0 _) h4.1) ?_)
      exact (mul_le_of_le_one_left h4.1 (hχ1 _)).trans h4.2
    have h5 := rem (notMem_erase j (univ.erase i)) hK0 (F := s k) (H := s j) (ms k) (ms j)
      (fun X y => by simp only [hs, update_of_ne hij.symm, update_of_ne hkj]) fun X => by
        simp only [hs, update_self, update_of_ne hij.symm]
        simp only [eucl_sub_comm (X i)]
        exact hdist (fun r => |pairTrialSlope S η r|) K (lintegral_slope_le S hU hη hη4) (X i)
    rw [insert_erase hj] at h5
    have h6 := rem (notMem_erase i univ) hK0 (F := fun _ => 1) (H := s k) measurable_const (ms k)
      (fun _ _ => rfl) fun X => by
        simp only [hs, update_self, update_of_ne hki]
        exact hdist (fun r => |pairTrialSlope S η r|) K (lintegral_slope_le S hU hη hη4) (X k)
    simp only [one_mul, hins] at h6
    calc ∫⁻ X, s j X * (s k X * q X)
        ≤ ∫⁻ X, s j X * (s k X * ENNReal.ofReal (groupWave S η χ ((univ.erase i).erase j) X ^ 2)) :=
          lintegral_mono fun X => by gcongr; exact h2 X
      _ ≤ ENNReal.ofReal (K / J) * (ENNReal.ofReal (K / J) * Z) := h5.trans (by gcongr)
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), sq]
  -- the energy at one point
  have h1δ : 0 ≤ 1 + δ⁻¹ := by positivity
  have h2δ : 0 ≤ 1 + δ := by positivity
  have hpd : ∀ (j : ι) (X : ι → Pos 3), 0 ≤ pairDensity S η (eucl (X i - X j)) := fun j X =>
    pairDensity_nonneg S hU (η := η) (eucl_nonneg _)
  have hpt : ∀ X : ι → Pos 3, ENNReal.ofReal (allIn Φ X ^ 2 * atomDensity S (gasWave S η θ) i X) ≤
      ENNReal.ofReal (1 + δ⁻¹) * (W X * q X) + ENNReal.ofReal (1 + δ) *
        (∑ j ∈ univ.erase i, E j X * (w j X * q X) + ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
          s j X * (s k X * q X)) := fun X => by
    set g := groupWave S η χ (univ.erase i) X with hg
    set v := gradSq (fun y => (θ y : ℂ)) (X i) with hv
    set A := ∑ j ∈ univ.erase i, pairDensity S η (eucl (X i - X j)) * (Φ (X j) ^ 2 + ω) with hA
    set B := ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
      |pairTrialSlope S η (eucl (X i - X j))| * |pairTrialSlope S η (eucl (X i - X k))| with hB
    have hA0 : 0 ≤ A := sum_nonneg fun j _ => mul_nonneg (hpd j X) (by positivity)
    have hB0 : 0 ≤ B := sum_nonneg fun j _ => sum_nonneg fun k _ => by positivity
    have e1 : allIn Φ X ^ 2 * groupWave S η θ (univ.erase i) X ^ 2 = Φ (X i) ^ 2 * g ^ 2 := by
      rw [hg, hχdef, groupWave_mul, allIn, ← mul_prod_erase univ _ (mem_univ i)]
      ring
    have h2 : allIn Φ X ^ 2 * atomDensity S (gasWave S η θ) i X ≤
        (1 + δ⁻¹) * (Φ (X i) ^ 2 * v * g ^ 2) + (1 + δ) * (A * g ^ 2 + B * g ^ 2) := by
      refine (mul_le_mul_of_nonneg_left (atomDensity_gasWave_le S hU hη hη4 hθ hθ0 hθ1 hδ i X)
        (sq_nonneg (allIn Φ X))).trans ?_
      rw [← mul_assoc, e1]
      have h3 : Φ (X i) ^ 2 * ∑ j ∈ univ.erase i, pairDensity S η (eucl (X i - X j)) ≤ A := by
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [mul_comm]
        rcases le_or_gt (eucl (X i - X j)) (trialRange S η) with h4 | h4
        · exact mul_le_mul_of_nonneg_left (hωΦ _ _ h4) (hpd j X)
        · have h5 : pairDensity S η (eucl (X i - X j)) = 0 := by
            rw [pairDensity, pairTrialSlope_eq_zero S hU hη h4, S.eq_zero _ ((le_max_left _ _).trans_lt h4)]
            simp
          rw [h5, zero_mul, zero_mul]
      have h4 : Φ (X i) ^ 2 * B ≤ B := mul_le_of_le_one_left hB0 (pow_le_one₀ (h0 _).le (h1 _))
      have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (mul_nonneg h2δ (sq_nonneg g))
      linear_combination h5
    refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
    have h3 : 0 ≤ Φ (X i) ^ 2 * v := mul_nonneg (sq_nonneg _) (hg0 _)
    have h4 : 0 ≤ (1 + δ⁻¹) * (Φ (X i) ^ 2 * v * g ^ 2) := mul_nonneg h1δ (mul_nonneg h3 (sq_nonneg g))
    have h5 : 0 ≤ A * g ^ 2 := mul_nonneg hA0 (sq_nonneg g)
    have h6 : 0 ≤ B * g ^ 2 := mul_nonneg hB0 (sq_nonneg g)
    rw [ENNReal.ofReal_add h4 (mul_nonneg h2δ (add_nonneg h5 h6)), ENNReal.ofReal_mul h1δ,
      ENNReal.ofReal_mul h2δ, ENNReal.ofReal_add h5 h6, ENNReal.ofReal_mul h3, ENNReal.ofReal_mul hA0,
      ENNReal.ofReal_mul hB0, hA, hB,
      ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hpd j X) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun j _ => sum_nonneg fun k _ => by positivity, sum_mul, sum_mul]
    congr 2
    refine congrArg₂ _ (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun j _ => ?_)
    · rw [ENNReal.ofReal_mul (hpd j X), mul_assoc]
    · rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, sum_mul]
      exact sum_congr rfl fun k _ => by rw [ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
  have m1 : Measurable fun X => W X * q X := mW.mul mq
  have m2 : ∀ j, Measurable fun X => E j X * (w j X * q X) := fun j => (mE j).mul ((mw j).mul mq)
  have m3 : ∀ j k, Measurable fun X => s j X * (s k X * q X) := fun j k => (ms j).mul ((ms k).mul mq)
  have m4 : Measurable fun X => ∑ j ∈ univ.erase i, E j X * (w j X * q X) :=
    Finset.measurable_sum _ fun j _ => m2 j
  have m5 : ∀ j, Measurable fun X => ∑ k ∈ (univ.erase i).erase j, s j X * (s k X * q X) := fun j =>
    Finset.measurable_sum _ fun k _ => m3 j k
  have m6 : Measurable fun X => ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
      s j X * (s k X * q X) := Finset.measurable_sum _ fun j _ => m5 j
  have m7 : Measurable fun X => ∑ j ∈ univ.erase i, E j X * (w j X * q X) +
      ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, s j X * (s k X * q X) := m4.add m6
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hc : (Fintype.card ι : ℝ≥0∞) = ENNReal.ofReal N := (ENNReal.ofReal_natCast _).symm
  calc ∫⁻ X, ENNReal.ofReal (allIn Φ X ^ 2 * atomDensity S (gasWave S η θ) i X)
      ≤ ∫⁻ X, (ENNReal.ofReal (1 + δ⁻¹) * (W X * q X) + ENNReal.ofReal (1 + δ) *
        (∑ j ∈ univ.erase i, E j X * (w j X * q X) + ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
          s j X * (s k X * q X))) := lintegral_mono hpt
    _ = ENNReal.ofReal (1 + δ⁻¹) * (∫⁻ X, W X * q X) + ENNReal.ofReal (1 + δ) *
          (∑ j ∈ univ.erase i, (∫⁻ X, E j X * (w j X * q X)) +
            ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, ∫⁻ X, s j X * (s k X * q X)) := by
        rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1,
          lintegral_const_mul _ m7, lintegral_add_left m4, lintegral_finsetSum _ fun j _ => m2 j,
          lintegral_finsetSum _ fun j _ => m5 j]
        congr 3
        exact sum_congr rfl fun j _ => lintegral_finsetSum _ fun k _ => m3 j k
    _ ≤ ENNReal.ofReal (1 + δ⁻¹) * (ENNReal.ofReal (D / J) * Z) + ENNReal.ofReal (1 + δ) *
          (∑ j : ι, ENNReal.ofReal (P / J) * (E₀ j + ENNReal.ofReal ω * Z) +
            ∑ _j : ι, ∑ _k : ι, ENNReal.ofReal ((K / J) ^ 2) * Z) := by
        refine add_le_add (mul_le_mul_right t1 _) (mul_le_mul_right (add_le_add ?_ ?_) _)
        · exact (sum_le_sum t2).trans (sum_le_sum_of_subset (subset_univ _))
        · refine (sum_le_sum fun j hj => (sum_le_sum (t3 j hj)).trans
            (sum_le_sum_of_subset (subset_univ _))).trans (sum_le_sum_of_subset (subset_univ _))
    _ = _ := by
        have hPJ : 0 ≤ P / J := by positivity
        have hp1 : 0 ≤ N * (P / J * ω) := by positivity
        have hp2 : 0 ≤ N ^ 2 * (K / J) ^ 2 := by positivity
        rw [← mul_sum, sum_add_distrib]
        simp only [sum_const, card_univ, nsmul_eq_mul, hc]
        rw [ENNReal.ofReal_add (mul_nonneg h1δ (div_nonneg hD0 hJ.le))
          (mul_nonneg h2δ (add_nonneg hp1 hp2)), ENNReal.ofReal_mul h1δ, ENNReal.ofReal_mul h2δ,
          ENNReal.ofReal_mul h2δ, ENNReal.ofReal_add hp1 hp2, ENNReal.ofReal_mul hN0, ENNReal.ofReal_mul hPJ,
          ENNReal.ofReal_mul (sq_nonneg N), ENNReal.ofReal_pow hN0]
        ring

include hU hη hη4 hΦ h0 h1 hθ hθc hθ0 hθ1 in
/-- **The condensate at the place of an atom.** The mean of `1 - Φ(xⱼ)²` is at most
`(∫χ² - ∫Φ²χ²)/J`, with `χ = Φθ`. -/
lemma lintegral_one_sub_le {J : ℝ} (hJ : 0 < J)
    (hJN : J ≤ (∫ x, (Φ x * θ x) ^ 2) - Fintype.card ι * pairVolume S η) (j : ι) :
    ∫⁻ X : ι → Pos 3, ENNReal.ofReal (1 - Φ (X j) ^ 2) * trapSq S η Φ θ X ≤
      ENNReal.ofReal ((∫ x, (1 - Φ x ^ 2) * (Φ x * θ x) ^ 2) / J) * ∫⁻ X : ι → Pos 3, trapSq S η Φ θ X := by
  set χ : Pos 3 → ℝ := fun x => Φ x * θ x with hχdef
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => mul_nonneg (h0 x).le (hθ0 x)
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => (mul_le_of_le_one_left (hθ0 x) (h1 x)).trans (hθ1 x)
  have hχc : Continuous χ := hΦ.continuous.mul hθ.continuous
  have hχi : Integrable fun x => χ x ^ 2 := integrable_sq_mul hθc hΦ.continuous hθ.continuous
  have hΦ1 : ∀ x, 0 ≤ 1 - Φ x ^ 2 := fun x => sub_nonneg.2 (pow_le_one₀ (h0 x).le (h1 x))
  have hc : Continuous fun x => (1 - Φ x ^ 2) * χ x ^ 2 :=
    (continuous_const.sub (hΦ.continuous.pow 2)).mul (hχc.pow 2)
  have hi : Integrable fun x => (1 - Φ x ^ 2) * χ x ^ 2 := by
    refine hχi.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hΦ1 x) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [sq_nonneg (Φ x)])
  have h := remove_atom_space S hU hη hη4 hχ0 hχ1 hχc hχi hJ hJN (notMem_erase j univ)
    (integral_nonneg fun x => mul_nonneg (hΦ1 x) (sq_nonneg _)) (F := fun _ => 1)
    (H := fun X => ENNReal.ofReal ((1 - Φ (X j) ^ 2) * χ (X j) ^ 2)) measurable_const
    (hc.measurable.comp (measurable_pi_apply j)).ennreal_ofReal (fun _ _ => rfl) fun X => by
      simp only [update_self]
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => mul_nonneg (hΦ1 x) (sq_nonneg _))]
  simp only [one_mul, insert_erase (mem_univ j)] at h
  refine le_trans (lintegral_mono fun X => ?_) h
  rw [← ENNReal.ofReal_mul (hΦ1 _), ← ENNReal.ofReal_mul (mul_nonneg (hΦ1 _) (sq_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hΦ1 _)
  have h3 := groupWave_insert S (η := η) (χ := χ) (notMem_erase j univ) X
  rw [insert_erase (mem_univ j)] at h3
  have h4 := others_mem S hη hη4 (univ.erase j) X (X j)
  rw [h3, ← mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (n := 2) h4.1 h4.2))
  ring

/-- The part of the energy per atom that vanishes in the limit: the price `D` of the cut-off, the change `ω`
of `Φ²` over the size of a pair, and three atoms close together. -/
noncomputable def trapLoss (S : ShortRange) (η δ D J ω N : ℝ) : ℝ :=
  (1 + δ⁻¹) * (D / J) +
    (1 + δ) * (N * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J * ω) +
      N ^ 2 * (slopeMass S η / J) ^ 2)

include hU hη hη4 hΦ h0 h1 hθ hθc hθ0 hθ1 in
/-- **The energy of the wave in the trap**, in units of `ħ²/2m`, for any number `N` of atoms that leave room.
The condensate has `W - ΔΦ/Φ ≤ ν - 2bΦ²`, where `bΦ²` is the energy per atom of a uniform gas of the density
of the condensate. -/
theorem trapWave_energy_le {W : Pos 3 → ℝ} (hW : Continuous W) {δ J ω ν b : ℝ} (hδ : 0 < δ) (hJ : 0 < J)
    (hω : 0 ≤ ω) (hJN : J ≤ (∫ x, (Φ x * θ x) ^ 2) - Fintype.card ι * pairVolume S η)
    (hωΦ : ∀ x y, eucl (x - y) ≤ trialRange S η → Φ x ^ 2 ≤ Φ y ^ 2 + ω)
    (hq : ∀ x, W x - lapR Φ x / Φ x ≤ ν - 2 * b * Φ x ^ 2)
    (hb : Fintype.card ι * ((1 + δ) * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J)) ≤
      2 * b) :
    IsWave S (gasWave (ι := ι) S η fun x => Φ x * θ x) ∧
    HasCompactSupport (gasWave (ι := ι) S η fun x => Φ x * θ x) ∧
    0 < ∫ X, ‖gasWave (ι := ι) S η (fun x => Φ x * θ x) X‖ ^ 2 ∧
    ∫ X, ∑ i, (atomDensity S (gasWave (ι := ι) S η fun x => Φ x * θ x) i X +
        W (X i) * ‖gasWave (ι := ι) S η (fun x => Φ x * θ x) X‖ ^ 2) ≤
      Fintype.card ι * (ν + trapLoss S η δ (∫ x, Φ x ^ 2 * gradSq (fun y => (θ y : ℂ)) x) J ω (Fintype.card ι) -
        (2 * b - Fintype.card ι *
          ((1 + δ) * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J))) *
          (1 - (∫ x, (1 - Φ x ^ 2) * (Φ x * θ x) ^ 2) / J)) *
        ∫ X, ‖gasWave (ι := ι) S η (fun x => Φ x * θ x) X‖ ^ 2 := by
  set Ψ : (ι → Pos 3) → ℂ := gasWave S η fun x => Φ x * θ x with hΨ
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  set D := ∫ x, Φ x ^ 2 * gradSq (fun y => (θ y : ℂ)) x with hD
  set β := (1 + δ) * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J) with hβ
  set r := ∫ x, (1 - Φ x ^ 2) * (Φ x * θ x) ^ 2 with hr
  have ha := scatteringLength_nonneg S hU
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hβ0 : 0 ≤ β := by positivity
  have hΦ1 : ∀ x, 0 ≤ 1 - Φ x ^ 2 := fun x => sub_nonneg.2 (pow_le_one₀ (h0 x).le (h1 x))
  have hr0 : 0 ≤ r := integral_nonneg fun x => mul_nonneg (hΦ1 x) (sq_nonneg _)
  have hD0 : 0 ≤ D := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hχC : ContDiff ℝ 1 fun x => Φ x * θ x := (hΦ.of_le (by norm_num)).mul hθ
  have hw : IsWave S Ψ := isWave_gasWave S hU hη hη4 hχC
  have hc : HasCompactSupport Ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun _ : ι => hθc) fun X hX i _ => ?_
    refine subset_tsupport _ fun h => hX ?_
    rw [hΨ, gasWave, prod_eq_zero (mem_univ i) (by rw [h, mul_zero]), zero_mul, Complex.ofReal_zero]
  have e1 : ∀ X, trapSq S η Φ θ X = ENNReal.ofReal (‖Ψ X‖ ^ 2) := fun X => by
    rw [hΨ, gasWave_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have i0 : Integrable fun X => ‖Ψ X‖ ^ 2 := by
    simpa using integrable_weight hc (continuous_const (y := (1 : ℝ))) hw.contDiff.continuous
  set n := ∫ X, ‖Ψ X‖ ^ 2 with hn
  have hn0 : 0 ≤ n := integral_nonneg fun X => sq_nonneg _
  have e2 : ∫⁻ X : ι → Pos 3, trapSq S η Φ θ X = ENNReal.ofReal n := by
    simp only [e1]
    rw [hn, ofReal_integral_eq_lintegral_ofReal i0 (ae_of_all _ fun X => sq_nonneg _)]
  have hnpos : 0 < n := by
    have h2 := lintegral_groupWave_ne_zero (ι := ι) S hU hη hη4 (χ := fun x => Φ x * θ x)
      (fun x => mul_nonneg (h0 x).le (hθ0 x)) (fun x => (mul_le_of_le_one_left (hθ0 x) (h1 x)).trans (hθ1 x))
      hχC.continuous (integrable_sq_mul hθc hΦ.continuous hθ.continuous) hJ hJN
    rw [show ∫⁻ X : ι → Pos 3, ENNReal.ofReal (groupWave S η (fun x => Φ x * θ x) univ X ^ 2) =
      ENNReal.ofReal n from e2] at h2
    exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h2)
  -- the condensate at the place of an atom
  set d : ι → ℝ := fun j => ∫ X, Φ (X j) ^ 2 * ‖Ψ X‖ ^ 2 with hd
  have id : ∀ j, Integrable fun X => Φ (X j) ^ 2 * ‖Ψ X‖ ^ 2 := fun j =>
    integrable_weight hc ((hΦ.continuous.comp (continuous_apply j)).pow 2) hw.contDiff.continuous
  have hd0 : ∀ j, 0 ≤ d j := fun j => integral_nonneg fun X => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have e3 : ∀ j, ∫⁻ X : ι → Pos 3, ENNReal.ofReal (Φ (X j) ^ 2) * trapSq S η Φ θ X = ENNReal.ofReal (d j) :=
    fun j => by
      rw [hd, ofReal_integral_eq_lintegral_ofReal (id j)
        (ae_of_all _ fun X => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      refine lintegral_congr fun X => ?_
      rw [e1, ENNReal.ofReal_mul (sq_nonneg _)]
  have hdge : ∀ j, (1 - r / J) * n ≤ d j := fun j => by
    have h2 := lintegral_one_sub_le (ι := ι) S hU hη hη4 hΦ h0 h1 hθ hθc hθ0 hθ1 hJ hJN j
    have i2 : Integrable fun X => (1 - Φ (X j) ^ 2) * ‖Ψ X‖ ^ 2 :=
      integrable_weight hc (continuous_const.sub ((hΦ.continuous.comp (continuous_apply j)).pow 2))
        hw.contDiff.continuous
    have e4 : ∫⁻ X : ι → Pos 3, ENNReal.ofReal (1 - Φ (X j) ^ 2) * trapSq S η Φ θ X =
        ENNReal.ofReal (n - d j) := by
      rw [hn, hd, ← integral_sub i0 (id j)]
      have h3 : ∀ X, ‖Ψ X‖ ^ 2 - Φ (X j) ^ 2 * ‖Ψ X‖ ^ 2 = (1 - Φ (X j) ^ 2) * ‖Ψ X‖ ^ 2 := fun X => by ring
      simp only [h3]
      rw [ofReal_integral_eq_lintegral_ofReal i2
        (ae_of_all _ fun X => mul_nonneg (hΦ1 _) (sq_nonneg _))]
      refine lintegral_congr fun X => ?_
      rw [e1, ENNReal.ofReal_mul (hΦ1 _)]
    rw [e4, e2, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    linarith
  -- the energy without the trap
  obtain ⟨i3, h3⟩ := integral_trapped_eq hΦ h0 hc hw hW
  rw [quot_gasWave S h0] at i3 h3
  set L := trapLoss S η δ D J ω N with hL
  have hL0 : 0 ≤ L := by
    have := mul_nonneg hD0 hJ.le
    rw [hL, trapLoss]
    positivity
  have hF := isWave_gasWave (ι := ι) S hU hη hη4 hθ
  have hF0 : ∀ i X, 0 ≤ atomDensity S (gasWave (ι := ι) S η θ) i X := fun i X =>
    (gradAt_nonneg _ i X).trans (atomDensity_ge hU hF i X)
  have h4 : ∫ X, allIn Φ X ^ 2 * ∑ i, atomDensity S (gasWave (ι := ι) S η θ) i X ≤
      N * (L * n + β * ∑ j, d j) := by
    have h5 : 0 ≤ N * (L * n + β * ∑ j, d j) :=
      mul_nonneg hN0 (add_nonneg (mul_nonneg hL0 hn0) (mul_nonneg hβ0 (sum_nonneg fun j _ => hd0 j)))
    rw [← ENNReal.ofReal_le_ofReal_iff h5, ofReal_integral_eq_lintegral_ofReal i3
      (ae_of_all _ fun X => mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => hF0 i X))]
    have m1 : ∀ i, Measurable fun X => ENNReal.ofReal
        (allIn Φ X ^ 2 * atomDensity S (gasWave (ι := ι) S η θ) i X) := fun i =>
      (((contDiff_allIn hΦ).continuous.pow 2).measurable.mul
        (measurable_atomDensity hF.contDiff i)).ennreal_ofReal
    have e5 : ∀ X, ENNReal.ofReal (allIn Φ X ^ 2 * ∑ i, atomDensity S (gasWave (ι := ι) S η θ) i X) =
        ∑ i, ENNReal.ofReal (allIn Φ X ^ 2 * atomDensity S (gasWave (ι := ι) S η θ) i X) := fun X => by
      rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hF0 i X)]
    simp only [e5]
    rw [lintegral_finsetSum _ fun i _ => m1 i]
    refine (sum_le_sum fun i _ => lintegral_weighted_le S hU hη hη4 hΦ h0 h1 hθ hθc hθ0 hθ1 hδ hJ hω hJN hωΦ
      i).trans (le_of_eq ?_)
    simp only [e2, e3]
    rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => hd0 j,
      ENNReal.ofReal_mul hN0, ENNReal.ofReal_add (mul_nonneg hL0 hn0)
        (mul_nonneg hβ0 (sum_nonneg fun j _ => hd0 j)), ENNReal.ofReal_mul hL0, ENNReal.ofReal_mul hβ0,
      ENNReal.ofReal_natCast]
    rfl
  -- the potential
  have hqc : Continuous fun x => W x - lapR Φ x / Φ x :=
    hW.sub ((continuous_lapR hΦ).div hΦ.continuous fun x => (h0 x).ne')
  have h5 : ∫ X, ∑ i, (W (X i) - lapR Φ (X i) / Φ (X i)) * ‖Ψ X‖ ^ 2 ≤ N * ν * n - 2 * b * ∑ j, d j := by
    have i5 : ∀ i : ι, Integrable fun X => (W (X i) - lapR Φ (X i) / Φ (X i)) * ‖Ψ X‖ ^ 2 := fun i =>
      integrable_weight hc (hqc.comp (continuous_apply i)) hw.contDiff.continuous
    rw [integral_finsetSum _ fun i _ => i5 i]
    have h6 : ∀ i, ∫ X, (W (X i) - lapR Φ (X i) / Φ (X i)) * ‖Ψ X‖ ^ 2 ≤ ν * n - 2 * b * d i := fun i => by
      rw [hn, hd, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub (i0.const_mul _) ((id i).const_mul _)]
      refine integral_mono (i5 i) ((i0.const_mul _).sub ((id i).const_mul _)) fun X => ?_
      have := mul_le_mul_of_nonneg_right (hq (X i)) (sq_nonneg ‖Ψ X‖)
      simp only
      linarith
    refine (sum_le_sum fun i _ => h6 i).trans (le_of_eq ?_)
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    ring
  refine ⟨hw, hc, hnpos, ?_⟩
  rw [h3]
  have h6 : N * ((1 - r / J) * n) ≤ ∑ j, d j := by
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) => hdge j
    rwa [sum_const, card_univ, nsmul_eq_mul] at this
  have h7 := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 hb)
  refine (add_le_add h4 h5).trans ?_
  linear_combination h7

end Bounds

end PhyslibColdAtoms.DiluteGas
