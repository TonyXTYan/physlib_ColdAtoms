/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.BoxGap

/-!
# The average of the soft potential over a cube

## Overview

Dyson's lemma leaves a soft potential between each atom and its nearest neighbour. Here its average
over independent atoms, spread evenly over a cube of side `ℓ`, is bounded from below: up to effects of
the walls and of a third atom nearby, it is `4π/ℓ³` for each ordered pair.

## Key results

* `isSoft_shell` : the weight that is constant between the range of the potential and a radius `R`.
* `softAt_ge` : the nearest neighbour is the only one unless a third atom is within `R`.
* `integral_soft_ge` : `⟨∑ᵢ w(nearest)⟩ ≥ N(N-1) (4π/ℓ³) ((1 - 2R/ℓ)³ - (N-2)(4π/3)(R/ℓ)³)`.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function
open ManyAtoms (Pos)
open Scattering (ShortRange Space3)
open scoped ENNReal

/-! ## A. The weight -/

/-- The constant weight between the radii `R₀` and `R`, with `∫ r² w dr = 1`. -/
noncomputable def shell (R₀ R r : ℝ) : ℝ := (Set.Ioo R₀ R).indicator (fun _ => 3 / (R ^ 3 - R₀ ^ 3)) r

variable {R₀ R : ℝ}

lemma cube_sub_pos (h0 : 0 ≤ R₀) (h : R₀ < R) : 0 < R ^ 3 - R₀ ^ 3 :=
  sub_pos.2 (pow_lt_pow_left₀ h h0 three_ne_zero)

lemma measurable_shell : Measurable (shell R₀ R) := measurable_const.indicator measurableSet_Ioo

lemma shell_nonneg (h0 : 0 ≤ R₀) (h : R₀ < R) (r : ℝ) : 0 ≤ shell R₀ R r :=
  Set.indicator_nonneg (fun _ _ => (div_pos three_pos (cube_sub_pos h0 h)).le) r

lemma shell_le (h0 : 0 ≤ R₀) (h : R₀ < R) (r : ℝ) : shell R₀ R r ≤ 3 / (R ^ 3 - R₀ ^ 3) :=
  Set.indicator_le_self' (fun _ _ => (div_pos three_pos (cube_sub_pos h0 h)).le) r

lemma shell_eq_zero {r : ℝ} (h : R ≤ r) : shell R₀ R r = 0 :=
  Set.indicator_of_notMem (fun h2 => (h2.2.trans_le h).false) _

lemma lintegral_shell (h0 : 0 ≤ R₀) (h : R₀ < R) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * shell R₀ R r) = 1 := by
  have hp := cube_sub_pos h0 h
  have e : ∀ r, ENNReal.ofReal (r ^ 2 * shell R₀ R r) =
      (Set.Ioo R₀ R).indicator (fun r => ENNReal.ofReal (r ^ 2 * (3 / (R ^ 3 - R₀ ^ 3)))) r := fun r => by
    by_cases hr : r ∈ Set.Ioo R₀ R <;> simp [shell, hr]
  simp only [e]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.2 (show Set.Ioo R₀ R ⊆ Set.Ioi 0 from fun r hr => h0.trans_lt hr.1), restrict_Ioo_eq_restrict_Ioc]
  have hc : Continuous fun r : ℝ => r ^ 2 * (3 / (R ^ 3 - R₀ ^ 3)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal ((hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (ae_of_all _ fun r => by positivity), ← intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_mul_const, integral_pow]
  norm_num
  field_simp

/-- The constant weight may stand for the strong potential. -/
theorem isSoft_shell (S : ShortRange) (h : S.range < R) :
    IsSoft S (shell S.range R) (3 / (R ^ 3 - S.range ^ 3)) where
  meas := measurable_shell
  nonneg := shell_nonneg (S.core_nonneg.trans S.core_le) h
  le := shell_le (S.core_nonneg.trans S.core_le) h
  zero _ hr := Set.indicator_of_notMem (fun h2 => (h2.1.trans_le hr).false) _
  mass := (lintegral_shell (S.core_nonneg.trans S.core_le) h).le

/-! ## B. Integrals over space -/

/-- `∫ g(|x|) d³x = 4π ∫ r² g(r) dr`. -/
lemma lintegral_eucl {g : ℝ → ℝ} (hg : Measurable g) :
    ∫⁻ x : Pos 3, ENNReal.ofReal (g (eucl x)) =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * g r) := by
  have hm : Measurable fun x : Pos 3 => ENNReal.ofReal (g (eucl x)) :=
    (hg.comp continuous_eucl.measurable).ennreal_ofReal
  rw [lintegral_polar hm]
  have h1 : ∀ n : Dir, ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
      ENNReal.ofReal (g (eucl (r • unit n))) = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * g r) :=
    fun n => setLIntegral_congr_fun measurableSet_Ioi fun r hr => by
      have hr0 : (0 : ℝ) < r := hr
      rw [eucl_smul, eucl_unit, mul_one, abs_of_pos hr0, ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [h1]
  rw [lintegral_const, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three, mul_comm]
  congr 1
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul]
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- The volume of a ball. -/
lemma volume_eucl_lt (hR : 0 ≤ R) (x : Pos 3) :
    volume {y : Pos 3 | eucl (x - y) < R} = ENNReal.ofReal (4 / 3 * Real.pi * R ^ 3) := by
  have hv := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.measure_preimage
    (measurableSet_ball (x := (WithLp.toLp 2 x : Space3)) (ε := R)).nullMeasurableSet
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (by positivity)]
    at hv
  rw [show 4 / 3 * Real.pi * R ^ 3 = R ^ 3 * (Real.pi * 4 / 3) by ring, ← hv]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, eucl_sub_comm x y]
  rfl

/-! ## C. Averages over the cube -/

section Averages

variable {ℓ : ℝ}

lemma cubeUnif_eq (hℓ : 0 < ℓ) :
    cubeUnif ℓ = (ENNReal.ofReal (ℓ ^ 3))⁻¹ • volume.restrict (cube ℓ) := by
  have := lineUnif_isProbability hℓ
  refine (Measure.pi_eq fun s hs => ?_)
  rw [_root_.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), cube, ← Set.pi_inter_distrib,
    volume_pi, Measure.pi_pi]
  simp only [lineUnif, ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc, sub_zero,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, smul_eq_mul, Set.inter_comm]
  rw [ENNReal.ofReal_pow hℓ.le, ENNReal.inv_pow]

lemma lintegral_cubeUnif (hℓ : 0 < ℓ) (F : Pos 3 → ℝ≥0∞) :
    ∫⁻ x, F x ∂cubeUnif ℓ = (ENNReal.ofReal (ℓ ^ 3))⁻¹ * ∫⁻ x in cube ℓ, F x := by
  rw [cubeUnif_eq hℓ, lintegral_smul_measure, smul_eq_mul]

lemma cubeUnif_le (hℓ : 0 < ℓ) (F : Pos 3 → ℝ≥0∞) :
    ∫⁻ x, F x ∂cubeUnif ℓ ≤ (ENNReal.ofReal (ℓ ^ 3))⁻¹ * ∫⁻ x, F x := by
  rw [lintegral_cubeUnif hℓ]
  exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Two atoms**: the average of `w(xᵢ - xⱼ)` is at least `4π/ℓ³` times the share of the cube that is
farther than `R` from the walls. -/
lemma lintegral_pair_ge (h0 : 0 ≤ R₀) (h : R₀ < R) (hℓ : 2 * R ≤ ℓ) {i j : ι} (hij : i ≠ j) :
    ENNReal.ofReal (4 * Real.pi / ℓ ^ 3 * (1 - 2 * R / ℓ) ^ 3) ≤
      ∫⁻ X : ι → Pos 3, ENNReal.ofReal (shell R₀ R (eucl (X i - X j)))
        ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := by
  have hR : 0 < R := h0.trans_lt h
  have hℓ0 : 0 < ℓ := by linarith
  have := lineUnif_isProbability hℓ0
  have := cubeUnif_isProbability hℓ0
  set A : Set (Pos 3) := Set.univ.pi fun _ => Set.Icc R (ℓ - R) with hA
  have hAm : MeasurableSet A := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hAv : cubeUnif ℓ A = ENNReal.ofReal ((1 - 2 * R / ℓ) ^ 3) := by
    rw [cubeUnif, hA, Measure.pi_pi]
    simp only [lineUnif, ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc, sub_zero,
      prod_const, card_univ, Fintype.card_fin]
    rw [Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc hR.le (by linarith)), Real.volume_Icc,
      ← ENNReal.ofReal_inv_of_pos hℓ0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (mul_nonneg (by positivity) (by linarith))]
    congr 2
    field_simp
    ring
  have hm : Measurable fun X : ι → Pos 3 => ENNReal.ofReal (shell R₀ R (eucl (X i - X j))) :=
    (measurable_shell.comp (continuous_eucl.comp (by fun_prop)).measurable).ennreal_ofReal
  have hm2 : Measurable fun X : ι → Pos 3 =>
      A.indicator (fun _ => ENNReal.ofReal (4 * Real.pi / ℓ ^ 3)) (X i) :=
    (measurable_const.indicator hAm).comp (measurable_pi_apply i)
  calc ENNReal.ofReal (4 * Real.pi / ℓ ^ 3 * (1 - 2 * R / ℓ) ^ 3)
      = ∫⁻ X : ι → Pos 3, A.indicator (fun _ => ENNReal.ofReal (4 * Real.pi / ℓ ^ 3)) (X i)
          ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := by
        rw [(measurePreserving_eval (fun _ : ι => cubeUnif ℓ) i).lintegral_comp
          (f := A.indicator fun _ => ENNReal.ofReal (4 * Real.pi / ℓ ^ 3))
          (measurable_const.indicator hAm), lintegral_indicator_const hAm, hAv,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine lintegral_le_of_lmarginal_le {j} hm2 hm fun X => ?_
        rw [lmarginal_singleton, lmarginal_singleton]
        simp only [update_of_ne hij, update_self]
        rw [lintegral_const, measure_univ, mul_one]
        by_cases hX : X i ∈ A
        · rw [Set.indicator_of_mem hX, lintegral_cubeUnif hℓ0]
          have h1 : ∫⁻ y in cube ℓ, ENNReal.ofReal (shell R₀ R (eucl (X i - y))) =
              ∫⁻ y, ENNReal.ofReal (shell R₀ R (eucl (X i - y))) := by
            rw [← lintegral_indicator measurableSet_cube]
            refine lintegral_congr fun y => ?_
            by_cases hy : y ∈ cube ℓ
            · rw [Set.indicator_of_mem hy]
            · rw [Set.indicator_of_notMem hy, shell_eq_zero, ENNReal.ofReal_zero]
              by_contra hlt
              push Not at hlt
              refine hy fun a _ => ?_
              have h2 := abs_le.1 ((abs_apply_le_eucl (X i - y) a).trans hlt.le)
              have h3 := hX a (Set.mem_univ a)
              simp only [Pi.sub_apply] at h2
              exact ⟨by linarith [h3.1, h2.2], by linarith [h3.2, h2.1]⟩
          have h2 : ∫⁻ y, ENNReal.ofReal (shell R₀ R (eucl (X i - y))) = ENNReal.ofReal (4 * Real.pi) := by
            rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (shell R₀ R (eucl y))) (X i),
              lintegral_eucl measurable_shell, lintegral_shell h0 h, mul_one]
          rw [h1, h2, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by rw [div_eq_inv_mul])
        · rw [Set.indicator_of_notMem hX]
          exact zero_le

/-- **Three atoms**: both `j` and `k` close to `i`. -/
lemma lintegral_triple_le (h0 : 0 ≤ R₀) (h : R₀ < R) (hℓ : 0 < ℓ) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    ∫⁻ X : ι → Pos 3, ENNReal.ofReal (shell R₀ R (eucl (X i - X j))) *
        {y : Pos 3 | eucl (X i - y) < R}.indicator 1 (X k) ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤
      ENNReal.ofReal (4 * Real.pi / ℓ ^ 3 * (4 / 3 * Real.pi * (R / ℓ) ^ 3)) := by
  have hR : 0 < R := h0.trans_lt h
  have := lineUnif_isProbability hℓ
  have := cubeUnif_isProbability hℓ
  have hm : Measurable fun X : ι → Pos 3 => ENNReal.ofReal (shell R₀ R (eucl (X i - X j))) :=
    (measurable_shell.comp (continuous_eucl.comp (by fun_prop)).measurable).ennreal_ofReal
  have hms : Measurable fun X : ι → Pos 3 =>
      {y : Pos 3 | eucl (X i - y) < R}.indicator (1 : Pos 3 → ℝ≥0∞) (X k) := by
    have h1 : (fun X : ι → Pos 3 => {y : Pos 3 | eucl (X i - y) < R}.indicator (1 : Pos 3 → ℝ≥0∞) (X k)) =
        {X : ι → Pos 3 | eucl (X i - X k) < R}.indicator 1 := by
      ext X; simp [Set.indicator]
    rw [h1]
    exact measurable_one.indicator (isOpen_lt (continuous_eucl.comp (by fun_prop))
      continuous_const).measurableSet
  set q : ℝ≥0∞ := ENNReal.ofReal (4 / 3 * Real.pi * (R / ℓ) ^ 3) with hq
  -- first over `k`
  have h1 : ∫⁻ X : ι → Pos 3, ENNReal.ofReal (shell R₀ R (eucl (X i - X j))) *
        {y : Pos 3 | eucl (X i - y) < R}.indicator 1 (X k) ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤
      ∫⁻ X : ι → Pos 3, ENNReal.ofReal (shell R₀ R (eucl (X i - X j))) * q
        ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := by
    refine lintegral_le_of_lmarginal_le {k} (hm.mul hms) (hm.mul_const q) fun X => ?_
    rw [lmarginal_singleton, lmarginal_singleton]
    simp only [update_of_ne hik, update_of_ne hjk, update_self]
    rw [lintegral_const, measure_univ, mul_one]
    have hBm : MeasurableSet {y : Pos 3 | eucl (X i - y) < R} :=
      (isOpen_lt (continuous_eucl.comp (by fun_prop)) continuous_const).measurableSet
    rw [lintegral_const_mul _ (measurable_one.indicator hBm)]
    gcongr
    refine (cubeUnif_le hℓ _).trans_eq ?_
    rw [lintegral_indicator_one hBm, volume_eucl_lt hR.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hq]
    congr 1
    field_simp
  -- then over `j`
  have h2 : ∫⁻ X : ι → Pos 3, ENNReal.ofReal (shell R₀ R (eucl (X i - X j)))
        ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤
      ∫⁻ _ : ι → Pos 3, ENNReal.ofReal (4 * Real.pi / ℓ ^ 3) ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := by
    refine lintegral_le_of_lmarginal_le {j} hm measurable_const fun X => ?_
    rw [lmarginal_singleton, lmarginal_singleton]
    simp only [update_of_ne hij, update_self]
    rw [lintegral_const, measure_univ, mul_one]
    refine (cubeUnif_le hℓ _).trans_eq ?_
    rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (shell R₀ R (eucl y))) (X i),
      lintegral_eucl measurable_shell, lintegral_shell h0 h, mul_one,
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [div_eq_inv_mul]
  rw [lintegral_const, measure_univ, mul_one] at h2
  refine h1.trans ?_
  rw [lintegral_mul_const _ hm, ENNReal.ofReal_mul (by positivity)]
  gcongr

end Averages

/-! ## D. The nearest neighbour -/

section Nearest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The soft potential from the nearest atom is at most its largest value. -/
lemma nearest_le {w : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hw : ∀ r, w r ≤ b) (J : Finset ι) (y : ι → Pos 3)
    (x : Pos 3) : nearest w J y x ≤ b := by
  classical
  rw [nearest]
  by_cases h : ∃ j ∈ J, x ∈ cell J y j
  · obtain ⟨j, hj, hx⟩ := h
    rw [sum_eq_single j]
    · rw [ite_eq_left hx]; exact hw _
    · intro k hk hkj
      rw [ite_eq_right fun h2 => Set.disjoint_left.1 (cell_disjoint y hk hj hkj) h2 hx]
    · exact fun h2 => absurd hj h2
  · push Not at h
    rw [sum_eq_zero fun j hj => ite_eq_right (h j hj)]
    exact hb

omit [Fintype ι] in
lemma nearest_nonneg {w : ℝ → ℝ} (hw : ∀ r, 0 ≤ w r) (J : Finset ι) (y : ι → Pos 3) (x : Pos 3) :
    0 ≤ nearest w J y x := by
  classical
  refine sum_nonneg fun j _ => ?_
  split_ifs
  exacts [hw _, le_rfl]

/-- Every atom within `R` counts, unless a third one is within `R` as well. -/
lemma softAt_ge (h0 : 0 ≤ R₀) (h : R₀ < R) (i : ι) (X : ι → Pos 3) :
    ∑ j ∈ univ.erase i, (shell R₀ R (eucl (X i - X j)) - ∑ k ∈ (univ.erase i).erase j,
        shell R₀ R (eucl (X i - X j)) * {y : Pos 3 | eucl (X i - y) < R}.indicator 1 (X k)) ≤
      softAt (shell R₀ R) i X := by
  classical
  have hn := shell_nonneg h0 h
  rw [softAt, nearest]
  refine sum_le_sum fun j _ => ?_
  have h1 : ∀ k, 0 ≤ shell R₀ R (eucl (X i - X j)) *
      {y : Pos 3 | eucl (X i - y) < R}.indicator (1 : Pos 3 → ℝ) (X k) := fun k =>
    mul_nonneg (hn _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  split_ifs with hc
  · linarith [sum_nonneg fun k (_ : k ∈ (univ.erase i).erase j) => h1 k]
  · rcases le_or_gt R (eucl (X i - X j)) with hR | hR
    · simp [shell_eq_zero hR]
    · simp only [cell, Set.mem_ofPred_eq, not_forall, not_lt] at hc
      obtain ⟨k, hk, hkj⟩ := hc
      have h2 := single_le_sum (fun k _ => h1 k) hk
      rw [Set.indicator_of_mem (show X k ∈ {y : Pos 3 | eucl (X i - y) < R} from hkj.trans_lt hR)] at h2
      simp only [Pi.one_apply, mul_one] at h2
      linarith

variable {ℓ : ℝ}

/-- **The average of the soft potential** of independent atoms in a cube. -/
theorem integral_soft_ge (h0 : 0 ≤ R₀) (h : R₀ < R) (hℓ : 2 * R ≤ ℓ) :
    (Fintype.card ι : ℝ) * (Fintype.card ι - 1) * (4 * Real.pi / ℓ ^ 3) *
        ((1 - 2 * R / ℓ) ^ 3 - (Fintype.card ι - 2) * (4 / 3 * Real.pi * (R / ℓ) ^ 3)) ≤
      ∫ X : ι → Pos 3, ∑ i, softAt (shell R₀ R) i X ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := by
  have hR : 0 < R := h0.trans_lt h
  have hℓ0 : 0 < ℓ := by linarith
  have := lineUnif_isProbability hℓ0
  have := cubeUnif_isProbability hℓ0
  set b := 3 / (R ^ 3 - R₀ ^ 3)
  have hb : 0 ≤ b := (div_pos three_pos (cube_sub_pos h0 h)).le
  have hn := shell_nonneg h0 h
  have hle := shell_le h0 h
  have hm : ∀ i j : ι, Measurable fun X : ι → Pos 3 => shell R₀ R (eucl (X i - X j)) := fun i j =>
    measurable_shell.comp (continuous_eucl.comp (by fun_prop)).measurable
  have hms : ∀ i k : ι, Measurable fun X : ι → Pos 3 =>
      {y : Pos 3 | eucl (X i - y) < R}.indicator (1 : Pos 3 → ℝ) (X k) := fun i k => by
    have h1 : (fun X : ι → Pos 3 => {y : Pos 3 | eucl (X i - y) < R}.indicator (1 : Pos 3 → ℝ) (X k)) =
        {X : ι → Pos 3 | eucl (X i - X k) < R}.indicator 1 := by
      ext X; simp [Set.indicator]
    rw [h1]
    exact measurable_one.indicator (isOpen_lt (continuous_eucl.comp (by fun_prop))
      continuous_const).measurableSet
  have hind : ∀ (i k : ι) (X : ι → Pos 3),
      0 ≤ {y : Pos 3 | eucl (X i - y) < R}.indicator (1 : Pos 3 → ℝ) (X k) ∧
        {y : Pos 3 | eucl (X i - y) < R}.indicator (1 : Pos 3 → ℝ) (X k) ≤ 1 := fun i k X =>
    ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) _, Set.indicator_le_self' (fun _ _ => zero_le_one) _⟩
  have i1 : ∀ i j : ι, Integrable (fun X : ι → Pos 3 => shell R₀ R (eucl (X i - X j)))
      (Measure.pi fun _ : ι => cubeUnif ℓ) := fun i j =>
    integrable_of_bdd (hm i j).aestronglyMeasurable (C := b) fun X => by
      rw [Real.norm_of_nonneg (hn _)]; exact hle _
  have i2 : ∀ i j k : ι, Integrable (fun X : ι → Pos 3 => shell R₀ R (eucl (X i - X j)) *
      {y : Pos 3 | eucl (X i - y) < R}.indicator (1 : Pos 3 → ℝ) (X k))
      (Measure.pi fun _ : ι => cubeUnif ℓ) := fun i j k =>
    integrable_of_bdd ((hm i j).mul (hms i k)).aestronglyMeasurable (C := b) fun X => by
      rw [Real.norm_of_nonneg (mul_nonneg (hn _) (hind i k X).1)]
      calc _ ≤ b * 1 := mul_le_mul (hle _) (hind i k X).2 (hind i k X).1 hb
        _ = b := mul_one b
  have p1 : ∀ i j : ι, i ≠ j → 4 * Real.pi / ℓ ^ 3 * (1 - 2 * R / ℓ) ^ 3 ≤
      ∫ X : ι → Pos 3, shell R₀ R (eucl (X i - X j)) ∂(Measure.pi fun _ : ι => cubeUnif ℓ) :=
    fun i j hij => by
      have h1 := lintegral_pair_ge (ι := ι) h0 h hℓ hij
      rw [← ofReal_integral_eq_lintegral_ofReal (i1 i j) (ae_of_all _ fun X => hn _)] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun X => hn _)).1 h1
  have p2 : ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k →
      ∫ X : ι → Pos 3, shell R₀ R (eucl (X i - X j)) *
        {y : Pos 3 | eucl (X i - y) < R}.indicator (1 : Pos 3 → ℝ) (X k)
          ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤
        4 * Real.pi / ℓ ^ 3 * (4 / 3 * Real.pi * (R / ℓ) ^ 3) := fun i j k hij hik hjk => by
    have h1 := lintegral_triple_le (ι := ι) h0 h hℓ0 hij hik hjk
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal (i2 i j k)
      (ae_of_all _ fun X => mul_nonneg (hn _) (hind i k X).1)]
    refine le_trans (le_of_eq (lintegral_congr fun X => ?_)) h1
    rw [ENNReal.ofReal_mul (hn _)]
    congr 1
    by_cases hX : X k ∈ {y : Pos 3 | eucl (X i - y) < R} <;> simp [hX]
  have i3 : Integrable (fun X : ι → Pos 3 => ∑ i, softAt (shell R₀ R) i X)
      (Measure.pi fun _ : ι => cubeUnif ℓ) := integrable_finsetSum _ fun i _ =>
    integrable_of_bdd (measurable_softAt measurable_shell i).aestronglyMeasurable (C := b) fun X => by
      rw [softAt, Real.norm_of_nonneg (nearest_nonneg hn _ _ _)]; exact nearest_le hb hle _ _ _
  set c := 4 * Real.pi / ℓ ^ 3
  set q := 4 / 3 * Real.pi * (R / ℓ) ^ 3
  have hbound : ∀ i : ι, ∀ j ∈ univ.erase i,
      c * (1 - 2 * R / ℓ) ^ 3 - (Fintype.card ι - 2) * (c * q) ≤
        ∫ X : ι → Pos 3, (shell R₀ R (eucl (X i - X j)) - ∑ k ∈ (univ.erase i).erase j,
          shell R₀ R (eucl (X i - X j)) * {y : Pos 3 | eucl (X i - y) < R}.indicator 1 (X k))
            ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := fun i j hj => by
    have hij := (ne_of_mem_erase hj).symm
    rw [integral_sub (i1 i j) (integrable_finsetSum _ fun k _ => i2 i j k),
      integral_finsetSum _ fun k _ => i2 i j k]
    refine sub_le_sub (p1 i j hij) ?_
    have h2 : 2 ≤ Fintype.card ι := by
      have := card_pos.2 ⟨j, hj⟩
      rw [card_erase_of_mem (mem_univ i), card_univ] at this
      omega
    have h3 : (((univ.erase i).erase j).card : ℝ) = Fintype.card ι - 2 := by
      rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Nat.sub_sub, Nat.cast_sub h2]
      norm_num
    calc _ ≤ ∑ k ∈ (univ.erase i).erase j, c * q := sum_le_sum fun k hk =>
          p2 i j k hij (ne_of_mem_erase (mem_of_mem_erase hk)).symm (ne_of_mem_erase hk).symm
      _ = _ := by rw [sum_const, nsmul_eq_mul, h3]
  calc _ = ∑ i : ι, ∑ _j ∈ univ.erase i, (c * (1 - 2 * R / ℓ) ^ 3 - (Fintype.card ι - 2) * (c * q)) := by
        simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos (Fintype.card ι) with h1 | h1
        · simp [h1]
        · rw [Nat.cast_sub h1]
          push_cast
          ring
    _ ≤ ∑ i : ι, ∑ j ∈ univ.erase i, ∫ X : ι → Pos 3, (shell R₀ R (eucl (X i - X j)) -
          ∑ k ∈ (univ.erase i).erase j, shell R₀ R (eucl (X i - X j)) *
            {y : Pos 3 | eucl (X i - y) < R}.indicator 1 (X k)) ∂(Measure.pi fun _ : ι => cubeUnif ℓ) :=
        sum_le_sum fun i _ => sum_le_sum fun j hj => hbound i j hj
    _ = ∫ X : ι → Pos 3, ∑ i, ∑ j ∈ univ.erase i, (shell R₀ R (eucl (X i - X j)) -
          ∑ k ∈ (univ.erase i).erase j, shell R₀ R (eucl (X i - X j)) *
            {y : Pos 3 | eucl (X i - y) < R}.indicator 1 (X k)) ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := by
        have i4 : ∀ i j : ι, Integrable (fun X : ι → Pos 3 => shell R₀ R (eucl (X i - X j)) -
          ∑ k ∈ (univ.erase i).erase j, shell R₀ R (eucl (X i - X j)) *
            {y : Pos 3 | eucl (X i - y) < R}.indicator 1 (X k)) (Measure.pi fun _ : ι => cubeUnif ℓ) :=
          fun i j => (i1 i j).sub (integrable_finsetSum _ fun k _ => i2 i j k)
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i4 i j]
        exact sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => i4 i j).symm
    _ ≤ _ := by
        refine integral_mono ?_ i3 fun X => sum_le_sum fun i _ => softAt_ge h0 h i X
        exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (i1 i j).sub (integrable_finsetSum _ fun k _ => i2 i j k)

end Nearest

end PhyslibColdAtoms.DiluteGas
