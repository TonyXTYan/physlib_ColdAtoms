/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Marginal
import PhyslibColdAtoms.Condensate.ManyAtoms
import PhyslibColdAtoms.DiluteGas.DysonRay

/-!
# Dyson's lemma for many atoms

## Overview

A strong repulsion of short range is traded for a weak one of longer range. For atoms at `x₁, …, x_N` in
a convex region the energy of every wave `Ψ`, however correlated, is at least that of a soft potential
between each atom and its nearest neighbour, whose strength is the scattering length `a`:

  `∑ᵢ (|∇ᵢΨ|² + ∑_{j≠i} U(xᵢ - xⱼ)|Ψ|²) ≥ a ∑ᵢ w(distance from i to its nearest neighbour) |Ψ|²`,

integrated over the positions of all atoms. Here `U = mV/ħ²`, and the weight `w ≥ 0` is anything that
vanishes within the range of `V` and has `∫ r² w dr ≤ 1`. The potential may be as strong as one likes, or
a hard core: only `a` is left of it.

## Idea

The region is divided into the cells of points that are nearest to one of the other atoms. A cell is
star-shaped about its atom, so the inequality for one ray applies along every ray from it.

## Key results

* `lintegral_polar` : an integral over space as one over directions and distances.
* `dyson_star` : one atom near another one, in a star-shaped region.
* `dyson_among` : one atom among many fixed ones.
* `share` : what is counted of the kinetic energy, less where all other atoms are far away.
* `dyson_atom` : one of `N` atoms, averaged over the positions of the others.

The sum over all atoms is `dyson_many` in `BoxEnergy`.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Set.Notation
open ManyAtoms (Pos partialD gradSq)
open Scattering (ShortRange Space3)
open scoped ENNReal

/-! ## A. Distances and directions -/

/-- The distance from the origin, `√(x² + y² + z²)`. -/
noncomputable def eucl (x : Pos 3) : ℝ := ‖(WithLp.toLp 2 x : Space3)‖

lemma eucl_sq (x : Pos 3) : eucl x ^ 2 = ∑ a, x a ^ 2 := by
  rw [eucl, EuclideanSpace.norm_sq_eq]
  simp

lemma eucl_nonneg (x : Pos 3) : 0 ≤ eucl x := norm_nonneg _

lemma continuous_eucl : Continuous eucl :=
  (PiLp.continuous_toLp 2 _).norm

lemma eucl_smul (t : ℝ) (x : Pos 3) : eucl (t • x) = |t| * eucl x := by
  rw [eucl, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, eucl]

lemma eucl_neg (x : Pos 3) : eucl (-x) = eucl x := by
  rw [eucl, WithLp.toLp_neg, norm_neg, eucl]

lemma eucl_sub_comm (x y : Pos 3) : eucl (x - y) = eucl (y - x) := by
  rw [← eucl_neg, neg_sub]

lemma abs_apply_le_eucl (x : Pos 3) (a : Fin 3) : |x a| ≤ eucl x := by
  refine abs_le_of_sq_le_sq ?_ (eucl_nonneg x)
  rw [eucl_sq]
  exact single_le_sum (f := fun a => x a ^ 2) (fun a _ => sq_nonneg _) (mem_univ a)

/-- A direction in space. -/
noncomputable abbrev Dir := Metric.sphere (0 : Space3) 1

/-- The unit vector of a direction. -/
noncomputable def unit (n : Dir) : Pos 3 := WithLp.ofLp (n : Space3)

lemma eucl_unit (n : Dir) : eucl (unit n) = 1 := by
  simp [eucl, unit]

lemma continuous_unit : Continuous unit :=
  (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val

/-- **An integral over space** as an integral over the directions and the distances. -/
theorem lintegral_polar {F : Pos 3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ n : Dir, (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * F (r • unit n))
      ∂(volume : Measure Space3).toSphere := by
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).lintegral_comp hF
  have hmp := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp
  rw [hd] at hmp
  set G : Space3 → ℝ≥0∞ := fun x => F (WithLp.ofLp x) with hG
  have hGm : Measurable G := hF.comp (PiLp.continuous_ofLp 2 _).measurable
  have h2 : ∫⁻ x, F x = ∫⁻ x, G x := h1.symm
  rw [h2, ← lintegral_add_compl G (measurableSet_singleton (0 : Space3))]
  have h3 : ∫⁻ x in {(0 : Space3)}, G x = 0 := by
    rw [Measure.restrict_eq_zero.2 (by simp)]; simp
  rw [h3, zero_add, ← lintegral_subtype_comap (measurableSet_singleton _).compl]
  set H : Dir × Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun z => G ((z.2 : ℝ) • (z.1 : Space3)) with hH
  have hHm : Measurable H := hGm.comp (by fun_prop)
  have h4 : ∀ x : ({(0)}ᶜ : Set Space3), G x = H (homeomorphUnitSphereProd Space3 x) := fun x => by
    have hx : ‖(x : Space3)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp only [hH, homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
      smul_smul, mul_inv_cancel₀ hx, one_smul]
  simp only [h4]
  rw [hmp.lintegral_comp hHm, lintegral_prod _ hHm.aemeasurable]
  refine lintegral_congr fun n => ?_
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (show Measurable fun r => H (n, r) from hHm.comp (measurable_const.prodMk measurable_id)),
    ← lintegral_subtype_comap measurableSet_Ioi]
  rfl

/-! ## B. One atom near another -/

section Star

variable (S : ShortRange)

/-- A weight that may stand for the strong potential `S`: not negative, zero within the range, bounded,
and with `∫ r² w dr ≤ 1`. -/
structure IsSoft (S : ShortRange) (w : ℝ → ℝ) (b : ℝ) : Prop where
  meas : Measurable w
  nonneg : ∀ r, 0 ≤ w r
  le : ∀ r, w r ≤ b
  zero : ∀ r, r ≤ S.range → w r = 0
  mass : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * w r) ≤ 1

variable {S}

/-- The slope of a wave along a ray is at most its gradient. -/
lemma norm_fderiv_unit_sq_le (φ : Pos 3 → ℂ) (x : Pos 3) (n : Dir) :
    ‖fderiv ℝ φ x (unit n)‖ ^ 2 ≤ gradSq φ x := by
  have h1 : fderiv ℝ φ x (unit n) = ∑ a, unit n a • partialD a φ x := by
    conv_lhs => rw [pi_eq_sum_univ' (unit n)]
    simp [partialD]
  have h2 : ∑ a, unit n a ^ 2 = 1 := by rw [← eucl_sq, eucl_unit, one_pow]
  rw [h1, gradSq]
  calc ‖∑ a, unit n a • partialD a φ x‖ ^ 2 ≤ (∑ a, |unit n a| * ‖partialD a φ x‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
        simp
    _ ≤ (∑ a, |unit n a| ^ 2) * ∑ a, ‖partialD a φ x‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp [h2]

lemma measurable_gradSq {φ : Pos 3 → ℂ} (hφ : ContDiff ℝ 1 φ) : Measurable (gradSq φ) := by
  have h := hφ.continuous_fderiv one_ne_zero
  unfold gradSq partialD
  fun_prop

/-- **Dyson's lemma in a star-shaped region** `B` about `y`: the energy of a wave near a repulsive centre
at `y` is at least `a ∫ w |φ|²`. -/
theorem dyson_star (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {w : ℝ → ℝ} {b : ℝ} (hw : IsSoft S w b)
    {φ : Pos 3 → ℂ} (hφ : ContDiff ℝ 1 φ) {y : Pos 3} (hc : ∀ x, eucl (x - y) < S.core → φ x = 0)
    {B : Set (Pos 3)} (hB : MeasurableSet B)
    (hs : ∀ x ∈ B, ∀ t : ℝ, 0 < t → t ≤ 1 → y + t • (x - y) ∈ B) :
    ∫⁻ x in B, ENNReal.ofReal (S.scatteringLength * (w (eucl (x - y)) * ‖φ x‖ ^ 2)) ≤
      ∫⁻ x in B, ENNReal.ofReal (gradSq φ x + S.U (eucl (x - y)) * ‖φ x‖ ^ 2) := by
  have ha : 0 ≤ S.scatteringLength := S.core_nonneg.trans (S.core_le_scatteringLength hU)
  have hφc := hφ.continuous
  have hdm : Measurable fun x => eucl (x - y) := (continuous_eucl.comp (by fun_prop)).measurable
  have m1 : Measurable fun x => ENNReal.ofReal
      (S.scatteringLength * (w (eucl (x - y)) * ‖φ x‖ ^ 2)) :=
    (((hw.meas.comp hdm).mul (hφc.norm.pow 2).measurable).const_mul _).ennreal_ofReal
  have m2 : Measurable fun x => ENNReal.ofReal (gradSq φ x + S.U (eucl (x - y)) * ‖φ x‖ ^ 2) :=
    ((measurable_gradSq hφ).add
      ((S.boundedBy.meas.comp hdm).mul (hφc.norm.pow 2).measurable)).ennreal_ofReal
  -- polar coordinates about `y`
  have hpol : ∀ {F : Pos 3 → ℝ≥0∞}, Measurable F → ∫⁻ x in B, F x =
      ∫⁻ n : Dir, (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * B.indicator F (y + r • unit n))
        ∂(volume : Measure Space3).toSphere := fun {F} hF => by
    rw [← lintegral_indicator hB, ← lintegral_add_left_eq_self (fun x => B.indicator F x) y]
    exact lintegral_polar ((hF.indicator hB).comp (measurable_const_add y))
  rw [hpol m1, hpol m2]
  refine lintegral_mono fun n => ?_
  -- one ray
  set f : ℝ → ℂ := fun r => φ (y + r • unit n) with hf
  set f' : ℝ → ℂ := fun r => fderiv ℝ φ (y + r • unit n) (unit n) with hf'
  have hline : ∀ r, HasDerivAt (fun r : ℝ => y + r • unit n) (unit n) r := fun r => by
    simpa using ((hasDerivAt_id r).smul_const (unit n)).const_add y
  have hd : ∀ r, HasDerivAt f (f' r) r := fun r =>
    ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r (hline r)
  have hcl : Continuous fun r : ℝ => y + r • unit n := by fun_prop
  have hdc : Continuous f' := ((hφ.continuous_fderiv one_ne_zero).comp hcl).clm_apply continuous_const
  have hfcont : Continuous f := hφc.comp hcl
  have he : ∀ r, 0 ≤ r → eucl (y + r • unit n - y) = r := fun r hr => by
    rw [add_sub_cancel_left, eucl_smul, eucl_unit, mul_one, abs_of_nonneg hr]
  have hfc : ∀ r, 0 ≤ r → r < S.core → f r = 0 := fun r hr hr2 => hc _ (by rwa [he r hr])
  have hUf : ∀ r, 0 ≤ r → 0 ≤ S.U r * ‖f r‖ ^ 2 := fun r hr => by
    rcases lt_or_ge r S.core with h | h
    · simp [hfc r hr h]
    · exact mul_nonneg (hU r h) (sq_nonneg _)
  set J : Set ℝ := {r | y + r • unit n ∈ B} with hJ
  have hJm : MeasurableSet J := hcl.measurable hB
  have hJs : ∀ R ∈ J, ∀ r, 0 < r → r ≤ R → r ∈ J := fun R hR r hr hrR => by
    have hR0 : 0 < R := hr.trans_le hrR
    have := hs _ hR (r / R) (by positivity) ((div_le_one hR0).2 hrR)
    rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hR0.ne'] at this
  set e : ℝ → ℝ := fun r => r ^ 2 * (‖f' r‖ ^ 2 + S.U r * ‖f r‖ ^ 2) with hedef
  set I : ℝ≥0∞ := ∫⁻ r in Set.Ioi (0 : ℝ), J.indicator (fun r => ENNReal.ofReal (e r)) r with hI
  have hie : ∀ a b, IntervalIntegrable e volume a b := fun a b => by
    have h3 := S.boundedBy.intervalIntegrable_mul (f := fun s => s ^ 2 * ‖f s‖ ^ 2) (by fun_prop) a b
    have h4 : Continuous fun r => r ^ 2 * ‖f' r‖ ^ 2 := by fun_prop
    refine ((h4.intervalIntegrable a b).add h3).congr fun s _ => ?_
    simp only [hedef]
    ring
  have hkey : ∀ R ∈ J, 0 < R → w R ≠ 0 → ENNReal.ofReal (S.scatteringLength * ‖f R‖ ^ 2) ≤ I := by
    intro R hR hR0 hwR
    have hRr : S.range < R := lt_of_not_ge fun h => hwR (hw.zero R h)
    have h1 := S.dyson_ray hU hd hdc hfc hRr.le (S.core_le.trans_lt hRr)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [intervalIntegral.integral_of_le hR0.le, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR0.le).1 (hie 0 R))
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr =>
        mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (hUf r hr.1.le))))]
    calc ∫⁻ r in Set.Ioc 0 R, ENNReal.ofReal (e r) =
          ∫⁻ r in Set.Ioc 0 R, J.indicator (fun r => ENNReal.ofReal (e r)) r :=
          setLIntegral_congr_fun measurableSet_Ioc fun r hr =>
            (Set.indicator_of_mem (s := J) (hJs R hR r hr.1 hr.2) fun r => ENNReal.ofReal (e r)).symm
      _ ≤ I := lintegral_mono_set Set.Ioc_subset_Ioi_self
  calc ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * B.indicator (fun x => ENNReal.ofReal
        (S.scatteringLength * (w (eucl (x - y)) * ‖φ x‖ ^ 2))) (y + r • unit n)
      ≤ ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * w r) * I := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
        have hr0 : (0 : ℝ) < r := hr
        by_cases hrJ : y + r • unit n ∈ B
        · rw [Set.indicator_of_mem hrJ, he r hr0.le]
          rcases eq_or_ne (w r) 0 with h | h
          · simp [h]
          · calc _ = ENNReal.ofReal (r ^ 2 * w r) * ENNReal.ofReal (S.scatteringLength * ‖f r‖ ^ 2) := by
                  rw [← ENNReal.ofReal_mul (sq_nonneg _),
                    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (hw.nonneg r))]
                  congr 1
                  simp only [hf]
                  ring
              _ ≤ _ := by gcongr; exact hkey r hrJ hr0 h
        · simp [Set.indicator_of_notMem hrJ]
    _ = (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * w r)) * I :=
        lintegral_mul_const _ ((measurable_id.pow_const 2).mul hw.meas).ennreal_ofReal
    _ ≤ 1 * I := by gcongr; exact hw.mass
    _ = I := one_mul I
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
        have hr0 : (0 : ℝ) < r := hr
        by_cases hrJ : y + r • unit n ∈ B
        · rw [Set.indicator_of_mem hrJ, Set.indicator_of_mem (s := J) hrJ, he r hr0.le,
            ← ENNReal.ofReal_mul (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _)
            (sq_nonneg _))
          exact norm_fderiv_unit_sq_le φ _ n
        · rw [Set.indicator_of_notMem (s := J) hrJ]
          exact zero_le

end Star

/-! ## C. One atom among many -/

section Among

variable {ι : Type*} [DecidableEq ι] {S : ShortRange}

/-- The points nearer to `y j` than to every other `y k`. -/
def cell (J : Finset ι) (y : ι → Pos 3) (j : ι) : Set (Pos 3) :=
  {x | ∀ k ∈ J.erase j, eucl (x - y j) < eucl (x - y k)}

open Classical in
/-- The soft potential between an atom at `x` and the nearest of the atoms at `y j`, `j ∈ J`. -/
noncomputable def nearest (w : ℝ → ℝ) (J : Finset ι) (y : ι → Pos 3) (x : Pos 3) : ℝ :=
  ∑ j ∈ J, if x ∈ cell J y j then w (eucl (x - y j)) else 0

lemma measurableSet_cell (J : Finset ι) (y : ι → Pos 3) (j : ι) : MeasurableSet (cell J y j) := by
  have : cell J y j = ⋂ k ∈ J.erase j, {x | eucl (x - y j) < eucl (x - y k)} := by
    ext x; simp [cell]
  rw [this]
  refine Finset.measurableSet_biInter _ fun k _ => ?_
  exact (isOpen_lt (continuous_eucl.comp (by fun_prop)) (continuous_eucl.comp (by fun_prop))).measurableSet

lemma cell_disjoint {J : Finset ι} (y : ι → Pos 3) {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j) :
    Disjoint (cell J y i) (cell J y j) :=
  Set.disjoint_left.2 fun _ h1 h2 =>
    lt_asymm (h1 j (mem_erase.2 ⟨hij.symm, hj⟩)) (h2 i (mem_erase.2 ⟨hij, hi⟩))

/-- A cell is star-shaped about its atom. -/
lemma cell_star (J : Finset ι) (y : ι → Pos 3) (j : ι) {x : Pos 3} (hx : x ∈ cell J y j) {t : ℝ}
    (h0 : 0 < t) (h1 : t ≤ 1) : y j + t • (x - y j) ∈ cell J y j := by
  intro k hk
  have h := hx k hk
  have e1 : ∀ z d : Pos 3, eucl z < eucl (z + d) ↔ 0 < 2 * ∑ a, z a * d a + ∑ a, d a ^ 2 := fun z d => by
    rw [← pow_lt_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero, eucl_sq, eucl_sq,
      ← sub_pos, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine iff_of_eq (congrArg _ (sum_congr rfl fun a _ => ?_))
    simp only [Pi.add_apply]
    ring
  have h2 : x - y k = (x - y j) + (y j - y k) := by abel
  have h3 : y j + t • (x - y j) - y k = t • (x - y j) + (y j - y k) := by abel
  rw [h2, e1] at h
  rw [add_sub_cancel_left, h3, e1]
  have h4 : ∑ a, (t • (x - y j)) a * (y j - y k) a = t * ∑ a, (x - y j) a * (y j - y k) a := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h4]
  have h5 : 0 ≤ ∑ a, (y j - y k) a ^ 2 := sum_nonneg fun a _ => sq_nonneg _
  nlinarith

open Classical in
/-- The share of the kinetic energy of an atom at `x` that is counted: all of it when one of the atoms at
`y j`, `j ∈ J`, is nearer than `R`, and `1 - d` of it otherwise. -/
noncomputable def share (d R : ℝ) (J : Finset ι) (y : ι → Pos 3) (x : Pos 3) : ℝ :=
  if ∃ j ∈ J, eucl (x - y j) < R then 1 else 1 - d

omit [DecidableEq ι] in
@[simp] lemma share_zero (R : ℝ) (J : Finset ι) (y : ι → Pos 3) (x : Pos 3) : share 0 R J y x = 1 := by
  simp [share]

omit [DecidableEq ι] in
lemma share_nonneg {d : ℝ} (hd : d ≤ 1) (R : ℝ) (J : Finset ι) (y : ι → Pos 3) (x : Pos 3) :
    0 ≤ share d R J y x := by
  unfold share; split_ifs <;> linarith

omit [DecidableEq ι] in
lemma share_le {d : ℝ} (hd : 0 ≤ d) (R : ℝ) (J : Finset ι) (y : ι → Pos 3) (x : Pos 3) :
    share d R J y x ≤ 1 := by
  unfold share; split_ifs <;> linarith

omit [DecidableEq ι] in
/-- More atoms around, more kinetic energy counted. -/
lemma share_mono {d : ℝ} (hd : 0 ≤ d) (R : ℝ) {J K : Finset ι} (h : J ⊆ K) (y : ι → Pos 3) (x : Pos 3) :
    share d R J y x ≤ share d R K y x := by
  unfold share
  split_ifs with h1 h2 h2
  · exact le_rfl
  · obtain ⟨j, hj, hj2⟩ := h1
    exact absurd ⟨j, h hj, hj2⟩ h2
  · linarith
  · exact le_rfl

omit [DecidableEq ι] in
/-- A share `ε` everywhere and the rest near other atoms is at most the share for `d ≤ 1 - ε`. -/
lemma share_split {d ε : ℝ} (hd : d ≤ 1 - ε) (R : ℝ) (J : Finset ι) (y : ι → Pos 3)
    (x : Pos 3) : ε + (1 - ε) * share 1 R J y x ≤ share d R J y x := by
  unfold share; split_ifs <;> linarith

/-- **One atom among fixed ones** in a convex region `Λ`: its kinetic energy nearer than `R` to one of
them, and its repulsion from all of them, are at least `a` times the soft potential from the nearest one,
if that vanishes beyond `R`. -/
theorem dyson_among (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {w : ℝ → ℝ} {b : ℝ} (hw : IsSoft S w b)
    {φ : Pos 3 → ℂ} (hφ : ContDiff ℝ 1 φ) {J : Finset ι} {y : ι → Pos 3}
    (hc : ∀ j ∈ J, ∀ x, eucl (x - y j) < S.core → φ x = 0) {Λ : Set (Pos 3)} (hΛ : Convex ℝ Λ)
    (hΛm : MeasurableSet Λ) (hy : ∀ j ∈ J, y j ∈ Λ) {R : ℝ}
    (hR : ∀ r, R ≤ r → w r = 0) :
    ∫⁻ x in Λ, ENNReal.ofReal (S.scatteringLength * (nearest w J y x * ‖φ x‖ ^ 2)) ≤
      ∫⁻ x in Λ, ENNReal.ofReal (share 1 R J y x * gradSq φ x + ∑ j ∈ J, S.U (eucl (x - y j)) * ‖φ x‖ ^ 2) := by
  classical
  have ha : 0 ≤ S.scatteringLength := S.core_nonneg.trans (S.core_le_scatteringLength hU)
  have hUφ : ∀ j ∈ J, ∀ x, 0 ≤ S.U (eucl (x - y j)) * ‖φ x‖ ^ 2 := fun j hj x => by
    rcases lt_or_ge (eucl (x - y j)) S.core with h | h
    · simp [hc j hj x h]
    · exact mul_nonneg (hU _ h) (sq_nonneg _)
  have hdm : ∀ j, Measurable fun x => eucl (x - y j) := fun j =>
    (continuous_eucl.comp (by fun_prop)).measurable
  have hdis : (J : Set ι).PairwiseDisjoint fun j => Λ ∩ cell J y j := fun i hi j hj hij =>
    (cell_disjoint y hi hj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hbm : ∀ j, MeasurableSet {x | eucl (x - y j) < R} := fun j => measurableSet_lt (hdm j) measurable_const
  calc ∫⁻ x in Λ, ENNReal.ofReal (S.scatteringLength * (nearest w J y x * ‖φ x‖ ^ 2))
      = ∫⁻ x in Λ, ∑ j ∈ J, (cell J y j).indicator (fun x => ENNReal.ofReal
          (S.scatteringLength * (w (eucl (x - y j)) * ‖φ x‖ ^ 2))) x := by
        refine lintegral_congr fun x => ?_
        rw [nearest, sum_mul, mul_sum, ENNReal.ofReal_sum_of_nonneg]
        · refine sum_congr rfl fun j _ => ?_
          by_cases h : x ∈ cell J y j <;> simp [h]
        · intro j _
          split_ifs
          · exact mul_nonneg ha (mul_nonneg (hw.nonneg _) (sq_nonneg _))
          · simp
    _ = ∑ j ∈ J, ∫⁻ x in Λ ∩ cell J y j, ENNReal.ofReal
          (S.scatteringLength * (w (eucl (x - y j)) * ‖φ x‖ ^ 2)) := by
        rw [lintegral_finsetSum]
        · refine sum_congr rfl fun j _ => ?_
          rw [lintegral_indicator (measurableSet_cell J y j), Measure.restrict_restrict
            (measurableSet_cell J y j), Set.inter_comm]
        · intro j _
          exact ((((hw.meas.comp (hdm j)).mul (hφ.continuous.norm.pow 2).measurable).const_mul
            _).ennreal_ofReal).indicator (measurableSet_cell J y j)
    _ ≤ ∑ j ∈ J, ∫⁻ x in Λ ∩ cell J y j, ENNReal.ofReal
          (share 1 R J y x * gradSq φ x + ∑ j ∈ J, S.U (eucl (x - y j)) * ‖φ x‖ ^ 2) := by
        refine sum_le_sum fun j hj => ?_
        have hin : (∫⁻ x in Λ ∩ cell J y j, ENNReal.ofReal
              (S.scatteringLength * (w (eucl (x - y j)) * ‖φ x‖ ^ 2))) =
            ∫⁻ x in Λ ∩ cell J y j ∩ {x | eucl (x - y j) < R}, ENNReal.ofReal
              (S.scatteringLength * (w (eucl (x - y j)) * ‖φ x‖ ^ 2)) := by
          rw [Set.inter_comm _ {x | eucl (x - y j) < R}, ← Measure.restrict_restrict (hbm j),
            ← lintegral_indicator (hbm j)]
          refine lintegral_congr fun x => ?_
          by_cases h : eucl (x - y j) < R
          · rw [Set.indicator_of_mem (s := {x | eucl (x - y j) < R}) h]
          · rw [Set.indicator_of_notMem (s := {x | eucl (x - y j) < R}) h, hR _ (not_lt.1 h)]
            simp
        rw [hin]
        refine le_trans ?_ (lintegral_mono_set (Set.inter_subset_left (t := {x | eucl (x - y j) < R})))
        refine (dyson_star hU hw hφ (hc j hj) ((hΛm.inter (measurableSet_cell J y j)).inter (hbm j))
          fun x hx t h0 h1 => ⟨⟨?_, cell_star J y j hx.1.2 h0 h1⟩, ?_⟩).trans ?_
        · have := hΛ (hy j hj) hx.1.1 (sub_nonneg.2 h1) h0.le (by ring)
          convert this using 1
          rw [smul_sub, sub_smul, one_smul]
          abel
        · have h2 : eucl (x - y j) < R := hx.2
          rw [Set.mem_ofPred_eq, add_sub_cancel_left, eucl_smul, abs_of_pos h0]
          exact (mul_le_of_le_one_left (eucl_nonneg _) h1).trans_lt h2
        · refine setLIntegral_mono' ((hΛm.inter (measurableSet_cell J y j)).inter (hbm j)) fun x hx =>
            ENNReal.ofReal_le_ofReal ?_
          have h2 : share 1 R J y x = 1 := by
            unfold share
            exact ite_eq_left ⟨j, hj, hx.2⟩
          rw [h2, one_mul]
          refine add_le_add_right ?_ _
          exact single_le_sum (f := fun j => S.U (eucl (x - y j)) * ‖φ x‖ ^ 2)
            (fun i hi => hUφ i hi x) hj
    _ = ∫⁻ x in ⋃ j ∈ J, Λ ∩ cell J y j, ENNReal.ofReal
          (share 1 R J y x * gradSq φ x + ∑ j ∈ J, S.U (eucl (x - y j)) * ‖φ x‖ ^ 2) :=
        (lintegral_biUnion_finset hdis (fun j _ => hΛm.inter (measurableSet_cell J y j)) _).symm
    _ ≤ _ := lintegral_mono_set (Set.iUnion₂_subset fun j _ => Set.inter_subset_left)

end Among

/-! ## D. All atoms -/

section Many

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ShortRange}

/-- `|∇ᵢΨ|²` for atoms labelled by any finite set. For `Fin N` it is `ManyAtoms.gradSqAt`. -/
noncomputable def gradAt (i : ι) (Ψ : (ι → Pos 3) → ℂ) (X : ι → Pos 3) : ℝ :=
  gradSq (fun y => Ψ (update X i y)) (X i)

/-- What the energy density of atom `i` is made of: `|∇ᵢΨ|² + ∑_{j≠i} U(xᵢ - xⱼ)|Ψ|²`. -/
noncomputable def atomDensity (S : ShortRange) (Ψ : (ι → Pos 3) → ℂ) (i : ι) (X : ι → Pos 3) : ℝ :=
  gradAt i Ψ X + ∑ j ∈ univ.erase i, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2

/-- The energy density of atom `i`, with a share `d` of its kinetic energy left out where all other atoms
are farther away than `R`. -/
noncomputable def partDensity (S : ShortRange) (d R : ℝ) (Ψ : (ι → Pos 3) → ℂ) (i : ι) (X : ι → Pos 3) : ℝ :=
  share d R (univ.erase i) X (X i) * gradAt i Ψ X +
    ∑ j ∈ univ.erase i, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2

lemma partDensity_zero (R : ℝ) (Ψ : (ι → Pos 3) → ℂ) (i : ι) (X : ι → Pos 3) :
    partDensity S 0 R Ψ i X = atomDensity S Ψ i X := by
  rw [partDensity, atomDensity, share_zero, one_mul]

/-- The kinetic energy density `∑ᵢ |∇ᵢΨ|²` of the atoms that are farther than `R` from all others. -/
noncomputable def farDensity (R : ℝ) (Ψ : (ι → Pos 3) → ℂ) (X : ι → Pos 3) : ℝ :=
  ∑ i, (1 - share 1 R (univ.erase i) X (X i)) * gradAt i Ψ X

lemma sum_atomDensity_eq (d R : ℝ) (Ψ : (ι → Pos 3) → ℂ) (X : ι → Pos 3) :
    ∑ i, atomDensity S Ψ i X = ∑ i, partDensity S d R Ψ i X + d * farDensity R Ψ X := by
  rw [farDensity, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : share d R (univ.erase i) X (X i) + d * (1 - share 1 R (univ.erase i) X (X i)) = 1 := by
    unfold share; split_ifs <;> ring
  rw [atomDensity, partDensity]
  linear_combination -(gradAt i Ψ X) * h

/-- Waves of atoms with the interaction `S`: continuously differentiable, and zero when two atoms are
within the hard core of each other. Nothing is assumed about exchange. -/
structure IsWave (S : ShortRange) (Ψ : (ι → Pos 3) → ℂ) : Prop where
  contDiff : ContDiff ℝ 1 Ψ
  core : ∀ X i j, i ≠ j → eucl (X i - X j) < S.core → Ψ X = 0

/-- The gradient of one atom from the derivative of the whole wave. -/
lemma gradAt_eq {Ψ : (ι → Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (i : ι) (X : ι → Pos 3) :
    gradAt i Ψ X = ∑ a, ‖fderiv ℝ Ψ X (Pi.single i (Pi.single a 1))‖ ^ 2 := by
  rw [gradAt, gradSq]
  refine sum_congr rfl fun a _ => ?_
  have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ X) (update X i (X i)) := by
    rw [update_eq_self]
    exact (hΨ.differentiable one_ne_zero X).hasFDerivAt
  have h2 : ∀ v : Pos 3, (ContinuousLinearMap.pi (Pi.single i (.id ℝ (Pos 3))) :
      Pos 3 →L[ℝ] ι → Pos 3) v = Pi.single i v := fun v => by
    ext j : 1
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  have h3 : HasFDerivAt (fun y => Ψ (update X i y)) _ (X i) :=
    h1.comp (X i) (hasFDerivAt_update X (X i))
  rw [partialD, h3.fderiv, ContinuousLinearMap.comp_apply, h2]

lemma continuous_gradAt {Ψ : (ι → Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (i : ι) :
    Continuous (gradAt i Ψ) := by
  rw [show gradAt i Ψ = _ from funext (gradAt_eq hΨ i)]
  have := hΨ.continuous_fderiv one_ne_zero
  fun_prop

omit [Fintype ι] in
lemma gradAt_nonneg (Ψ : (ι → Pos 3) → ℂ) (i : ι) (X : ι → Pos 3) : 0 ≤ gradAt i Ψ X :=
  ManyAtoms.gradSq_nonneg _ _

omit [DecidableEq ι] in
lemma IsWave.repulsion_nonneg {Ψ : (ι → Pos 3) → ℂ} (h : IsWave S Ψ)
    (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) (X : ι → Pos 3) {i j : ι} (hij : i ≠ j) :
    0 ≤ S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2 := by
  rcases lt_or_ge (eucl (X i - X j)) S.core with h1 | h1
  · simp [h.core X i j hij h1]
  · exact mul_nonneg (hU _ h1) (sq_nonneg _)

lemma measurable_atomDensity {Ψ : (ι → Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (i : ι) :
    Measurable (atomDensity S Ψ i) := by
  refine (continuous_gradAt hΨ i).measurable.add (Finset.measurable_sum _ fun j _ => ?_)
  refine (S.boundedBy.meas.comp (continuous_eucl.comp ?_).measurable).mul
    (hΨ.continuous.norm.pow 2).measurable
  fun_prop

omit [DecidableEq ι] in
lemma measurable_share_at (d R : ℝ) (A : Finset ι) (i : ι) :
    Measurable fun X : ι → Pos 3 => share d R A X (X i) := by
  classical
  unfold share
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {X : ι → Pos 3 | ∃ j ∈ A, eucl (X i - X j) < R} = ⋃ j ∈ A, {X | eucl (X i - X j) < R} := by
    ext X; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun j _ =>
    measurableSet_lt (continuous_eucl.comp (by fun_prop)).measurable measurable_const

lemma measurable_partDensity {Ψ : (ι → Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (d R : ℝ) (i : ι) :
    Measurable (partDensity S d R Ψ i) := by
  refine ((measurable_share_at d R _ i).mul (continuous_gradAt hΨ i).measurable).add
    (Finset.measurable_sum _ fun j _ => ?_)
  refine (S.boundedBy.meas.comp (continuous_eucl.comp ?_).measurable).mul
    (hΨ.continuous.norm.pow 2).measurable
  fun_prop

lemma measurable_farDensity {Ψ : (ι → Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (R : ℝ) :
    Measurable (farDensity R Ψ) :=
  Finset.measurable_sum _ fun i _ =>
    ((measurable_share_at 1 R _ i).const_sub 1).mul (continuous_gradAt hΨ i).measurable

lemma farDensity_nonneg (R : ℝ) (Ψ : (ι → Pos 3) → ℂ) (X : ι → Pos 3) : 0 ≤ farDensity R Ψ X :=
  sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 (share_le zero_le_one _ _ _ _)) (gradAt_nonneg Ψ i X)

/-- The soft potential of atom `i` and its nearest neighbour. -/
noncomputable def softAt (w : ℝ → ℝ) (i : ι) (X : ι → Pos 3) : ℝ :=
  nearest w (univ.erase i) X (X i)

lemma measurable_softAt {w : ℝ → ℝ} (hw : Measurable w) (i : ι) : Measurable (softAt w i) := by
  classical
  unfold softAt nearest
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ ?_ measurable_const
  · have : {X : ι → Pos 3 | X i ∈ cell (univ.erase i) X j} =
        ⋂ k ∈ (univ.erase i).erase j, {X | eucl (X i - X j) < eucl (X i - X k)} := by
      ext x; simp [cell]
    rw [this]
    refine Finset.measurableSet_biInter _ fun k _ => ?_
    exact (isOpen_lt (continuous_eucl.comp (by fun_prop))
      (continuous_eucl.comp (by fun_prop))).measurableSet
  · exact hw.comp (continuous_eucl.comp (by fun_prop)).measurable

/-- **Dyson's lemma for one of many moving atoms**, integrated over all positions in `Λ`. Only the kinetic
energy nearer than `R` to another atom is needed. -/
theorem dyson_atom (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {w : ℝ → ℝ} {b : ℝ} (hw : IsSoft S w b)
    {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ) {Λ : Set (Pos 3)} (hΛ : Convex ℝ Λ)
    (hΛm : MeasurableSet Λ) {R : ℝ} (hR : ∀ r, R ≤ r → w r = 0) (i : ι) :
    ∫⁻ X in Set.univ.pi fun _ : ι => Λ,
        ENNReal.ofReal (S.scatteringLength * (softAt w i X * ‖Ψ X‖ ^ 2)) ≤
      ∫⁻ X in Set.univ.pi fun _ : ι => Λ, ENNReal.ofReal (partDensity S 1 R Ψ i X) := by
  have hP : MeasurableSet (Set.univ.pi fun _ : ι => Λ) := MeasurableSet.univ_pi fun _ => hΛm
  have m1 : Measurable fun X => ENNReal.ofReal (S.scatteringLength * (softAt w i X * ‖Ψ X‖ ^ 2)) :=
    (((measurable_softAt hw.meas i).mul (hΨ.contDiff.continuous.norm.pow 2).measurable).const_mul
      _).ennreal_ofReal
  have m2 : Measurable fun X => ENNReal.ofReal (partDensity S 1 R Ψ i X) :=
    (measurable_partDensity hΨ.contDiff 1 R i).ennreal_ofReal
  rw [← lintegral_indicator hP, ← lintegral_indicator hP, volume_pi]
  refine lintegral_le_of_lmarginal_le {i} (m1.indicator hP) (m2.indicator hP) fun X => ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  by_cases hX : ∀ j ∈ univ.erase i, X j ∈ Λ
  · have hmem : ∀ x, update X i x ∈ (Set.univ.pi fun _ : ι => Λ) ↔ x ∈ Λ := fun x => by
      constructor
      · intro h; simpa using h i (Set.mem_univ i)
      · intro h j _
        rcases eq_or_ne j i with rfl | hj
        · simpa using h
        · simpa [hj] using hX j (mem_erase.2 ⟨hj, mem_univ j⟩)
    have hind : ∀ F : (ι → Pos 3) → ℝ≥0∞, ∀ x, (Set.univ.pi fun _ : ι => Λ).indicator F (update X i x) =
        Λ.indicator (fun x => F (update X i x)) x := fun F x => by
      by_cases h : x ∈ Λ
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem x).2 h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h2 => h ((hmem x).1 h2)]
    simp only [hind]
    rw [lintegral_indicator hΛm, lintegral_indicator hΛm]
    have h1 := dyson_among (J := univ.erase i) (y := X) hU hw
      (φ := fun x => Ψ (update X i x)) (hΨ.contDiff.comp (contDiff_update 1 X i))
      (fun j hj x hx => hΨ.core _ i j (ne_of_mem_erase hj).symm (by
        simpa [ne_of_mem_erase hj] using hx)) hΛ hΛm hX hR
    convert h1 using 1
    · refine lintegral_congr fun x => ?_
      have h2 : softAt w i (update X i x) = nearest w (univ.erase i) X x := by
        classical
        unfold softAt nearest
        refine sum_congr rfl fun j hj => ?_
        have h3 : (update X i x) i ∈ cell (univ.erase i) (update X i x) j ↔
            x ∈ cell (univ.erase i) X j := by
          simp only [cell, Set.mem_ofPred_eq, update_self, update_of_ne (ne_of_mem_erase hj)]
          refine forall₂_congr fun k hk => ?_
          rw [update_of_ne (ne_of_mem_erase (mem_of_mem_erase hk))]
        simp only [h3]
        simp only [update_self, update_of_ne (ne_of_mem_erase hj)]
      rw [h2]
    · refine lintegral_congr fun x => ?_
      have h2 : partDensity S 1 R Ψ i (update X i x) = share 1 R (univ.erase i) X x *
          gradSq (fun x => Ψ (update X i x)) x +
          ∑ j ∈ univ.erase i, S.U (eucl (x - X j)) * ‖Ψ (update X i x)‖ ^ 2 := by
        unfold partDensity gradAt
        have h3 : share 1 R (univ.erase i) (update X i x) (update X i x i) =
            share 1 R (univ.erase i) X x := by
          classical
          unfold share
          refine ite_congr (propext (exists_congr fun j => and_congr_right fun hj => ?_)) (fun _ => rfl)
            fun _ => rfl
          rw [update_self, update_of_ne (ne_of_mem_erase hj)]
        rw [h3]
        simp only [update_idem, update_self]
        congr 1
        exact sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
      rw [h2]
  · push Not at hX
    obtain ⟨j, hj, hjX⟩ := hX
    refine lintegral_mono fun x => ?_
    rw [Set.indicator_of_notMem]
    · exact zero_le
    · intro h
      have := h j (Set.mem_univ j)
      rw [update_of_ne (ne_of_mem_erase hj)] at this
      exact hjX this

end Many

end PhyslibColdAtoms.DiluteGas
