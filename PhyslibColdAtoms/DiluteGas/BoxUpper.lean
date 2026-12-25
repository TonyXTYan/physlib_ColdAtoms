/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Sym
import PhyslibColdAtoms.DiluteGas.PairTrial

/-!
# `N` atoms in a box: a wave that reaches the coupling `4πħ²a/m`

## Overview

The bound of `BoxEnergy` cannot be improved in a large box: the product of the wave of `PairTrial` over
all pairs of atoms (a Jastrow wave)

  `Φ(x₁, …, x_N) = ∏_{pairs} f(|xᵢ - xⱼ|)`

is unchanged when atoms are exchanged, and has the energy `(g/2) N(N-1)/ℓ³` up to a factor near one and to
terms of order `1/ℓ⁶` from three atoms close together.

## Key results

* `jastrow` : the wave; `jastrow_symm`, `isWave_jastrow`.
* `mean_jastrow_energy_le`, `mean_jastrow_norm_ge` : its energy and its norm.

## References

* R. Jastrow, Phys. Rev. 98, 1479 (1955), for the product over pairs.
* F. J. Dyson, Phys. Rev. 106, 20 (1957), for a bound from above on the energy of a gas of hard spheres.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function
open ManyAtoms (Pos partialD gradSq)
open Scattering (ShortRange Space3)
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## A. The wave -/

/-- The pairs of different atoms. -/
def pairs (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (Sym2 ι) := univ.filter fun e => ¬ e.IsDiag

/-- The wave of one pair in a configuration of all atoms. -/
noncomputable def pairFactor (S : ShortRange) (η : ℝ) (X : ι → Pos 3) : Sym2 ι → ℝ :=
  Sym2.lift ⟨fun i j => pairTrial S η (eucl (X i - X j)), fun i j => by
    simp only [eucl_sub_comm (X i) (X j)]⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma pairFactor_mk (S : ShortRange) (η : ℝ) (X : ι → Pos 3) (i j : ι) :
    pairFactor S η X s(i, j) = pairTrial S η (eucl (X i - X j)) := rfl

/-- **The product over all pairs.** -/
noncomputable def jastrow (S : ShortRange) (η : ℝ) (X : ι → Pos 3) : ℝ :=
  ∏ e ∈ pairs ι, pairFactor S η X e

/-- Exchanging atoms changes nothing. -/
theorem jastrow_symm (S : ShortRange) (η : ℝ) (σ : Equiv.Perm ι) (X : ι → Pos 3) :
    jastrow S η (X ∘ σ) = jastrow S η X := by
  refine prod_bij (fun e _ => Sym2.map σ e) (fun e he => ?_) (fun e _ e' _ h => ?_) (fun e he => ?_)
    fun e _ => ?_
  · simp only [pairs, mem_filter, mem_univ, true_and] at he ⊢
    induction e with | _ i j
    simpa using he
  · exact Sym2.map.injective σ.injective h
  · refine ⟨Sym2.map σ.symm e, ?_, ?_⟩
    · simp only [pairs, mem_filter, mem_univ, true_and] at he ⊢
      induction e with | _ i j
      simpa using he
    · induction e with | _ i j
      simp
  · induction e with | _ i j
    simp

/-- The factors with atom `i`, and all the others. -/
lemma jastrow_split (S : ShortRange) (η : ℝ) (i : ι) (X : ι → Pos 3) :
    jastrow S η X = (∏ j ∈ univ.erase i, pairTrial S η (eucl (X i - X j))) *
      ∏ e ∈ (pairs ι).filter fun e => i ∉ e, pairFactor S η X e := by
  rw [jastrow, ← prod_filter_mul_prod_filter_not (pairs ι) fun e => i ∈ e]
  congr 1
  symm
  refine prod_bij (fun j _ => s(i, j)) (fun j hj => ?_) (fun j _ k _ h => ?_) (fun e he => ?_)
    fun j _ => rfl
  · simp [pairs, (ne_of_mem_erase hj).symm]
  · exact Sym2.congr_right.1 h
  · simp only [pairs, mem_filter, mem_univ, true_and] at he
    obtain ⟨j, rfl⟩ := he.2
    refine ⟨j, mem_erase.2 ⟨fun h => he.1 ?_, mem_univ j⟩, rfl⟩
    simp [h]

section Wave

variable (S : ShortRange) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1)
include hη hη4

omit [Fintype ι] [DecidableEq ι] in
lemma pairFactor_mem (X : ι → Pos 3) (e : Sym2 ι) :
    0 ≤ pairFactor S η X e ∧ pairFactor S η X e ≤ 1 := by
  induction e with | _ i j
  exact ⟨pairTrial_nonneg S hη hη4 _, pairTrial_le_one S hη hη4 _⟩

lemma jastrow_nonneg (X : ι → Pos 3) : 0 ≤ jastrow S η X :=
  prod_nonneg fun e _ => (pairFactor_mem S hη hη4 X e).1

/-- The wave is at most each of its factors. -/
lemma jastrow_le (X : ι → Pos 3) {i j : ι} (hij : i ≠ j) :
    jastrow S η X ≤ pairTrial S η (eucl (X i - X j)) := by
  have hmem : s(i, j) ∈ pairs ι := by simp [pairs, hij]
  rw [jastrow, ← mul_prod_erase _ _ hmem, pairFactor_mk]
  exact mul_le_of_le_one_right (pairTrial_nonneg S hη hη4 _)
    (prod_le_one₀ (fun e _ => (pairFactor_mem S hη hη4 X e).1) fun e _ => (pairFactor_mem S hη hη4 X e).2)

include hU

lemma contDiff_jastrow : ContDiff ℝ 1 (jastrow (ι := ι) S η) := by
  refine contDiff_prod fun e _ => ?_
  induction e with | _ i j
  have h1 : ContDiff ℝ 1 fun X : ι → Pos 3 => X i - X j :=
    (contDiff_apply ℝ (fun _ : ι => Pos 3) i).sub (contDiff_apply ℝ (fun _ : ι => Pos 3) j)
  exact (contDiff_pairTrial S hU hη hη4).comp h1

/-- The product wave is an admissible wave of `N` atoms. -/
theorem isWave_jastrow : IsWave S fun X : ι → Pos 3 => (jastrow S η X : ℂ) where
  contDiff := Complex.ofRealCLM.contDiff.comp (contDiff_jastrow S hU hη hη4)
  core X i j hij h := by
    have h1 := jastrow_le S hη hη4 X hij
    rw [pairTrial_eq_zero S (eucl_nonneg _) h] at h1
    rw [le_antisymm h1 (jastrow_nonneg S hη hη4 X), Complex.ofReal_zero]

omit [Fintype ι] in
/-- A product of functions of one atom, each between zero and one: its gradient is at most the sum of the
gradients of the factors. -/
lemma gradSq_prod_le (J : Finset ι) (y : ι → Pos 3) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : Pos 3) :
    gradSq (fun x => ((c * ∏ j ∈ J, pairTrial S η (eucl (x - y j)) : ℝ) : ℂ)) x ≤
      (∑ j ∈ J, |pairTrialSlope S η (eucl (x - y j))|) ^ 2 := by
  set F : ι → Pos 3 → ℝ := fun j x => pairTrial S η (eucl (x - y j)) with hF
  set D : ι → Pos 3 →L[ℝ] ℝ := fun j =>
    (pairTrialSlope S η (eucl (x - y j)) / eucl (x - y j)) • dotL (x - y j) with hD
  have hd : ∀ j ∈ J, HasFDerivAt (F j) (D j) x := fun j _ => by
    have h1 := (hasFDerivAt_pairTrial S hU hη hη4).2 (x - y j)
    exact h1.comp x ((hasFDerivAt_id x).sub_const (y j))
  have h2 : HasFDerivAt (fun x => c * ∏ j ∈ J, F j x)
      (c • ∑ j ∈ J, (∏ k ∈ J.erase j, F k x) • D j) x :=
    (HasFDerivAt.finsetProd hd).const_mul c
  have h3 : HasFDerivAt (fun x => ((c * ∏ j ∈ J, F j x : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (c • ∑ j ∈ J, (∏ k ∈ J.erase j, F k x) • D j)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h2
  have hF01 : ∀ j x, 0 ≤ F j x ∧ F j x ≤ 1 := fun j x =>
    ⟨pairTrial_nonneg S hη hη4 _, pairTrial_le_one S hη hη4 _⟩
  -- one component
  have h4 : ∀ a, ‖partialD a (fun x => ((c * ∏ j ∈ J, F j x : ℝ) : ℂ)) x‖ ≤
      ∑ j ∈ J, |D j (Pi.single a 1)| := fun a => by
    rw [partialD, h3.fderiv]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
      _root_.smul_apply, _root_.sum_apply, smul_eq_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
    calc c * |∑ j ∈ J, (∏ k ∈ J.erase j, F k x) * D j (Pi.single a 1)|
        ≤ 1 * ∑ j ∈ J, |D j (Pi.single a 1)| := by
          refine mul_le_mul hc1 ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
            (abs_nonneg _) zero_le_one
          rw [abs_mul, abs_of_nonneg (prod_nonneg fun k _ => (hF01 k x).1)]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (prod_le_one₀ (fun k _ => (hF01 k x).1) fun k _ => (hF01 k x).2)
      _ = _ := one_mul _
  have h5 : ∀ j, ∑ a, |D j (Pi.single a 1)| ^ 2 ≤ |pairTrialSlope S η (eucl (x - y j))| ^ 2 := fun j => by
    simp only [sq_abs]
    exact sum_sq_radial _ _
  calc gradSq (fun x => ((c * ∏ j ∈ J, F j x : ℝ) : ℂ)) x
      ≤ ∑ a, (∑ j ∈ J, |D j (Pi.single a 1)|) ^ 2 := sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h4 a) 2
    _ = ∑ j ∈ J, ∑ k ∈ J, ∑ a, |D j (Pi.single a 1)| * |D k (Pi.single a 1)| := by
        simp only [sq, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_comm
    _ ≤ ∑ j ∈ J, ∑ k ∈ J, |pairTrialSlope S η (eucl (x - y j))| *
          |pairTrialSlope S η (eucl (x - y k))| := by
        refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
        rw [mul_pow]
        exact mul_le_mul (h5 j) (h5 k) (sum_nonneg fun a _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := by rw [sq, sum_mul_sum]

/-- **The energy density of the product wave**: a sum over pairs, and terms with three atoms close
together. -/
lemma atomDensity_jastrow_le (i : ι) (X : ι → Pos 3) :
    atomDensity S (fun X : ι → Pos 3 => (jastrow S η X : ℂ)) i X ≤
      ∑ j ∈ univ.erase i, (pairTrialSlope S η (eucl (X i - X j)) ^ 2 +
        S.U (eucl (X i - X j)) * pairTrial S η (eucl (X i - X j)) ^ 2) +
      ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
        |pairTrialSlope S η (eucl (X i - X j))| * |pairTrialSlope S η (eucl (X i - X k))| := by
  set s : ι → ℝ := fun j => |pairTrialSlope S η (eucl (X i - X j))| with hs
  -- kinetic part
  have h1 : gradAt i (fun X : ι → Pos 3 => (jastrow S η X : ℂ)) X ≤ (∑ j ∈ univ.erase i, s j) ^ 2 := by
    set c := ∏ e ∈ (pairs ι).filter fun e => i ∉ e, pairFactor S η X e with hc
    have hc0 : 0 ≤ c := prod_nonneg fun e _ => (pairFactor_mem S hη hη4 X e).1
    have hc1 : c ≤ 1 := prod_le_one₀ (fun e _ => (pairFactor_mem S hη hη4 X e).1)
      fun e _ => (pairFactor_mem S hη hη4 X e).2
    have e1 : (fun y => ((jastrow S η (update X i y) : ℝ) : ℂ)) =
        fun x => ((c * ∏ j ∈ univ.erase i, pairTrial S η (eucl (x - X j)) : ℝ) : ℂ) := by
      ext y
      rw [jastrow_split S η i, mul_comm]
      congr 2
      · refine prod_congr rfl fun e he => ?_
        have hie := (mem_filter.1 he).2
        induction e with | _ j k
        simp only [Sym2.mem_iff, not_or] at hie
        rw [pairFactor_mk, pairFactor_mk, update_of_ne (Ne.symm hie.1), update_of_ne (Ne.symm hie.2)]
      · refine prod_congr rfl fun j hj => ?_
        rw [update_self, update_of_ne (ne_of_mem_erase hj)]
    rw [gradAt, e1]
    exact gradSq_prod_le S hU hη hη4 _ X hc0 hc1 (X i)
  have h2 : (∑ j ∈ univ.erase i, s j) ^ 2 = ∑ j ∈ univ.erase i, s j ^ 2 +
      ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, s j * s k := by
    rw [sq, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← add_sum_erase _ _ hj, sq]
  -- potential part
  have h3 : ∀ j ∈ univ.erase i, S.U (eucl (X i - X j)) * ‖((jastrow S η X : ℝ) : ℂ)‖ ^ 2 ≤
      S.U (eucl (X i - X j)) * pairTrial S η (eucl (X i - X j)) ^ 2 := fun j hj => by
    have hij := (ne_of_mem_erase hj).symm
    have h4 := jastrow_le S hη hη4 X hij
    have h5 := jastrow_nonneg S hη hη4 X
    rw [Complex.norm_real, Real.norm_of_nonneg h5]
    rcases lt_or_ge (eucl (X i - X j)) S.core with h | h
    · rw [pairTrial_eq_zero S (eucl_nonneg _) h] at h4 ⊢
      rw [le_antisymm h4 h5]
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 h4 2) (hU _ h)
  have h6 := sum_le_sum h3
  have h7 : ∀ j, s j ^ 2 = pairTrialSlope S η (eucl (X i - X j)) ^ 2 := fun j => sq_abs _
  rw [atomDensity, sum_add_distrib]
  simp only [h7] at h2
  rw [h2] at h1
  linarith

end Wave

/-! ## B. Averages over the cube -/

section Averages

variable {ℓ : ℝ}

/-- The average of a function of the distance between two atoms. -/
lemma lintegral_pair_le (hℓ : 0 < ℓ) {h : ℝ → ℝ} (hh : Measurable h) {K : ℝ}
    (hhK : ∫⁻ x : Pos 3, ENNReal.ofReal (h (eucl x)) ≤ ENNReal.ofReal K) {i j : ι} (hij : i ≠ j) :
    ∫⁻ X : ι → Pos 3, ENNReal.ofReal (h (eucl (X i - X j))) ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤
      ENNReal.ofReal (K / ℓ ^ 3) := by
  have := cubeUnif_isProbability hℓ
  have hm : Measurable fun X : ι → Pos 3 => ENNReal.ofReal (h (eucl (X i - X j))) :=
    (hh.comp (continuous_eucl.comp (by fun_prop)).measurable).ennreal_ofReal
  have h1 : ∫⁻ X : ι → Pos 3, ENNReal.ofReal (h (eucl (X i - X j)))
      ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤
      ∫⁻ _ : ι → Pos 3, ENNReal.ofReal (K / ℓ ^ 3) ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := by
    refine lintegral_le_of_lmarginal_le {j} hm measurable_const fun X => ?_
    rw [lmarginal_singleton, lmarginal_singleton]
    simp only [update_of_ne hij, update_self]
    rw [lintegral_const, measure_univ, mul_one]
    refine (cubeUnif_le hℓ _).trans ?_
    rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (h (eucl y))) (X i), div_eq_inv_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    gcongr
  rwa [lintegral_const, measure_univ, mul_one] at h1

/-- Two distances from one atom are independent up to the walls. -/
lemma lintegral_two_pairs_le (hℓ : 0 < ℓ) {h : ℝ → ℝ} (hh : Measurable h) {K : ℝ} (hK : 0 ≤ K)
    (hhK : ∫⁻ x : Pos 3, ENNReal.ofReal (h (eucl x)) ≤ ENNReal.ofReal K) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    ∫⁻ X : ι → Pos 3, ENNReal.ofReal (h (eucl (X i - X j))) * ENNReal.ofReal (h (eucl (X i - X k)))
        ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤ ENNReal.ofReal ((K / ℓ ^ 3) ^ 2) := by
  have := cubeUnif_isProbability hℓ
  have hm : ∀ j, Measurable fun X : ι → Pos 3 => ENNReal.ofReal (h (eucl (X i - X j))) := fun j =>
    (hh.comp (continuous_eucl.comp (by fun_prop)).measurable).ennreal_ofReal
  have h1 : ∫⁻ X : ι → Pos 3, ENNReal.ofReal (h (eucl (X i - X j))) *
        ENNReal.ofReal (h (eucl (X i - X k))) ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤
      ∫⁻ X : ι → Pos 3, ENNReal.ofReal (h (eucl (X i - X j))) * ENNReal.ofReal (K / ℓ ^ 3)
        ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := by
    refine lintegral_le_of_lmarginal_le {k} ((hm j).mul (hm k)) ((hm j).mul_const _) fun X => ?_
    rw [lmarginal_singleton, lmarginal_singleton]
    simp only [update_of_ne hik, update_of_ne hjk, update_self]
    have m1 : Measurable fun y : Pos 3 => ENNReal.ofReal (h (eucl (X i - y))) :=
      (hh.comp (continuous_eucl.comp (continuous_const.sub continuous_id)).measurable).ennreal_ofReal
    rw [lintegral_const, measure_univ, mul_one, lintegral_const_mul _ m1]
    gcongr
    refine (cubeUnif_le hℓ _).trans ?_
    rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (h (eucl y))) (X i), div_eq_inv_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    gcongr
  refine h1.trans ?_
  rw [lintegral_mul_const _ (hm j), sq, ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact lintegral_pair_le hℓ hh hhK hij

omit [DecidableEq ι] in
lemma integrable_mean (hℓ : 0 < ℓ) {g : (ι → Pos 3) → ℝ} (hg : IntegrableOn g (boxes ι ℓ)) :
    Integrable g (Measure.pi fun _ : ι => cubeUnif ℓ) := by
  rw [pi_cubeUnif_eq hℓ]
  refine Integrable.smul_measure hg ?_
  simp [hℓ]

/-- `∏(1 - tₑ) ≥ 1 - ∑ tₑ` for numbers between zero and one. -/
lemma one_sub_sum_le_prod {α : Type*} (s : Finset α) {t : α → ℝ} (h0 : ∀ e ∈ s, 0 ≤ t e)
    (h1 : ∀ e ∈ s, t e ≤ 1) : 1 - ∑ e ∈ s, (1 - t e) ≤ ∏ e ∈ s, t e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h2 := ih (fun e he => h0 e (mem_insert_of_mem he)) fun e he => h1 e (mem_insert_of_mem he)
    have h3 := h0 a (mem_insert_self a s)
    have h4 := h1 a (mem_insert_self a s)
    have h5 : ∏ e ∈ s, t e ≤ 1 := prod_le_one₀ (fun e he => h0 e (mem_insert_of_mem he))
      fun e he => h1 e (mem_insert_of_mem he)
    nlinarith

variable (S : ShortRange) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1)

/-- The bound on `∫ |∇f|` of `lintegral_slope_le`. -/
noncomputable def slopeMass (S : ShortRange) (η : ℝ) : ℝ :=
  4 / 3 * Real.pi * (trialRange S η + 1) ^ 3 + 4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength)

lemma trialRange_nonneg : 0 ≤ trialRange S η :=
  (S.core_nonneg.trans S.core_le).trans (le_max_left _ _)

lemma measurable_pairTrial' : Measurable (pairTrial S η) := by
  have hq : Measurable S.pairWave := (S.isRadialWave 0).continuous.measurable.div
    (measurable_const.mul measurable_id)
  have hf : Continuous (flatten η) := continuous_iff_continuousAt.2 fun s =>
    (hasDerivAt_flatten η s).continuousAt
  unfold pairTrial
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite measurableSet_Iic measurable_const (hf.measurable.comp hq))

include hU hη hη4

omit hη in
lemma slopeMass_nonneg : 0 ≤ slopeMass S η := by
  have h1 := trialRange_nonneg S (η := η)
  have h2 := scatteringLength_nonneg S hU
  unfold slopeMass
  positivity

/-- **The energy of the product wave**: `(g/2)N(N-1)/ℓ³` in units of `ħ²/2m`, up to the factor
`1/(1-4η)²` and a term of order `1/ℓ⁶`. -/
theorem mean_jastrow_energy_le (hℓ : 0 < ℓ) :
    ∫ X, ∑ i, atomDensity S (fun X : ι → Pos 3 => (jastrow S η X : ℂ)) i X
        ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤
      Fintype.card ι * (Fintype.card ι - 1) *
          (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / ℓ ^ 3) +
        (Fintype.card ι : ℝ) ^ 3 * (slopeMass S η / ℓ ^ 3) ^ 2 := by
  have := cubeUnif_isProbability hℓ
  have hw := isWave_jastrow (ι := ι) S hU hη hη4
  have ha := scatteringLength_nonneg S hU
  have hK := slopeMass_nonneg S hU hη4
  set e₂ : ℝ → ℝ := fun r => pairTrialSlope S η r ^ 2 + S.U r * pairTrial S η r ^ 2 with he2
  set P : ℝ := 4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) with hP
  have hP0 : 0 ≤ P := by positivity
  have hm2 : Measurable e₂ := ((measurable_pairTrialSlope S).pow_const 2).add
    (S.boundedBy.meas.mul ((measurable_pairTrial' S).pow_const 2))
  have hms : Measurable fun r => |pairTrialSlope S η r| := (measurable_pairTrialSlope S).norm
  have he0 : ∀ x : Pos 3, 0 ≤ e₂ (eucl x) := fun x => pairDensity_nonneg S hU (η := η) (eucl_nonneg x)
  have hint : ∀ i, Integrable (atomDensity S (fun X : ι → Pos 3 => (jastrow S η X : ℂ)) i)
      (Measure.pi fun _ : ι => cubeUnif ℓ) := fun i => integrable_mean hℓ (integrableOn_atomDensity hw i)
  -- one atom
  have h1 : ∀ i : ι, ∫ X, atomDensity S (fun X : ι → Pos 3 => (jastrow S η X : ℂ)) i X
      ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤
      (Fintype.card ι - 1) * (P / ℓ ^ 3) + (Fintype.card ι : ℝ) ^ 2 * (slopeMass S η / ℓ ^ 3) ^ 2 := by
    intro i
    have hN : (1 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    have hrhs : 0 ≤ (Fintype.card ι - 1) * (P / ℓ ^ 3) +
        (Fintype.card ι : ℝ) ^ 2 * (slopeMass S η / ℓ ^ 3) ^ 2 := by
      have : (0 : ℝ) ≤ Fintype.card ι - 1 := sub_nonneg.2 hN
      positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hrhs, ofReal_integral_eq_lintegral_ofReal (hint i)
      (ae_of_all _ fun X => (gradAt_nonneg _ i X).trans (atomDensity_ge hU hw i X))]
    calc ∫⁻ X, ENNReal.ofReal (atomDensity S (fun X : ι → Pos 3 => (jastrow S η X : ℂ)) i X)
          ∂(Measure.pi fun _ : ι => cubeUnif ℓ)
        ≤ ∫⁻ X : ι → Pos 3, (∑ j ∈ univ.erase i, ENNReal.ofReal (e₂ (eucl (X i - X j))) +
            ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
              ENNReal.ofReal |pairTrialSlope S η (eucl (X i - X j))| *
                ENNReal.ofReal |pairTrialSlope S η (eucl (X i - X k))|)
              ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := by
          refine lintegral_mono fun X => ?_
          refine (ENNReal.ofReal_le_ofReal (atomDensity_jastrow_le S hU hη hη4 i X)).trans ?_
          rw [ENNReal.ofReal_add (sum_nonneg fun j _ => he0 _) (sum_nonneg fun j _ =>
            sum_nonneg fun k _ => by positivity), ENNReal.ofReal_sum_of_nonneg fun j _ => he0 _,
            ENNReal.ofReal_sum_of_nonneg fun j _ => sum_nonneg fun k _ => by positivity]
          refine add_le_add_right (sum_le_sum fun j _ => ?_) _
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
          exact (sum_congr rfl fun k _ => ENNReal.ofReal_mul (abs_nonneg _)).le
      _ = ∑ j ∈ univ.erase i, ∫⁻ X : ι → Pos 3, ENNReal.ofReal (e₂ (eucl (X i - X j)))
            ∂(Measure.pi fun _ : ι => cubeUnif ℓ) +
          ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, ∫⁻ X : ι → Pos 3,
              ENNReal.ofReal |pairTrialSlope S η (eucl (X i - X j))| *
                ENNReal.ofReal |pairTrialSlope S η (eucl (X i - X k))|
              ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := by
          have m1 : ∀ j, Measurable fun X : ι → Pos 3 => ENNReal.ofReal (e₂ (eucl (X i - X j))) :=
            fun j => (hm2.comp (continuous_eucl.comp (by fun_prop)).measurable).ennreal_ofReal
          have m2 : ∀ j, Measurable fun X : ι → Pos 3 =>
              ENNReal.ofReal |pairTrialSlope S η (eucl (X i - X j))| := fun j =>
            (hms.comp (continuous_eucl.comp (by fun_prop)).measurable).ennreal_ofReal
          have m3 : ∀ j k, Measurable fun X : ι → Pos 3 =>
              ENNReal.ofReal |pairTrialSlope S η (eucl (X i - X j))| *
                ENNReal.ofReal |pairTrialSlope S η (eucl (X i - X k))| := fun j k => (m2 j).mul (m2 k)
          rw [lintegral_add_left (Finset.measurable_sum _ fun j _ => m1 j),
            lintegral_finsetSum _ fun j _ => m1 j]
          congr 1
          rw [lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun k _ => m3 j k]
          exact sum_congr rfl fun j _ => lintegral_finsetSum _ fun k _ => m3 j k
      _ ≤ ∑ _j ∈ univ.erase i, ENNReal.ofReal (P / ℓ ^ 3) +
          ∑ _j ∈ univ.erase i, ∑ _k ∈ univ, ENNReal.ofReal ((slopeMass S η / ℓ ^ 3) ^ 2) := by
          refine add_le_add (sum_le_sum fun j hj => ?_) (sum_le_sum fun j hj => ?_)
          · exact lintegral_pair_le hℓ hm2 (lintegral_pairTrial_le S hU hη hη4)
              (ne_of_mem_erase hj).symm
          · refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset (subset_univ _))
            exact lintegral_two_pairs_le hℓ hms hK (lintegral_slope_le S hU hη hη4)
              (ne_of_mem_erase hj).symm (ne_of_mem_erase (mem_of_mem_erase hk)).symm
              (ne_of_mem_erase hk).symm
      _ ≤ _ := by
          have hq : 0 ≤ P / ℓ ^ 3 := by positivity
          have hq2 : 0 ≤ (slopeMass S η / ℓ ^ 3) ^ 2 := sq_nonneg _
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => hq]
          simp only [← ENNReal.ofReal_sum_of_nonneg fun _ _ => hq2]
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => hq2,
            ← ENNReal.ofReal_add (sum_nonneg fun _ _ => hq) (sum_nonneg fun _ _ =>
              sum_nonneg fun _ _ => hq2)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul]
          rw [Nat.cast_sub (by exact_mod_cast hN)]
          push_cast
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Fintype.card ι) hq2]
  rw [integral_finsetSum _ fun i _ => hint i]
  refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **The norm of the product wave** is close to one in a large cube. -/
theorem mean_jastrow_norm_ge (hℓ : 0 < ℓ) :
    1 - (Fintype.card ι : ℝ) ^ 2 * (4 / 3 * Real.pi * (trialRange S η + 1) ^ 3 / ℓ ^ 3) ≤
      ∫ X, ‖(jastrow S η X : ℂ)‖ ^ 2 ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := by
  have := cubeUnif_isProbability hℓ
  have hR := trialRange_nonneg S (η := η)
  have hcont : Continuous fun X : ι → Pos 3 => ‖(jastrow S η X : ℂ)‖ ^ 2 :=
    (isWave_jastrow S hU hη hη4).contDiff.continuous.norm.pow 2
  set I : ℝ → ℝ := (Set.Iio (trialRange S η + 1)).indicator 1 with hI
  have hIm : Measurable I := measurable_one.indicator measurableSet_Iio
  have hI0 : ∀ r, 0 ≤ I r := fun r => Set.indicator_nonneg (fun _ _ => zero_le_one) r
  have hI1 : ∀ r, I r ≤ 1 := fun r => Set.indicator_le_self' (fun _ _ => zero_le_one) r
  set K := 4 / 3 * Real.pi * (trialRange S η + 1) ^ 3 with hK
  have hK0 : 0 ≤ K := by positivity
  have hIK : ∫⁻ x : Pos 3, ENNReal.ofReal (I (eucl x)) ≤ ENNReal.ofReal K := by
    have h1 : (fun x : Pos 3 => ENNReal.ofReal (I (eucl x))) =
        {x : Pos 3 | eucl (0 - x) < trialRange S η + 1}.indicator 1 := by
      ext x
      by_cases h : eucl x < trialRange S η + 1 <;> simp [hI, Set.indicator, eucl_neg, h]
    have hBm : MeasurableSet {x : Pos 3 | eucl (0 - x) < trialRange S η + 1} :=
      (isOpen_lt (continuous_eucl.comp (continuous_const.sub continuous_id)) continuous_const).measurableSet
    rw [h1, lintegral_indicator_one hBm, volume_eucl_lt (by positivity)]
  have hi : ∀ i j : ι, Integrable (fun X : ι → Pos 3 => I (eucl (X i - X j)))
      (Measure.pi fun _ : ι => cubeUnif ℓ) := fun i j =>
    integrable_of_bdd (hIm.comp (continuous_eucl.comp (by fun_prop)).measurable).aestronglyMeasurable
      (C := 1) fun X => by rw [Real.norm_of_nonneg (hI0 _)]; exact hI1 _
  have hpair : ∀ i j : ι, i ≠ j → ∫ X : ι → Pos 3, I (eucl (X i - X j))
      ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤ K / ℓ ^ 3 := fun i j hij => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal (hi i j)
      (ae_of_all _ fun X => hI0 _)]
    exact lintegral_pair_le hℓ hIm hIK hij
  -- point by point
  have hpt : ∀ X : ι → Pos 3, 1 - ∑ i, ∑ j ∈ univ.erase i, I (eucl (X i - X j)) ≤
      ‖(jastrow S η X : ℂ)‖ ^ 2 := fun X => by
    rw [Complex.norm_real, Real.norm_of_nonneg (jastrow_nonneg S hη hη4 X), jastrow, ← prod_pow]
    refine le_trans ?_ (one_sub_sum_le_prod (pairs ι) (t := fun e => pairFactor S η X e ^ 2)
      (fun e _ => sq_nonneg _) fun e _ => pow_le_one₀ (pairFactor_mem S hη hη4 X e).1
        (pairFactor_mem S hη hη4 X e).2)
    refine sub_le_sub_left ?_ 1
    -- each pair once, and it is counted twice on the right
    have h1 : ∑ e ∈ pairs ι, (1 - pairFactor S η X e ^ 2) ≤
        ∑ p ∈ (univ : Finset (ι × ι)).filter (fun p => p.2 ∈ univ.erase p.1), I (eucl (X p.1 - X p.2)) := by
      set p : Sym2 ι → ι × ι := fun e => Quot.out e with hpdef
      have hpe : ∀ e, s((p e).1, (p e).2) = e := fun e => Quot.out_eq e
      have hp : ∀ e ∈ pairs ι, p e ∈ (univ : Finset (ι × ι)).filter (fun p => p.2 ∈ univ.erase p.1) :=
        fun e he => by
          rw [← hpe e] at he
          simp only [pairs, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff] at he
          simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
          exact Ne.symm he
      calc ∑ e ∈ pairs ι, (1 - pairFactor S η X e ^ 2) ≤
            ∑ e ∈ pairs ι, I (eucl (X (p e).1 - X (p e).2)) := by
            refine sum_le_sum fun e he => ?_
            conv_lhs => rw [← hpe e, pairFactor_mk]
            by_cases h : eucl (X (p e).1 - X (p e).2) < trialRange S η + 1
            · rw [hI, Set.indicator_of_mem (by exact h)]
              simp only [Pi.one_apply]
              linarith [sq_nonneg (pairTrial S η (eucl (X (p e).1 - X (p e).2)))]
            · rw [pairTrial_eq_one S hU hη hη4 (by linarith)]
              simpa using hI0 _
        _ = ∑ q ∈ (pairs ι).image p, I (eucl (X q.1 - X q.2)) := by
            rw [sum_image]
            intro e he e' he' h
            rw [← hpe e, ← hpe e', h]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun q hq => by
            obtain ⟨e, he, rfl⟩ := mem_image.1 hq
            exact hp e he) fun q _ _ => hI0 _
    refine h1.trans_eq ?_
    rw [sum_filter, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp
  have h3 := integral_mono (μ := Measure.pi fun _ : ι => cubeUnif ℓ)
    ((integrable_const (1 : ℝ)).sub (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hi i j))
    (integrable_of_continuous_pi isCompact_cube ae_cubeUnif hcont) hpt
  refine le_trans ?_ h3
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hi i j),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  refine sub_le_sub_left ?_ 1
  calc ∑ i : ι, ∫ X : ι → Pos 3, ∑ j ∈ univ.erase i, I (eucl (X i - X j))
        ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤ ∑ _i : ι, ∑ _j : ι, K / ℓ ^ 3 := by
        refine sum_le_sum fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hi i j]
        refine (sum_le_sum fun j hj => hpair i j (ne_of_mem_erase hj).symm).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end Averages

end PhyslibColdAtoms.DiluteGas
