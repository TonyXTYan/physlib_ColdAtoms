/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderBeam
import PhyslibColdAtoms.Scattering.PulseSlope

/-!
# An atom at a known place has a solution in any lasers

## Overview

For an atom at a known place the equation of motion is a differential equation for a matrix, one for each momentum. Its solution is a series: no step, one step, two steps between the states and so on. The term
with `n` steps is at most `(Ms)ⁿ/n!`, so the series converges, and its sum depends measurably on the momentum.

## Key results

* `Lasers.exists_turns` : **every set of regular lasers has its matrices**, for any number of states.
* `Lasers.Turns.norm_amplitudes_le` : **the lasers don't add atoms**: each column has at most the size one.

## Hypotheses

Those of `Lasers.Regular`, and strengths that are measurable and continuous from the right in time.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bragg
open scoped Topology ComplexConjugate Nat InnerProductSpace

variable {S : Type*} [NormedAddCommGroup S] [MeasurableSpace S] [BorelSpace S] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Lasers

/-! ## A. The terms of the series -/

/-- The rates between the states for an atom at the place `u κ`. -/
noncomputable def rate (L : Lasers ι S) (u : S → S) (r : ℝ) (κ : S) (i k : ι) : ℂ := L.strength i k r * (L.profile i k (u κ) * ph (r * (L.energy i κ - L.energy k κ)))

/-- One more step from the amplitudes `F`. -/
noncomputable def step (L : Lasers ι S) (u : S → S) (F : ℝ → S → ι → ι → ℂ) (r : ℝ) (κ : S) (i j : ι) : ℂ := ∑ k, L.rate u r κ i k * F r κ k j

/-- **The amplitudes after `n` steps between the states.** -/
noncomputable def steps (L : Lasers ι S) (u : S → S) (σ₀ : ℝ) : ℕ → ℝ → S → ι → ι → ℂ
  | 0, _, _, i, j => if i = j then 1 else 0
  | n + 1, s, κ, i, j => -Complex.I * ∫ r in σ₀..s, L.step u (L.steps u σ₀ n) r κ i j

section Series

variable {L : Lasers ι S} {A B : ℝ} {u : S → S} {σ₀ σ₁ : ℝ}

omit [BorelSpace S] [MeasurableSpace S] [Fintype ι] [DecidableEq ι] in
lemma norm_rate_le' (hL : L.Regular A B) (hA : 0 ≤ A) (r : ℝ) (κ : S) (i k : ι) : ‖L.rate u r κ i k‖ ≤ A * B := by
  rw [rate, norm_mul, norm_mul, norm_ph, mul_one]
  exact mul_le_mul (hL.strength_le i k r) (hL.profile_le i k _) (norm_nonneg _) hA

omit [Fintype ι] [DecidableEq ι] in
lemma measurable_rate (hL : L.Regular A B) (ms : ∀ i j, Measurable (L.strength i j)) (cu : Measurable u) (i k : ι) : Measurable fun y : S × ℝ => L.rate u y.2 y.1 i k := by
  have cp : Continuous ph := by unfold ph; fun_prop
  refine ((ms i k).comp measurable_snd).mul (((hL.profile i k).measurable.comp (cu.comp measurable_fst)).mul (cp.measurable.comp (measurable_snd.mul ?_)))
  exact ((hL.energy i).measurable.comp measurable_fst).sub ((hL.energy k).measurable.comp measurable_fst)

omit [DecidableEq ι] in
lemma measurable_step (hL : L.Regular A B) (ms : ∀ i j, Measurable (L.strength i j)) (cu : Measurable u) {F : ℝ → S → ι → ι → ℂ} (mF : ∀ i j, Measurable fun y : S × ℝ => F y.2 y.1 i j) (i j : ι) :
    Measurable fun y : S × ℝ => L.step u F y.2 y.1 i j := Finset.measurable_sum _ fun k _ => (measurable_rate hL ms cu i k).mul (mF k j)

omit [DecidableEq ι] in
lemma measurable_step_time (hL : L.Regular A B) (ms : ∀ i j, Measurable (L.strength i j)) (cu : Measurable u) {F : ℝ → S → ι → ι → ℂ} (κ : S) (mF : ∀ i j, Measurable fun r => F r κ i j) (i j : ι) :
    Measurable fun r => L.step u F r κ i j :=
  Finset.measurable_sum _ fun k _ => ((measurable_rate hL ms cu i k).comp (measurable_const.prodMk measurable_id : Measurable fun r : ℝ => (κ, r))).mul (mF k j)

omit [BorelSpace S] [MeasurableSpace S] [DecidableEq ι] in
lemma norm_step_le (hL : L.Regular A B) (hA : 0 ≤ A) {F : ℝ → S → ι → ι → ℂ} {C r : ℝ} {κ : S} {j : ι} (h : ∀ k, ‖F r κ k j‖ ≤ C) (i : ι) : ‖L.step u F r κ i j‖ ≤ Fintype.card ι * (A * B) * C := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * B * C) fun k _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ]; ring))
  rw [norm_mul]
  exact mul_le_mul (norm_rate_le' hL hA r κ i k) (h k) (norm_nonneg _) ((norm_nonneg _).trans (norm_rate_le' (u := u) hL hA r κ i k))

omit [DecidableEq ι] in
lemma integrable_step (hL : L.Regular A B) (hA : 0 ≤ A) (ms : ∀ i j, Measurable (L.strength i j)) (cu : Measurable u) {F : ℝ → S → ι → ι → ℂ} (κ : S) (cF : ∀ i j, Continuous fun r => F r κ i j)
    (i j : ι) (x y : ℝ) : IntervalIntegrable (fun r => L.step u F r κ i j) volume x y := by
  have g : IntervalIntegrable (fun r => ∑ k, A * B * ‖F r κ k j‖) volume x y := (continuous_finsetSum _ fun k _ => continuous_const.mul (cF k j).norm).intervalIntegrable _ _
  refine g.mono_fun' (measurable_step_time hL ms cu κ (fun i j => (cF i j).measurable) i j).aestronglyMeasurable (ae_of_all _ fun r => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_rate_le' hL hA r κ i k) (norm_nonneg _)

omit [NormedAddCommGroup S] [BorelSpace S] in
/-- An integral up to a time, as a function of this time and of the momentum. -/
lemma measurable_primitive {F : S × ℝ → ℂ} (mF : Measurable F) (σ₀ : ℝ) : Measurable fun y : S × ℝ => ∫ r in σ₀..y.2, F (y.1, r) := by
  have part : ∀ E : Set (ℝ × ℝ), MeasurableSet E → Measurable fun y : S × ℝ => ∫ r in {r | (y.2, r) ∈ E}, F (y.1, r) := fun E hE => by
    have m1 : Measurable fun z : (S × ℝ) × ℝ => F (z.1.1, z.2) := mF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have m2 : MeasurableSet {z : (S × ℝ) × ℝ | (z.1.2, z.2) ∈ E} := ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hE
    have e : ∀ y : S × ℝ, ∫ r in {r | (y.2, r) ∈ E}, F (y.1, r) = ∫ r, {z : (S × ℝ) × ℝ | (z.1.2, z.2) ∈ E}.indicator (fun z : (S × ℝ) × ℝ => F (z.1.1, z.2)) (y, r) := fun y => by
      rw [← integral_indicator (show MeasurableSet {r | (y.2, r) ∈ E} from measurable_prodMk_left hE)]
      rfl
    simp only [e]
    exact (m1.indicator m2).stronglyMeasurable.integral_prod_right'.measurable
  have p1 := part {z | σ₀ < z.2 ∧ z.2 ≤ z.1} ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))
  have p2 := part {z | z.1 < z.2 ∧ z.2 ≤ σ₀} ((measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
  exact p1.sub p2

/-- The terms are continuous in time and measurable. -/
lemma steps_measurable (hL : L.Regular A B) (hA : 0 ≤ A) (ms : ∀ i j, Measurable (L.strength i j)) (cu : Measurable u) (n : ℕ) :
    (∀ κ i j, Continuous fun s => L.steps u σ₀ n s κ i j) ∧ ∀ i j, Measurable fun y : S × ℝ => L.steps u σ₀ n y.2 y.1 i j := by
  induction n with
  | zero => exact ⟨fun κ i j => continuous_const, fun i j => measurable_const⟩
  | succ n ih =>
    refine ⟨fun κ i j => ?_, fun i j => ?_⟩
    · exact continuous_const.mul (intervalIntegral.continuous_primitive (integrable_step hL hA ms cu κ (ih.1 κ) i j) σ₀)
    · exact (measurable_primitive (measurable_step hL ms cu ih.2 i j) σ₀).const_mul _

lemma integral_factorial (M σ₀ s : ℝ) (n : ℕ) : ∫ r in σ₀..s, M * ((M * (r - σ₀)) ^ n / n !) = (M * (s - σ₀)) ^ (n + 1) / (n + 1)! := by
  have d : ∀ r ∈ uIcc σ₀ s, HasDerivAt (fun r => (M * (r - σ₀)) ^ (n + 1) / (n + 1)!) (M * ((M * (r - σ₀)) ^ n / n !)) r := fun r _ => by
    have h := ((((hasDerivAt_id r).sub_const σ₀).const_mul M).pow (n + 1)).div_const ((n + 1)! : ℝ)
    refine h.congr_deriv ?_
    rw [Nat.factorial_succ]
    have : (n ! : ℝ) ≠ 0 := by positivity
    push_cast
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

omit [MeasurableSpace S] [BorelSpace S] in
/-- **`n` steps in a short time have a small amplitude.** -/
lemma norm_steps_le (hL : L.Regular A B) (hA : 0 ≤ A) (n : ℕ) : ∀ (κ : S) (i j : ι) (s : ℝ), σ₀ ≤ s → ‖L.steps u σ₀ n s κ i j‖ ≤ (Fintype.card ι * (A * B) * (s - σ₀)) ^ n / n ! := by
  induction n with
  | zero =>
    intro κ i j s _
    simp only [steps, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    split_ifs <;> simp
  | succ n ih =>
    intro κ i j s hs
    rw [steps, norm_mul, norm_neg, Complex.norm_I, one_mul, ← integral_factorial]
    refine intervalIntegral.norm_integral_le_of_norm_le hs (ae_of_all _ fun r hr => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    exact norm_step_le hL hA (fun k => ih κ k j r hr.1.le) i

/-! ## B. Their sum -/

/-- The time, held inside the pulse. -/
noncomputable def held (σ₀ σ₁ r : ℝ) : ℝ := max σ₀ (min r σ₁)

lemma held_mem (h : σ₀ ≤ σ₁) (r : ℝ) : held σ₀ σ₁ r ∈ Icc σ₀ σ₁ := ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

lemma held_eq {r : ℝ} (hr : r ∈ Icc σ₀ σ₁) : held σ₀ σ₁ r = r := by rw [held, min_eq_left hr.2, max_eq_right hr.1]

/-- The size of the term with `n` steps. -/
noncomputable def stepSize (ι : Type*) [Fintype ι] (A B σ₀ σ₁ : ℝ) (n : ℕ) : ℝ := (Fintype.card ι * (A * B) * (σ₁ - σ₀)) ^ n / n !

omit [DecidableEq ι] in
lemma summable_stepSize : Summable (stepSize ι A B σ₀ σ₁) := Real.summable_pow_div_factorial _

omit [MeasurableSpace S] [BorelSpace S] in
lemma norm_steps_held_le (hL : L.Regular A B) (hA : 0 ≤ A) (hB : 0 ≤ B) (h01 : σ₀ ≤ σ₁) (n : ℕ) (κ : S) (i j : ι) (r : ℝ) :
    ‖L.steps u σ₀ n (held σ₀ σ₁ r) κ i j‖ ≤ stepSize ι A B σ₀ σ₁ n := by
  have h := held_mem h01 r
  refine (norm_steps_le hL hA n κ i j _ h.1).trans ?_
  have h0 : 0 ≤ held σ₀ σ₁ r - σ₀ := by linarith [h.1]
  have h1 : held σ₀ σ₁ r - σ₀ ≤ σ₁ - σ₀ := by linarith [h.2]
  unfold stepSize
  gcongr

/-- **The sum over all numbers of steps.** -/
noncomputable def allSteps (L : Lasers ι S) (u : S → S) (σ₀ σ₁ : ℝ) (s : ℝ) (κ : S) : Matrix ι ι ℂ := Matrix.of fun i j => ∑' n, L.steps u σ₀ n (held σ₀ σ₁ s) κ i j

lemma allSteps_props (hL : L.Regular A B) (hA : 0 ≤ A) (hB : 0 ≤ B) (ms : ∀ i j, Measurable (L.strength i j)) (cu : Measurable u) (h01 : σ₀ ≤ σ₁) :
    (∀ κ i j, Continuous fun s => L.allSteps u σ₀ σ₁ s κ i j) ∧ (∀ s κ i j, ‖L.allSteps u σ₀ σ₁ s κ i j‖ ≤ ∑' n, stepSize ι A B σ₀ σ₁ n) ∧ ∀ s i j, Measurable fun κ => L.allSteps u σ₀ σ₁ s κ i j := by
  have P := fun n => steps_measurable (L := L) (u := u) (σ₀ := σ₀) hL hA ms cu n
  have b := fun n κ i j r => norm_steps_held_le (u := u) hL hA hB h01 n κ i j r
  have ch : Continuous (held σ₀ σ₁) := by unfold held; fun_prop
  refine ⟨fun κ i j => ?_, fun s κ i j => ?_, fun s i j => ?_⟩
  · exact continuous_tsum (fun n => ((P n).1 κ i j).comp ch) summable_stepSize fun n r => b n κ i j r
  · exact tsum_of_norm_bounded summable_stepSize.hasSum fun n => b n κ i j s
  · refine measurable_of_tendsto_metrizable (f := fun N κ => ∑ n ∈ Finset.range N, L.steps u σ₀ n (held σ₀ σ₁ s) κ i j) (fun N => Finset.measurable_sum _ fun n _ => ?_)
      (tendsto_pi_nhds.2 fun κ => (Summable.of_norm_bounded summable_stepSize fun n => b n κ i j s).hasSum.tendsto_sum_nat)
    exact ((P n).2 i j).comp (measurable_id.prodMk measurable_const)

/-- The sum of the series solves the equation for the integral. -/
lemma allSteps_eq (hL : L.Regular A B) (hA : 0 ≤ A) (hB : 0 ≤ B) (ms : ∀ i j, Measurable (L.strength i j)) (cu : Measurable u) (h01 : σ₀ ≤ σ₁) (κ : S) (i j : ι) {s : ℝ} (hs : s ∈ Icc σ₀ σ₁) :
    L.allSteps u σ₀ σ₁ s κ i j = (if i = j then 1 else 0) + -Complex.I * ∫ r in σ₀..s, L.step u (L.allSteps u σ₀ σ₁) r κ i j := by
  have b := fun n κ i j r => norm_steps_held_le (u := u) hL hA hB h01 n κ i j r
  have sm : ∀ κ i j r, Summable fun n => L.steps u σ₀ n (held σ₀ σ₁ r) κ i j := fun κ i j r => Summable.of_norm_bounded summable_stepSize fun n => b n κ i j r
  have h1 := (sm κ i j s).tsum_eq_zero_add
  rw [allSteps, Matrix.of_apply, h1]
  congr 1
  simp only [held_eq hs, steps, tsum_mul_left]
  congr 1
  have ir : ∀ r ∈ uIoc σ₀ s, r ∈ Icc σ₀ σ₁ := fun r hr => by rw [uIoc_of_le hs.1] at hr; exact ⟨hr.1.le, hr.2.trans hs.2⟩
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => Fintype.card ι * (A * B) * stepSize ι A B σ₀ σ₁ n) (fun n => ?_) (fun n => ae_of_all _ fun r hr => ?_)
    (ae_of_all _ fun r _ => summable_stepSize.mul_left _) intervalIntegrable_const (ae_of_all _ fun r hr => ?_)).tsum_eq
  · exact (measurable_step_time hL ms cu κ (fun i j => ((steps_measurable hL hA ms cu n).1 κ i j).measurable) i j).aestronglyMeasurable
  · refine norm_step_le hL hA (fun k => ?_) i
    have := b n κ k j r
    rwa [held_eq (ir r hr)] at this
  · refine hasSum_sum fun k _ => HasSum.mul_left _ ?_
    have := (sm κ k j r).hasSum
    simp only [held_eq (ir r hr)] at this
    simpa only [allSteps, Matrix.of_apply, held_eq (ir r hr)] using this

/-- **Every set of regular lasers has its matrices** for an atom at a known place. -/
theorem exists_turns (hL : L.Regular A B) (hA : 0 ≤ A) (ms : ∀ i j, Measurable (L.strength i j)) (rs : ∀ i j s, ContinuousWithinAt (L.strength i j) (Ici s) s) (cu : Measurable u) (h01 : σ₀ ≤ σ₁) :
    ∃ W : ℝ → S → Matrix ι ι ℂ, L.Turns u σ₀ σ₁ W ∧ ∀ κ, W σ₀ κ = 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ _ => 1, ⟨fun _ i => isEmptyElim i, ⟨0, fun _ _ _ i => isEmptyElim i⟩, fun _ i => isEmptyElim i, fun _ _ _ i => isEmptyElim i⟩, fun _ => rfl⟩
  have B0 : 0 ≤ B := by obtain ⟨i₀⟩ := hι; exact (norm_nonneg _).trans (hL.profile_le i₀ i₀ 0)
  obtain ⟨cW, nW, mW⟩ := allSteps_props (u := u) hL hA B0 ms cu h01
  have eq := fun κ i j s hs => allSteps_eq (u := u) hL hA B0 ms cu h01 κ i j (s := s) hs
  refine ⟨L.allSteps u σ₀ σ₁, ⟨mW, ⟨_, fun s _ κ i j => nW s κ i j⟩, fun κ i j => (cW κ i j).continuousOn, fun s hs κ i j => ?_⟩, fun κ => ?_⟩
  · have cp : Continuous ph := by unfold ph; fun_prop
    have w : ContinuousWithinAt (fun r => L.step u (L.allSteps u σ₀ σ₁) r κ i j) (Ici s) s := by
      refine tendsto_finsetSum _ fun k _ => Tendsto.mul ?_ (cW κ k j).continuousWithinAt.tendsto
      exact ((rs i k s).mul (continuous_const.mul (cp.comp (by fun_prop : Continuous fun r => r * (L.energy i κ - L.energy k κ)))).continuousWithinAt).tendsto
    have m := (measurable_step_time hL ms cu κ (fun i j => (cW κ i j).measurable) i j).stronglyMeasurable
    have d := ((intervalIntegral.integral_hasDerivWithinAt_right (a := σ₀) (b := s) (s := Ici s) (t := Ioi s) (integrable_step hL hA ms cu κ (cW κ) i j _ _)
      m.stronglyMeasurableAtFilter (w.mono Ioi_subset_Ici_self)).const_mul (-Complex.I)).const_add (if i = j then (1 : ℂ) else 0)
    refine (d.congr_of_eventuallyEq ?_ (eq κ i j s (Ico_subset_Icc_self hs))).congr_deriv (by simp only [step, rate])
    filter_upwards [Ico_mem_nhdsGE hs.2] with r hr using eq κ i j r ⟨hs.1.trans hr.1, hr.2.le⟩
  · ext i j
    rw [eq κ i j σ₀ ⟨le_rfl, h01⟩, intervalIntegral.integral_same, mul_zero, add_zero, Matrix.one_apply]

end Series

end Lasers

/-! ## C. The size of the amplitudes -/

/-- **How far a second push takes a vector.** The first part `p` of the rate only turns `f`, and the second part `e` is at most `c`. -/
lemma norm_le_of_turn_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f p e : ℝ → E} {s₀ s₁ c : ℝ} (hs : s₀ ≤ s₁) (cf : ContinuousOn f (Icc s₀ s₁)) (c0 : 0 ≤ c)
    (df : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt f (p s + e s) (Ici s) s) (turn : ∀ s ∈ Ico s₀ s₁, (⟪f s, p s⟫_ℂ).re = 0) (he : ∀ s ∈ Ico s₀ s₁, ‖e s‖ ≤ c) : ‖f s₁‖ ≤ ‖f s₀‖ + (s₁ - s₀) * c :=
  norm_le_of_turn hs cf df c0 fun s h => by
    rw [inner_add_right, Complex.add_re, turn s h, zero_add]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (he s h) (norm_nonneg (f s))).trans_eq (mul_comm _ _)))

omit [DecidableEq ι] in
/-- A Hermitian matrix of rates only turns a vector. -/
lemma re_inner_hermitian {H : ι → ι → ℂ} (sym : ∀ i k, conj (H i k) = H k i) (x : EuclideanSpace ℂ ι) : (⟪x, WithLp.toLp 2 fun i => -Complex.I * ∑ k, H i k * x k⟫_ℂ).re = 0 := by
  have e : ⟪x, WithLp.toLp 2 fun i => -Complex.I * ∑ k, H i k * x k⟫_ℂ = -Complex.I * ∑ i, ∑ k, H i k * x k * conj (x i) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have s : conj (∑ i, ∑ k, H i k * x k * conj (x i)) = ∑ i, ∑ k, H i k * x k * conj (x i) := by
    simp only [map_sum, map_mul, sym, Complex.conj_conj]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  simp [Complex.conj_eq_iff_im.1 s]

namespace Lasers

variable (L : Lasers ι S)

/-- What the lasers do to the amplitudes of an atom at the place `u κ`. -/
noncomputable def turnRate (u : S → S) (r : ℝ) (κ : S) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => -Complex.I * ∑ k, L.rate u r κ i k * x k

variable {L}

omit [NormedAddCommGroup S] [MeasurableSpace S] [BorelSpace S] [DecidableEq ι] in
/-- They only turn them. -/
lemma re_inner_turnRate (hH : L.Hermitian) (u : S → S) (r : ℝ) (κ : S) (x : EuclideanSpace ℂ ι) : (⟪x, L.turnRate u r κ x⟫_ℂ).re = 0 :=
  re_inner_hermitian (fun i k => by
    have h := hH i k r (u κ)
    rw [rate, rate, ← mul_assoc, map_mul, h, conj_ph, ← mul_assoc]
    congr 2; ring) x

/-- **A column of the matrix**: the amplitudes of an atom that starts in the state `b`. -/
noncomputable def amplitudes (W : ℝ → S → Matrix ι ι ℂ) (κ : S) (b : ι) (s : ℝ) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => W s κ i b

variable {u : S → S} {σ₀ σ₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ}

omit [NormedAddCommGroup S] [BorelSpace S] in
lemma Turns.continuousOn_amplitudes (h : L.Turns u σ₀ σ₁ W) (κ : S) (b : ι) : ContinuousOn (amplitudes W κ b) (Icc σ₀ σ₁) :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => h.cont κ i b)

omit [NormedAddCommGroup S] [BorelSpace S] in
lemma Turns.hasDeriv_amplitudes (h : L.Turns u σ₀ σ₁ W) (κ : S) (b : ι) {s : ℝ} (hs : s ∈ Ico σ₀ σ₁) : HasDerivWithinAt (amplitudes W κ b) (L.turnRate u s κ (amplitudes W κ b s)) (Ici s) s := by
  have d := hasDerivWithinAt_pi.2 fun i => h.deriv s hs κ i b
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℂ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s d)

omit [NormedAddCommGroup S] [BorelSpace S] in
/-- **The lasers don't add atoms.** -/
theorem Turns.norm_amplitudes_le (h : L.Turns u σ₀ σ₁ W) (hH : L.Hermitian) {κ : S} (W0 : W σ₀ κ = 1) (b : ι) {s : ℝ} (hs : s ∈ Icc σ₀ σ₁) : ‖amplitudes W κ b s‖ ≤ 1 := by
  have k := norm_le_of_turn_add (f := amplitudes W κ b) (e := fun _ => 0) (c := 0) hs.1 ((h.continuousOn_amplitudes κ b).mono (Icc_subset_Icc_right hs.2)) le_rfl
    (fun r hr => by rw [add_zero]; exact h.hasDeriv_amplitudes κ b ⟨hr.1, hr.2.trans_le hs.2⟩) (fun r _ => re_inner_turnRate hH u r κ _) fun _ _ => by simp
  have e : amplitudes W κ b σ₀ = EuclideanSpace.single b 1 := by
    ext i; simp [amplitudes, W0, Matrix.one_apply]
  rwa [mul_zero, add_zero, e, PiLp.norm_single, norm_one] at k

end Lasers

end PhyslibColdAtoms.Scattering
