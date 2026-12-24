/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.WithDensity

/-!
# Random collisions one trial at a time

## Overview

Particle simulations of a gas draw collisions by trials: propose an event, keep it with some
probability, carry it out. This file proves what such a trial does, for any state space.

* **The rate.** A proposal drawn with density `q`, kept with probability `a` and then carried out
  with probability `min 1 (h r / (q a))` happens with probability `min (q a) (h r)`: exactly
  `h` times the wanted rate `r`, whatever `q` and `a` are, until `h r` exceeds `q a`.
* **The equilibrium.** If the rates satisfy detailed balance, the step keeps the equilibrium for
  every step length `h` for which it is defined, not only for small ones, and steps can be combined
  in any order.
* **What can go wrong.** A step chosen by looking at the state can destroy an equilibrium that every
  single step keeps. It is safe if the quantity looked at does not change in the step.

## Key results

* `keep_mul_min`, `sum_marks` : the rate of a trial, one mark and all marks.
* `jumpStep`, `isReversible_jumpStep`, `invariant_jumpStep` : one trial from a rate kernel.
* `invariant_foldr`, `invariant_mix` : steps in any order, steps chosen at random.
* `invariant_piecewise`, `not_invariant_piecewise` : steps chosen by the state.

The steps are mathematical kernels. That a program implements them is not part of the statement.
-/

namespace PhyslibColdAtoms.Simulation

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ## A. The rate of one trial -/

/-- A proposal that is kept with probability `a` and then carried out with probability
`min 1 (p / a)` happens with probability `min a p`. -/
theorem keep_mul_min {a p : ℝ} (ha : 0 < a) : a * min 1 (p / a) = min a p := by
  rw [mul_min_of_nonneg _ _ ha.le, mul_one, mul_div_cancel₀ _ ha.ne']

/-- The part of the wanted probability `p` that is lost at `p > a`. -/
theorem lost_eq (a p : ℝ) : p - min a p = max 0 (p - a) := by
  rcases le_total a p with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonneg.2 h)]
  · rw [min_eq_right h, sub_self, max_eq_left (sub_nonpos.2 h)]

/-- **All marks together**: marks `z` are proposed with probability `q z`, kept with probability
`a z`, and carried out with probability `min 1 (h R z / (q z a z))`. If nothing is cut off, events
happen with probability `h ∑ R z`: neither `q` nor `a` matters. -/
theorem sum_marks {Z : Type*} (s : Finset Z) {q a R : Z → ℝ} {h : ℝ} (hq : ∀ z ∈ s, 0 < q z)
    (ha : ∀ z ∈ s, 0 < a z) (hc : ∀ z ∈ s, h * R z ≤ q z * a z) :
    ∑ z ∈ s, q z * (a z * min 1 (h * R z / q z / a z)) = h * ∑ z ∈ s, R z := by
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [keep_mul_min (ha z hz), mul_min_of_nonneg _ _ (hq z hz).le,
    mul_div_cancel₀ _ (hq z hz).ne', min_eq_right (hc z hz)]

/-- In general every mark loses what lies above `q z a z`, and nothing else. -/
theorem sum_marks_lost {Z : Type*} (s : Finset Z) {q a R : Z → ℝ} {h : ℝ}
    (hq : ∀ z ∈ s, 0 < q z) (ha : ∀ z ∈ s, 0 < a z) :
    h * ∑ z ∈ s, R z - ∑ z ∈ s, q z * (a z * min 1 (h * R z / q z / a z)) =
      ∑ z ∈ s, max 0 (h * R z - q z * a z) := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [keep_mul_min (ha z hz), mul_min_of_nonneg _ _ (hq z hz).le,
    mul_div_cancel₀ _ (hq z hz).ne', lost_eq]

/-- **Trials needed**: `M` trials, each of which carries out at most one event, cannot give more
than `M` expected events, so a step without losses needs at least as many trials as it has
events. -/
theorem trials_ge {Z : Type*} (s : Finset Z) {q a R : Z → ℝ} {h : ℝ} {M : ℕ} (hM : M ≠ 0)
    (hq : ∀ z ∈ s, 0 ≤ q z) (hq1 : ∑ z ∈ s, q z ≤ 1) (ha : ∀ z ∈ s, a z ≤ 1)
    (hc : ∀ z ∈ s, h / M * R z ≤ q z * a z) : h * ∑ z ∈ s, R z ≤ M := by
  have h1 : h / M * ∑ z ∈ s, R z ≤ 1 := by
    rw [mul_sum]
    exact (sum_le_sum fun z hz =>
      (hc z hz).trans (mul_le_of_le_one_right (hq z hz) (ha z hz))).trans hq1
  have hM' : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  rw [div_mul_eq_mul_div, div_le_one hM'] at h1
  exact h1

/-- Rounding a mean number `x` of trials up with probability `x - ⌊x⌋` keeps the mean. -/
theorem mean_round (x : ℝ) :
    (1 - Int.fract x) * ⌊x⌋ + Int.fract x * (⌊x⌋ + 1) = x := by
  linear_combination Int.floor_add_fract x

/-! ### One random number for several branches

The branches are laid side by side on the line, and one number `u`, uniform on `[0, B)`, picks the
branch in which it falls. -/

/-- The part of `[0, B)` in which branch `i` is picked, `S` the running sums. -/
theorem volume_branch (S : ℕ → ℝ) (B : ℝ) (i : ℕ) (h0 : 0 ≤ S i) :
    volume (Set.Ico (S i) (S (i + 1)) ∩ Set.Ico 0 B) =
      ENNReal.ofReal (min (S (i + 1)) B - S i) := by
  rw [Set.Ico_inter_Ico, sup_eq_left.2 h0, Real.volume_Ico]

/-- Below the bound every branch gets its full rate. -/
theorem volume_branch_of_le (S : ℕ → ℝ) {B : ℝ} (i : ℕ) (h0 : 0 ≤ S i) (h : S (i + 1) ≤ B) :
    volume (Set.Ico (S i) (S (i + 1)) ∩ Set.Ico 0 B) = ENNReal.ofReal (S (i + 1) - S i) := by
  rw [volume_branch S B i h0, min_eq_left h]

/-- Above the bound the loss is not shared: a branch that starts beyond `B` is never picked. -/
theorem volume_branch_of_ge (S : ℕ → ℝ) {B : ℝ} (i : ℕ) (h0 : 0 ≤ S i) (h : B ≤ S i) :
    volume (Set.Ico (S i) (S (i + 1)) ∩ Set.Ico 0 B) = 0 := by
  rw [volume_branch S B i h0, ENNReal.ofReal_eq_zero, sub_nonpos]
  exact (min_le_right _ _).trans h

/-! ## B. One trial as a step of a Markov chain -/

variable {α : Type*} [MeasurableSpace α]

/-- **One trial.** `Q x` is the measure of the events from `x`: `Q x B` is the probability that the
trial takes `x` into `B` by an event. Otherwise nothing happens. -/
noncomputable def jumpStep (Q : Kernel α α) [IsSFiniteKernel Q] : Kernel α α :=
  Q + Kernel.withDensity Kernel.id fun x _ => 1 - Q x Set.univ

variable (Q : Kernel α α) [IsSFiniteKernel Q]

omit [IsSFiniteKernel Q] in
private theorem measurable_rest :
    Measurable (Function.uncurry fun (x _ : α) => 1 - Q x Set.univ) :=
  (measurable_const.sub (Q.measurable_coe .univ)).comp measurable_fst

theorem jumpStep_apply {B : Set α} (hB : MeasurableSet B) (x : α) :
    jumpStep Q x B = Q x B + (1 - Q x Set.univ) * B.indicator 1 x := by
  rw [jumpStep, Kernel.add_apply, Measure.add_apply,
    Kernel.withDensity_apply' _ (measurable_rest Q), Kernel.id_apply, lintegral_const,
    Measure.restrict_apply_univ, Measure.dirac_apply' _ hB]

/-- The step is a probability law as long as the events have probability at most one. -/
theorem isMarkovKernel_jumpStep (h : ∀ x, Q x Set.univ ≤ 1) : IsMarkovKernel (jumpStep Q) :=
  ⟨fun x => ⟨by
    rw [jumpStep_apply Q .univ, Set.indicator_univ, Pi.one_apply, mul_one,
      add_tsub_cancel_of_le (h x)]⟩⟩

variable {Q} {π : Measure α}

/-- **Detailed balance of the events is detailed balance of the step**, for every step length. -/
theorem isReversible_jumpStep (h : Kernel.IsReversible Q π) :
    Kernel.IsReversible (jumpStep Q) π := by
  intro A B hA hB
  have hm : Measurable fun x => 1 - Q x Set.univ :=
    measurable_const.sub (Q.measurable_coe .univ)
  have key : ∀ {A B : Set α}, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, jumpStep Q x B ∂π =
        ∫⁻ x in A, Q x B ∂π + ∫⁻ x in B ∩ A, (1 - Q x Set.univ) ∂π := by
    intro A B hA hB
    rw [lintegral_congr fun x => jumpStep_apply Q hB x, lintegral_add_left (Q.measurable_coe hB)]
    congr 1
    rw [← Measure.restrict_restrict hB, ← lintegral_indicator hB]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  rw [key hA hB, key hB hA, h hA hB, Set.inter_comm]

/-- **The equilibrium is kept exactly**, however long the step is, as long as the events have
probability at most one. -/
theorem invariant_jumpStep (h : Kernel.IsReversible Q π) (h1 : ∀ x, Q x Set.univ ≤ 1) :
    Kernel.Invariant (jumpStep Q) π :=
  have := isMarkovKernel_jumpStep Q h1
  (isReversible_jumpStep h).invariant

omit [IsSFiniteKernel Q] in
/-- Several kinds of events, each in balance with its own reverse. -/
theorem isReversible_add {R : Kernel α α} (h : Kernel.IsReversible Q π)
    (h' : Kernel.IsReversible R π) : Kernel.IsReversible (Q + R) π := by
  intro A B hA hB
  have e : ∀ x C, (Q + R) x C = Q x C + R x C := fun x C => by
    rw [Kernel.add_apply, Measure.add_apply]
  simp_rw [e]
  rw [lintegral_add_left (Q.measurable_coe hB), lintegral_add_left (Q.measurable_coe hA),
    h hA hB, h' hA hB]

/-- **Events with a density**: proposals `ρ`, the same from everywhere, with a rate `w x y` that
satisfies detailed balance `f x w x y = f y w y x` against the density `f` of the equilibrium. -/
theorem isReversible_withDensity {ρ : Measure α} [SFinite ρ] {f : α → ℝ≥0∞} {w : α → α → ℝ≥0∞}
    (hf : Measurable f) (hw : Measurable (Function.uncurry w))
    (hb : ∀ x y, f x * w x y = f y * w y x) :
    Kernel.IsReversible (Kernel.withDensity (Kernel.const α ρ) w) (ρ.withDensity f) := by
  intro A B hA hB
  have hs : Measurable fun p : α × α => f p.1 * w p.1 p.2 :=
    (hf.comp measurable_fst).mul hw
  have key : ∀ {A B : Set α}, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, Kernel.withDensity (Kernel.const α ρ) w x B ∂ρ.withDensity f =
        ∫⁻ x in A, ∫⁻ y in B, f x * w x y ∂ρ ∂ρ := by
    intro A B hA hB
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hf (Kernel.measurable_coe _ hB) hA]
    refine setLIntegral_congr_fun hA fun x _ => ?_
    simp only [Pi.mul_apply]
    rw [Kernel.withDensity_apply' _ hw, Kernel.const_apply,
      ← lintegral_const_mul _ (show Measurable (w x) from hw.comp measurable_prodMk_left)]
  rw [key hA hB, key hB hA, lintegral_lintegral_swap]
  · refine lintegral_congr fun y => lintegral_congr fun x => hb x y
  · exact hs.aemeasurable

/-! ## C. Combining steps -/

/-- **Any number of steps in any order** keeps an equilibrium that each of them keeps. -/
theorem invariant_foldr (l : List (Kernel α α)) (h : ∀ κ ∈ l, Kernel.Invariant κ π) :
    Kernel.Invariant (l.foldr (fun κ η => κ ∘ₖ η) Kernel.id) π := by
  induction l with
  | nil => exact Measure.id_comp
  | cons κ l ih =>
    exact (h κ List.mem_cons_self).comp (ih fun η hη => h η (List.mem_cons_of_mem _ hη))

/-- A step chosen at random, **with probabilities that do not depend on the state**. -/
theorem invariant_mix {ι : Type*} (s : Finset ι) (p : ι → ℝ≥0∞) (hp : ∑ i ∈ s, p i = 1)
    (κ : ι → Kernel α α) (h : ∀ i ∈ s, Kernel.Invariant (κ i) π) :
    ∀ B, MeasurableSet B → ∫⁻ x, ∑ i ∈ s, p i * κ i x B ∂π = π B := by
  intro B hB
  rw [lintegral_finsetSum _ fun i _ => ((κ i).measurable_coe hB).const_mul _]
  calc ∑ i ∈ s, ∫⁻ x, p i * κ i x B ∂π = ∑ i ∈ s, p i * π B := by
        refine sum_congr rfl fun i hi => ?_
        rw [lintegral_const_mul _ ((κ i).measurable_coe hB),
          ← Measure.bind_apply hB (κ i).aemeasurable, (h i hi).def]
    _ = π B := by rw [← sum_mul, hp, one_mul]

/-- **A step chosen by the state is safe if the choice does not change in the step**: `κ` is used
on `s`, `η` outside, and neither leads across. -/
theorem invariant_piecewise {κ η : Kernel α α} [IsMarkovKernel κ] [IsMarkovKernel η] {s : Set α}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) (hκ : Kernel.IsReversible κ π)
    (hη : Kernel.IsReversible η π) (h1 : ∀ x ∈ s, κ x sᶜ = 0) (h2 : ∀ x ∈ sᶜ, η x s = 0) :
    Kernel.Invariant (Kernel.piecewise hs κ η) π := by
  have hrev : Kernel.IsReversible (Kernel.piecewise hs κ η) π := by
    have key : ∀ {A B : Set α}, MeasurableSet A → MeasurableSet B →
        ∫⁻ x in A, Kernel.piecewise hs κ η x B ∂π =
          ∫⁻ x in A ∩ s, κ x (B ∩ s) ∂π + ∫⁻ x in A ∩ sᶜ, η x (B ∩ sᶜ) ∂π := by
      intro A B hA hB
      rw [← lintegral_inter_add_diff (fun x => Kernel.piecewise hs κ η x B) A hs,
        Set.diff_eq]
      congr 1
      · refine setLIntegral_congr_fun (hA.inter hs) fun x hx => ?_
        rw [Kernel.piecewise_apply', if_pos hx.2, ← measure_inter_add_diff B hs,
          measure_mono_null (Set.sdiff_subset_compl _ _) (h1 x hx.2), add_zero]
      · refine setLIntegral_congr_fun (hA.inter hs.compl) fun x hx => ?_
        rw [Kernel.piecewise_apply', if_neg hx.2, ← measure_inter_add_diff B hs,
          measure_mono_null Set.inter_subset_right (h2 x hx.2), zero_add, Set.diff_eq]
    intro A B hA hB
    rw [key hA hB, key hB hA, hκ (hA.inter hs) (hB.inter hs),
      hη (hA.inter hs.compl) (hB.inter hs.compl)]
  exact hrev.invariant

/-- **It is not safe in general.** Two states, equally likely in equilibrium. "Draw a new state" and
"do nothing" both keep this equilibrium. Drawing a new state only in state `true` does not: the
gas collects in `false`. -/
theorem not_invariant_piecewise :
    ∃ (π : Measure Bool) (κ η : Kernel Bool Bool), IsProbabilityMeasure π ∧ IsMarkovKernel κ ∧
      IsMarkovKernel η ∧ Kernel.Invariant κ π ∧ Kernel.Invariant η π ∧
      ¬ Kernel.Invariant (Kernel.piecewise (measurableSet_singleton true) κ η) π := by
  let π : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hp : IsProbabilityMeasure π := ⟨by
    simp [π, ENNReal.inv_two_add_inv_two]⟩
  refine ⟨π, Kernel.const _ π, Kernel.id, hp, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp_rw [Kernel.const_apply]
    rw [lintegral_const, measure_univ, mul_one]
  · exact Measure.id_comp
  · intro h
    have h1 := congrArg (fun m : Measure Bool => m {true}) h.def
    rw [Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _)] at h1
    have h2 : π {true} = 2⁻¹ := by simp [π]
    have h3 : ∫⁻ x, Kernel.piecewise (measurableSet_singleton true) (Kernel.const _ π) Kernel.id x
        {true} ∂π = 2⁻¹ * 2⁻¹ := by
      simp [π, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
        Kernel.piecewise_apply', Kernel.id_apply]
    rw [h3, h2] at h1
    have h4 := congrArg ENNReal.toReal h1
    norm_num at h4

end PhyslibColdAtoms.Simulation
