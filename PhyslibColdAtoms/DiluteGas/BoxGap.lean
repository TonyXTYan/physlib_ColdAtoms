/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Probability.ConditionalProbability
import PhyslibColdAtoms.DiluteGas.DysonLemma

/-!
# The kinetic energy of atoms in a box keeps their wave nearly constant

## Overview

`N` atoms in a cube of side `ℓ`, with no condition on the wave at the walls. The state of lowest kinetic
energy is constant. Any other wave `Ψ` pays for its deviation from the constant:

  `⟨|Ψ|²⟩ - |⟨Ψ⟩|² ≤ (ℓ²/2) ∑ᵢ ⟨|∇ᵢΨ|²⟩`,

where `⟨·⟩` is the average over all positions in the cube. The factor does not depend on the number of
atoms. (The best factor is `ℓ²/π²`.)

## Key results

* `integral_norm_sq_eq` : the variance is half the mean squared difference of two independent samples.
* `integral_norm_sq_le_sum` : the variance of a function of independent variables is at most the sum of
  the variances in each variable (Efron and Stein).
* `box_gap` : the bound above.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function
open ManyAtoms (Pos partialD gradSq)
open scoped ENNReal

/-! ## A. Independent variables -/

section Variance

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

lemma integrable_of_bdd {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf C (ae_of_all _ hC)

/-- **The variance from two independent samples**: `⟨|f|²⟩ = |⟨f⟩|² + ½⟨|f(x) - f(y)|²⟩`. -/
theorem integral_norm_sq_eq {f : E → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ‖∫ x, f x ∂μ‖ ^ 2 + 1 / 2 * ∫ x, ∫ y, ‖f x - f y‖ ^ 2 ∂μ ∂μ := by
  have hi : Integrable f μ := integrable_of_bdd hf.aestronglyMeasurable hC
  have hi2 : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    integrable_of_bdd (hf.norm.pow_const 2).aestronglyMeasurable (C := C ^ 2) fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  set c := ∫ x, f x ∂μ
  have h1 : ∀ x, ∫ y, ‖f x - f y‖ ^ 2 ∂μ = ‖f x‖ ^ 2 - 2 * inner ℝ (f x) c + ∫ y, ‖f y‖ ^ 2 ∂μ :=
    fun x => by
    simp only [norm_sub_sq_real]
    have h2 : Integrable (fun y => (inner ℝ (f x) (f y) : ℝ)) μ := hi.const_inner (f x)
    have i1 : Integrable (fun y => ‖f x‖ ^ 2 - 2 * (inner ℝ (f x) (f y) : ℝ)) μ :=
      (integrable_const _).sub (h2.const_mul 2)
    rw [integral_add i1 hi2, integral_sub (integrable_const _) (h2.const_mul 2), integral_const_mul,
      integral_inner hi]
    simp [c]
  have h3 : Integrable (fun x => (inner ℝ (f x) c : ℝ)) μ := hi.inner_const c
  have h4 : ∫ x, (inner ℝ (f x) c : ℝ) ∂μ = ‖c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← integral_inner hi c]
    exact integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
  simp only [h1]
  have i2 : Integrable (fun x => ‖f x‖ ^ 2 - 2 * (inner ℝ (f x) c : ℝ)) μ := hi2.sub (h3.const_mul 2)
  rw [integral_add i2 (integrable_const _), integral_sub hi2 (h3.const_mul 2), integral_const_mul, h4]
  simp
  ring

/-- `|⟨f⟩|² ≤ ⟨|f|²⟩`. -/
theorem norm_integral_sq_le {f : E → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [integral_norm_sq_eq hf hC]
  have : 0 ≤ ∫ x, ∫ y, ‖f x - f y‖ ^ 2 ∂μ ∂μ :=
    integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  linarith

/-- How much `f` varies with its variable number `i`: `½⟨|f(X) - f(X with xᵢ redrawn)|²⟩`. -/
noncomputable def variation (μ : Measure E) {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (f : (ι → E) → ℂ) : ℝ :=
  1 / 2 * ∫ X, ∫ y, ‖f X - f (update X i y)‖ ^ 2 ∂μ ∂(Measure.pi fun _ : ι => μ)

lemma measurable_cons {n : ℕ} : Measurable fun z : E × (Fin n → E) => (Fin.cons z.1 z.2 : Fin (n + 1) → E) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simpa [Function.comp_def] using (measurable_pi_apply j).comp measurable_snd

/-- An average over `n + 1` variables, first over the later ones. -/
lemma integral_pi_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {h : (Fin (n + 1) → E) → F} (hm : StronglyMeasurable h) {C : ℝ} (hC : ∀ X, ‖h X‖ ≤ C) :
    ∫ X, h X ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ Y, ∫ x, h (Fin.cons x Y) ∂μ ∂(Measure.pi fun _ : Fin n => μ) := by
  have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have h2 := h1.integral_comp' h
  rw [← h2]
  have h3 : ∀ z : E × (Fin n → E), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm z =
      Fin.cons z.1 z.2 := fun z => by
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
  simp only [h3]
  refine integral_prod_symm (fun z : E × (Fin n → E) => h (Fin.cons z.1 z.2)) ?_
  exact integrable_of_bdd (hm.comp_measurable measurable_cons).aestronglyMeasurable fun z => hC _

/-- **Independent variables**: the variance of `f(x₁, …, xₙ)` is at most the sum of the parts that come
from one variable each. -/
theorem integral_norm_sq_le_sum {n : ℕ} {f : (Fin n → E) → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ X, ‖f X‖ ≤ C) :
    ∫ X, ‖f X‖ ^ 2 ∂(Measure.pi fun _ : Fin n => μ) ≤
      ‖∫ X, f X ∂(Measure.pi fun _ : Fin n => μ)‖ ^ 2 + ∑ i, variation μ i f := by
  induction n generalizing C with
  | zero =>
    have h1 : ∀ X, f X = f fun i => i.elim0 := fun X => congrArg f (Subsingleton.elim _ _)
    simp only [h1]
    simp
  | succ n ih =>
    have hC0 : 0 ≤ C := by
      obtain ⟨x⟩ : Nonempty E := μ.nonempty_of_neZero
      exact (norm_nonneg _).trans (hC fun _ => x)
    have hfc : Measurable fun z : E × (Fin n → E) => f (Fin.cons z.1 z.2) := hf.comp measurable_cons
    -- the average over the first variable
    set g : (Fin n → E) → ℂ := fun Y => ∫ x, f (Fin.cons x Y) ∂μ with hg
    have hgm : Measurable g :=
      (hfc.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
    have hgC : ∀ Y, ‖g Y‖ ≤ C := fun Y => by
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hC _)).trans ?_
      simp
    have hsec : ∀ Y : Fin n → E, Measurable fun x => f (Fin.cons x Y) := fun Y =>
      hfc.comp (measurable_id.prodMk measurable_const)
    have hsec2 : ∀ x : E, Measurable fun Y : Fin n → E => f (Fin.cons x Y) := fun x =>
      hfc.comp (measurable_const.prodMk measurable_id)
    have hd : ∀ a b : ℂ, ‖a‖ ≤ C → ‖b‖ ≤ C → ‖a - b‖ ≤ 2 * C := fun a b ha hb =>
      (norm_sub_le _ _).trans (by linarith)
    have hsb : ∀ z : ℂ, ‖z‖ ≤ 2 * C → ‖‖z‖ ^ 2‖ ≤ (2 * C) ^ 2 := fun z hz => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    -- total
    have e1 : ∫ X, ‖f X‖ ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
        ∫ Y, ‖g Y‖ ^ 2 ∂(Measure.pi fun _ : Fin n => μ) + variation μ 0 f := by
      rw [integral_pi_succ (hf.norm.pow_const 2).stronglyMeasurable
        (fun X => hsb _ ((hC X).trans (by linarith)))]
      have h1 : ∀ Y : Fin n → E, ∫ x, ‖f (Fin.cons x Y)‖ ^ 2 ∂μ = ‖g Y‖ ^ 2 +
          1 / 2 * ∫ x, ∫ y, ‖f (Fin.cons x Y) - f (Fin.cons y Y)‖ ^ 2 ∂μ ∂μ := fun Y =>
        integral_norm_sq_eq (hsec Y) fun x => hC _
      simp only [h1]
      have hm3 : Measurable fun z : (E × (Fin n → E)) × E =>
          ‖f (Fin.cons z.1.1 z.1.2) - f (Fin.cons z.2 z.1.2)‖ ^ 2 :=
        ((hfc.comp measurable_fst).sub (hfc.comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).norm.pow_const 2
      have hm2 : StronglyMeasurable fun z : E × (Fin n → E) =>
          ∫ y, ‖f (Fin.cons z.1 z.2) - f (Fin.cons y z.2)‖ ^ 2 ∂μ :=
        hm3.stronglyMeasurable.integral_prod_right'
      have hb2 : ∀ z : E × (Fin n → E),
          ‖∫ y, ‖f (Fin.cons z.1 z.2) - f (Fin.cons y z.2)‖ ^ 2 ∂μ‖ ≤ (2 * C) ^ 2 := fun z => by
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y =>
          hsb _ (hd _ _ (hC _) (hC _)))).trans ?_
        simp
      have hi2 : Integrable (fun Y : Fin n → E =>
          ∫ x, ∫ y, ‖f (Fin.cons x Y) - f (Fin.cons y Y)‖ ^ 2 ∂μ ∂μ) (Measure.pi fun _ : Fin n => μ) := by
        refine integrable_of_bdd (hm2.integral_prod_left' (μ := μ)).aestronglyMeasurable
          (C := (2 * C) ^ 2) fun Y => ?_
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hb2 (x, Y))).trans ?_
        simp
      rw [integral_add (integrable_of_bdd (hgm.norm.pow_const 2).aestronglyMeasurable
        fun Y => hsb _ ((hgC Y).trans (by linarith))) (hi2.const_mul _), integral_const_mul, variation]
      congr 2
      have hu : Measurable fun z : (Fin (n + 1) → E) × E => update z.1 0 z.2 :=
        measurable_pi_iff.2 fun i => by
          by_cases hi : i = 0
          · subst hi; simpa using measurable_snd
          · simpa [hi, Function.comp_def] using (measurable_pi_apply i).comp measurable_fst
      rw [integral_pi_succ (C := (2 * C) ^ 2) (StronglyMeasurable.integral_prod_right' (f := fun
        z : (Fin (n + 1) → E) × E => ‖f z.1 - f (update z.1 0 z.2)‖ ^ 2)
        (((hf.comp measurable_fst).sub (hf.comp hu)).norm.pow_const 2).stronglyMeasurable)
        fun X => ?_]
      · simp only [Fin.update_cons_zero]
      · refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y =>
          hsb _ (hd _ _ (hC _) (hC _)))).trans ?_
        simp
    have e2 : ∫ X, f X ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
        ∫ Y, g Y ∂(Measure.pi fun _ : Fin n => μ) := integral_pi_succ hf.stronglyMeasurable hC
    -- averaging over the first variable does not raise the variation with the others
    have e3 : ∀ i : Fin n, variation μ i g ≤ variation μ i.succ f := fun i => by
      have hui : Measurable fun z : (Fin n → E) × E => update z.1 i z.2 :=
        measurable_pi_iff.2 fun j => by
          by_cases hj : j = i
          · subst hj; simpa using measurable_snd
          · simpa [hj, Function.comp_def] using (measurable_pi_apply j).comp measurable_fst
      have hus : Measurable fun z : (Fin (n + 1) → E) × E => update z.1 i.succ z.2 :=
        measurable_pi_iff.2 fun j => by
          by_cases hj : j = i.succ
          · subst hj; simpa using measurable_snd
          · simpa [hj, Function.comp_def] using (measurable_pi_apply j).comp measurable_fst
      rw [variation, variation, integral_pi_succ (C := (2 * C) ^ 2)
        (StronglyMeasurable.integral_prod_right' (f := fun
        z : (Fin (n + 1) → E) × E => ‖f z.1 - f (update z.1 i.succ z.2)‖ ^ 2)
        (((hf.comp measurable_fst).sub (hf.comp hus)).norm.pow_const 2).stronglyMeasurable)
        fun X => ?_]
      swap
      · refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y =>
          hsb _ (hd _ _ (hC _) (hC _)))).trans ?_
        simp
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hcu : ∀ (x : E) (Y : Fin n → E) (y : E),
          update (Fin.cons x Y : Fin (n + 1) → E) i.succ y = Fin.cons x (update Y i y) := fun x Y y =>
        (Fin.cons_update (α := fun _ => E) x Y i y).symm
      simp only [hcu]
      have hm4 : Measurable fun z : ((Fin n → E) × E) × E =>
          f (Fin.cons z.2 z.1.1) - f (Fin.cons z.2 (update z.1.1 i z.1.2)) :=
        (hfc.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).sub
          (hfc.comp (measurable_snd.prodMk (hui.comp measurable_fst)))
      have hbd : ∀ (Y : Fin n → E) (y x : E),
          ‖f (Fin.cons x Y) - f (Fin.cons x (update Y i y))‖ ≤ 2 * C := fun Y y x => hd _ _ (hC _) (hC _)
      -- for fixed other variables
      have h1 : ∀ (Y : Fin n → E) (y : E), ‖g Y - g (update Y i y)‖ ^ 2 ≤
          ∫ x, ‖f (Fin.cons x Y) - f (Fin.cons x (update Y i y))‖ ^ 2 ∂μ := fun Y y => by
        rw [hg]
        simp only
        rw [← integral_sub (integrable_of_bdd (hsec Y).aestronglyMeasurable fun x => hC _)
          (integrable_of_bdd (hsec _).aestronglyMeasurable fun x => hC _)]
        exact norm_integral_sq_le ((hsec Y).sub (hsec _)) (hbd Y y)
      have h2 : ∀ Y : Fin n → E, ∫ y, ‖g Y - g (update Y i y)‖ ^ 2 ∂μ ≤
          ∫ x, ∫ y, ‖f (Fin.cons x Y) - f (Fin.cons x (update Y i y))‖ ^ 2 ∂μ ∂μ := fun Y => by
        rw [integral_integral_swap]
        · refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) ?_ (ae_of_all _ (h1 Y))
          refine integrable_of_bdd (C := (2 * C) ^ 2) ?_ fun y => ?_
          · exact ((hm4.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.comp_measurable
              (measurable_const.prodMk measurable_id : Measurable fun y : E => (Y, y))).aestronglyMeasurable
          · refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hsb _ (hbd Y y x))).trans ?_
            simp
        · refine integrable_of_bdd (C := (2 * C) ^ 2) ?_ fun z => hsb _ (hbd Y z.2 z.1)
          exact ((hm4.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst :
            Measurable fun z : E × E => ((Y, z.2), z.1))).norm.pow_const 2).aestronglyMeasurable
      refine integral_mono_of_nonneg (ae_of_all _ fun Y => integral_nonneg fun y => sq_nonneg _) ?_
        (ae_of_all _ h2)
      have hm5 : Measurable fun z : ((Fin n → E) × E) × E =>
          ‖f (Fin.cons z.1.2 z.1.1) - f (Fin.cons z.1.2 (update z.1.1 i z.2))‖ ^ 2 :=
        ((hfc.comp (measurable_snd.prodMk measurable_fst |>.comp measurable_fst)).sub
          (hfc.comp ((measurable_snd.comp measurable_fst).prodMk
            (hui.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))).norm.pow_const 2
      refine integrable_of_bdd (C := (2 * C) ^ 2)
        (hm5.stronglyMeasurable.integral_prod_right'.integral_prod_right').aestronglyMeasurable
        fun Y => ?_
      refine (norm_integral_le_of_norm_le_const (C := (2 * C) ^ 2) (ae_of_all _ fun x => ?_)).trans
        (by simp)
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => hsb _ (hbd Y y x))).trans (by simp)
    rw [e1, e2, Fin.sum_univ_succ]
    have := ih hgm hgC
    have h5 : ∑ i, variation μ i g ≤ ∑ i : Fin n, variation μ i.succ f := sum_le_sum fun i _ => e3 i
    linarith

end Variance

section AnyLabels

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma measurable_update_pair (i : ι) : Measurable fun z : (ι → E) × E => update z.1 i z.2 :=
  measurable_pi_iff.2 fun j => by
    by_cases hj : j = i
    · subst hj; simpa using measurable_snd
    · simpa [hj, Function.comp_def] using (measurable_pi_apply j).comp measurable_fst

/-- The same for variables with any labels. -/
theorem integral_norm_sq_le_sum' {f : (ι → E) → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ X, ‖f X‖ ≤ C) :
    ∫ X, ‖f X‖ ^ 2 ∂(Measure.pi fun _ : ι => μ) ≤
      ‖∫ X, f X ∂(Measure.pi fun _ : ι => μ)‖ ^ 2 + ∑ i, variation μ i f := by
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  set L := MeasurableEquiv.piCongrLeft (fun _ : ι => E) e with hL
  have hmp : MeasurePreserving L (Measure.pi fun _ : Fin (Fintype.card ι) => μ)
      (Measure.pi fun _ : ι => μ) := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  have hLa : ∀ Y k, L Y (e k) = Y k := fun Y k => by
    rw [hL, MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ : ι => E) e Y k
  have hLu : ∀ Y k y, L (update Y k y) = update (L Y) (e k) y := fun Y k y => by
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [hLa]
    by_cases h : j = k
    · subst h; simp
    · rw [update_of_ne h, update_of_ne (e.injective.ne h), hLa]
  have h := integral_norm_sq_le_sum (μ := μ) (f := fun Y => f (L Y)) (hf.comp L.measurable)
    fun Y => hC _
  have h1 := hmp.integral_comp' (fun X => ‖f X‖ ^ 2)
  have h2 := hmp.integral_comp' f
  rw [h1, h2] at h
  refine h.trans_eq ?_
  rw [← e.sum_comp]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [variation, variation, ← hmp.integral_comp']
  simp only [hLu]

/-- Redrawing one of many independent variables changes no average. -/
theorem measurePreserving_redraw (i : ι) :
    MeasurePreserving (fun z : (ι → E) × E => update z.1 i z.2)
      ((Measure.pi fun _ : ι => μ).prod μ) (Measure.pi fun _ : ι => μ) where
  measurable := measurable_update_pair i
  map_eq := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply (measurable_update_pair i) (MeasurableSet.univ_pi hs)]
    have h1 : (fun z : (ι → E) × E => update z.1 i z.2) ⁻¹' Set.univ.pi s =
        (Set.univ.pi (update s i Set.univ)) ×ˢ s i := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun j => ?_, by simpa using h i⟩
        by_cases hj : j = i
        · subst hj; simp
        · simpa [hj] using h j
      · rintro ⟨h2, h3⟩ j
        by_cases hj : j = i
        · subst hj; simpa using h3
        · simpa [hj] using h2 j
    rw [h1, Measure.prod_prod, Measure.pi_pi, ← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase univ (fun j => μ (s j)) (mem_univ i)]
    simp only [update_self, measure_univ, one_mul]
    rw [mul_comm]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]

/-- An average over all variables, with variable number `i` averaged first. -/
lemma integral_redraw (i : ι) {H : (ι → E) → ℝ} (hH : Integrable H (Measure.pi fun _ : ι => μ)) :
    Integrable (fun X => ∫ x, H (update X i x) ∂μ) (Measure.pi fun _ : ι => μ) ∧
      ∫ X, ∫ x, H (update X i x) ∂μ ∂(Measure.pi fun _ : ι => μ) =
        ∫ X, H X ∂(Measure.pi fun _ : ι => μ) := by
  have hmp := measurePreserving_redraw (μ := μ) i
  have h1 : Integrable (fun z : (ι → E) × E => H (update z.1 i z.2))
      ((Measure.pi fun _ : ι => μ).prod μ) := (hmp.integrable_comp hH.aestronglyMeasurable).2 hH
  refine ⟨h1.integral_prod_left, ?_⟩
  rw [integral_integral h1]
  have h2 := integral_map (μ := (Measure.pi fun _ : ι => μ).prod μ) hmp.measurable.aemeasurable
    (f := H) (by rw [hmp.map_eq]; exact hH.aestronglyMeasurable)
  rw [hmp.map_eq] at h2
  exact h2.symm

/-- **The variance from bounds in each variable.** -/
theorem variance_le_sum {f : (ι → E) → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ X, ‖f X‖ ≤ C)
    {G : ι → (ι → E) → ℝ} (hG : ∀ i, Integrable (G i) (Measure.pi fun _ : ι => μ))
    (h : ∀ i, ∀ᵐ X ∂(Measure.pi fun _ : ι => μ),
      1 / 2 * ∫ x, ∫ y, ‖f (update X i x) - f (update X i y)‖ ^ 2 ∂μ ∂μ ≤ ∫ x, G i (update X i x) ∂μ) :
    ∫ X, ‖f X‖ ^ 2 ∂(Measure.pi fun _ : ι => μ) ≤
      ‖∫ X, f X ∂(Measure.pi fun _ : ι => μ)‖ ^ 2 +
        ∑ i, ∫ X, G i X ∂(Measure.pi fun _ : ι => μ) := by
  refine (integral_norm_sq_le_sum' hf hC).trans (add_le_add_right (sum_le_sum fun i _ => ?_) _)
  have hC0 : ∀ X Y, ‖‖f X - f Y‖ ^ 2‖ ≤ (2 * C) ^ 2 := fun X Y => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hC X, hC Y])) 2
  have hm : Measurable fun z : (ι → E) × E => ‖f z.1 - f (update z.1 i z.2)‖ ^ 2 :=
    ((hf.comp measurable_fst).sub (hf.comp (measurable_update_pair i))).norm.pow_const 2
  have hH : Integrable (fun X => ∫ y, ‖f X - f (update X i y)‖ ^ 2 ∂μ) (Measure.pi fun _ : ι => μ) := by
    refine integrable_of_bdd hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (C := (2 * C) ^ 2) fun X => ?_
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => hC0 _ _)).trans (by simp)
  obtain ⟨h1, h2⟩ := integral_redraw i hH
  obtain ⟨h3, h4⟩ := integral_redraw i (hG i)
  rw [variation, ← h2, ← h4, ← integral_const_mul]
  refine integral_mono_ae (h1.const_mul _) h3 ?_
  filter_upwards [h i] with X hX
  simpa only [update_idem] using hX

end AnyLabels

/-! ## B. A cube -/

section Cube

/-- The uniform distribution on `[0, ℓ]`. -/
noncomputable abbrev lineUnif (ℓ : ℝ) : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc 0 ℓ)

/-- The cube of side `ℓ`. -/
def cube (ℓ : ℝ) : Set (Pos 3) := Set.univ.pi fun _ => Set.Icc 0 ℓ

/-- The uniform distribution of one atom in the cube. -/
noncomputable abbrev cubeUnif (ℓ : ℝ) : Measure (Pos 3) := Measure.pi fun _ : Fin 3 => lineUnif ℓ

variable {ℓ : ℝ}

lemma lineUnif_isProbability (hℓ : 0 < ℓ) : IsProbabilityMeasure (lineUnif ℓ) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by simp [hℓ]) (by simp)

lemma ae_lineUnif : ∀ᵐ x ∂lineUnif ℓ, x ∈ Set.Icc 0 ℓ := by
  refine Measure.ae_smul_measure ?_ _
  exact ae_restrict_mem measurableSet_Icc

lemma integral_lineUnif {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hℓ : 0 < ℓ)
    (g : ℝ → F) : ∫ x, g x ∂lineUnif ℓ = ℓ⁻¹ • ∫ x in (0 : ℝ)..ℓ, g x := by
  rw [lineUnif, ProbabilityTheory.cond, integral_smul_measure, intervalIntegral.integral_of_le hℓ.le,
    integral_Icc_eq_integral_Ioc]
  simp [hℓ.le]

lemma isCompact_cube : IsCompact (cube ℓ) := isCompact_univ_pi fun _ => isCompact_Icc

lemma measurableSet_cube : MeasurableSet (cube ℓ) := isCompact_cube.isClosed.measurableSet

lemma convex_cube : Convex ℝ (cube ℓ) := convex_pi fun _ _ => convex_Icc _ _

lemma cubeUnif_isProbability (hℓ : 0 < ℓ) : IsProbabilityMeasure (cubeUnif ℓ) := by
  have := lineUnif_isProbability hℓ
  infer_instance

/-- On a line, two values of a function differ by at most `ℓ` times the root mean square slope. -/
lemma norm_sub_sq_le_line (hℓ : 0 < ℓ) {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') {x y : ℝ} (hx : x ∈ Set.Icc 0 ℓ) (hy : y ∈ Set.Icc 0 ℓ) :
    ‖f x - f y‖ ^ 2 ≤ ℓ ^ 2 * ∫ z, ‖f' z‖ ^ 2 ∂lineUnif ℓ := by
  have h1 : f x - f y = ∫ z in y..x, f' z :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hf z) (hf'.intervalIntegrable _ _)).symm
  have h2 : ‖f x - f y‖ ≤ ∫ z in (0 : ℝ)..ℓ, ‖f' z‖ := by
    rw [h1, intervalIntegral.integral_of_le hℓ.le]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    refine setIntegral_mono_set ?_ (ae_of_all _ fun z => norm_nonneg _) (Filter.Eventually.of_forall ?_)
    · exact (hf'.norm.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · intro z hz
      rw [Set.mem_uIoc] at hz
      rcases hz with h | h
      · exact ⟨hy.1.trans_lt h.1, h.2.trans hx.2⟩
      · exact ⟨hx.1.trans_lt h.1, h.2.trans hy.2⟩
  -- the square of a mean is at most the mean of the squares
  have h3 : (∫ z in (0 : ℝ)..ℓ, ‖f' z‖) ^ 2 ≤ ℓ * ∫ z in (0 : ℝ)..ℓ, ‖f' z‖ ^ 2 := by
    set c := ℓ⁻¹ * ∫ z in (0 : ℝ)..ℓ, ‖f' z‖ with hc
    have h4 : 0 ≤ ∫ z in (0 : ℝ)..ℓ, (‖f' z‖ - c) ^ 2 :=
      intervalIntegral.integral_nonneg hℓ.le fun z _ => sq_nonneg _
    have i1 : IntervalIntegrable (fun z => ‖f' z‖ ^ 2) volume 0 ℓ :=
      (hf'.norm.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun z => 2 * c * ‖f' z‖) volume 0 ℓ :=
      (hf'.norm.const_mul (2 * c)).intervalIntegrable _ _
    have h5 : ∫ z in (0 : ℝ)..ℓ, (‖f' z‖ - c) ^ 2 =
        (∫ z in (0 : ℝ)..ℓ, ‖f' z‖ ^ 2) - 2 * c * (∫ z in (0 : ℝ)..ℓ, ‖f' z‖) + ℓ * c ^ 2 := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2]
      have : ℓ * c ^ 2 = ∫ _ in (0 : ℝ)..ℓ, c ^ 2 := by simp
      rw [this, ← intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const]
      refine intervalIntegral.integral_congr fun z _ => ?_
      ring
    rw [h5] at h4
    have h6 : ∫ z in (0 : ℝ)..ℓ, ‖f' z‖ = ℓ * c := by rw [hc]; field_simp
    rw [h6] at h4 ⊢
    nlinarith
  rw [integral_lineUnif hℓ, smul_eq_mul]
  calc ‖f x - f y‖ ^ 2 ≤ (∫ z in (0 : ℝ)..ℓ, ‖f' z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ _ := h3
    _ = _ := by field_simp

lemma ae_pi_mem {ι E : Type*} [Fintype ι] [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {A : Set E} (h : ∀ᵐ x ∂μ, x ∈ A) :
    ∀ᵐ X ∂(Measure.pi fun _ : ι => μ), X ∈ Set.univ.pi fun _ : ι => A := by
  have h1 : ∀ i : ι, ∀ᵐ X ∂(Measure.pi fun _ : ι => μ), X i ∈ A := fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : ι => μ) i).ae h
  filter_upwards [ae_all_iff.2 h1] with X hX i _ using hX i

lemma ae_cubeUnif : ∀ᵐ x ∂cubeUnif ℓ, x ∈ cube ℓ := ae_pi_mem ae_lineUnif

lemma integrable_of_continuous_pi {ι E : Type*} [Fintype ι] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace (ι → E)] {μ : Measure E} [IsProbabilityMeasure μ] {A : Set E}
    (hA : IsCompact A) (h : ∀ᵐ x ∂μ, x ∈ A) {g : (ι → E) → ℝ} (hg : Continuous g) :
    Integrable g (Measure.pi fun _ : ι => μ) := by
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : ι => hA).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.measurable.aestronglyMeasurable C ?_
  filter_upwards [ae_pi_mem (ι := ι) h] with X hX using hC X hX

/-- The gap from the kinetic energy of independent variables: a common step for the three coordinates
of an atom and for many atoms. -/
lemma gap_step {ι E : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace (ι → E)] {μ : Measure E} [IsProbabilityMeasure μ] {A : Set E}
    (hA : IsCompact A) (hAm : MeasurableSet A) (hμ : ∀ᵐ x ∂μ, x ∈ A) {f : (ι → E) → ℂ} (hf : Continuous f)
    {G : ι → (ι → E) → ℝ} (hG : ∀ i, Continuous (G i))
    (h : ∀ i X, 1 / 2 * ∫ x, ∫ y, ‖f (update X i x) - f (update X i y)‖ ^ 2 ∂μ ∂μ ≤
      ∫ x, G i (update X i x) ∂μ) :
    ∫ X, ‖f X‖ ^ 2 ∂(Measure.pi fun _ : ι => μ) ≤
      ‖∫ X, f X ∂(Measure.pi fun _ : ι => μ)‖ ^ 2 +
        ∑ i, ∫ X, G i X ∂(Measure.pi fun _ : ι => μ) := by
  have hKm : MeasurableSet (Set.univ.pi fun _ : ι => A) := MeasurableSet.univ_pi fun _ => hAm
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : ι => hA).exists_bound_of_continuousOn hf.continuousOn
  set K : Set (ι → E) := Set.univ.pi fun _ : ι => A
  have hK := ae_pi_mem (ι := ι) hμ
  have hC' : ∀ X, ‖K.indicator f X‖ ≤ max C 0 := fun X => by
    by_cases hX : X ∈ K
    · rw [Set.indicator_of_mem hX]; exact (hC X hX).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hX, norm_zero]; exact le_max_right _ _
  have h1 := variance_le_sum (μ := μ) (hf.measurable.indicator hKm) hC' (G := G)
    (fun i => integrable_of_continuous_pi hA hμ (hG i)) fun i => by
      filter_upwards [hK] with X hX
      refine le_trans (le_of_eq ?_) (h i X)
      have hu : ∀ x ∈ A, update X i x ∈ K := fun x hx j _ => by
        by_cases hj : j = i
        · subst hj; simpa using hx
        · simpa [hj] using hX j (Set.mem_univ j)
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hμ] with x hx
      refine integral_congr_ae ?_
      filter_upwards [hμ] with y hy
      rw [Set.indicator_of_mem (hu x hx), Set.indicator_of_mem (hu y hy)]
  have h2 : ∫ X, ‖K.indicator f X‖ ^ 2 ∂(Measure.pi fun _ : ι => μ) =
      ∫ X, ‖f X‖ ^ 2 ∂(Measure.pi fun _ : ι => μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hK] with X hX
    rw [Set.indicator_of_mem hX]
  have h3 : ∫ X, K.indicator f X ∂(Measure.pi fun _ : ι => μ) =
      ∫ X, f X ∂(Measure.pi fun _ : ι => μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hK] with X hX
    rw [Set.indicator_of_mem hX]
  rwa [h2, h3] at h1

/-- One atom in the cube. -/
lemma cube_gap_one (hℓ : 0 < ℓ) {φ : Pos 3 → ℂ} (hφ : ContDiff ℝ 1 φ) :
    ∫ x, ‖φ x‖ ^ 2 ∂cubeUnif ℓ ≤ ‖∫ x, φ x ∂cubeUnif ℓ‖ ^ 2 +
      ℓ ^ 2 / 2 * ∫ x, gradSq φ x ∂cubeUnif ℓ := by
  have := lineUnif_isProbability hℓ
  have hDc : ∀ a, Continuous (partialD a φ) := fun a =>
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd : ∀ a (X : Pos 3) x, HasDerivAt (fun x => φ (update X a x)) (partialD a φ (update X a x)) x :=
    fun a X x => ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt x (hasDerivAt_update X a x)
  have hG : ∀ a, Continuous fun X => ℓ ^ 2 / 2 * ‖partialD a φ X‖ ^ 2 := fun a => by
    have := hDc a
    fun_prop
  refine (gap_step isCompact_Icc measurableSet_Icc ae_lineUnif hφ.continuous
    (G := fun a X => ℓ ^ 2 / 2 * ‖partialD a φ X‖ ^ 2) hG fun a X => ?_).trans_eq ?_
  · have hcu : Continuous fun x : ℝ => update X a x := continuous_const.update a continuous_id
    set D := ∫ z, ‖partialD a φ (update X a z)‖ ^ 2 ∂lineUnif ℓ
    have h1 : ∀ x ∈ Set.Icc 0 ℓ, ∀ y ∈ Set.Icc 0 ℓ,
        ‖φ (update X a x) - φ (update X a y)‖ ^ 2 ≤ ℓ ^ 2 * D := fun x hx y hy =>
      norm_sub_sq_le_line hℓ (hd a X) ((hDc a).comp hcu) hx hy
    have h2 : ∀ x ∈ Set.Icc 0 ℓ,
        ∫ y, ‖φ (update X a x) - φ (update X a y)‖ ^ 2 ∂lineUnif ℓ ≤ ℓ ^ 2 * D := fun x hx => by
      have := norm_integral_le_of_norm_le_const (μ := lineUnif ℓ)
        (f := fun y => ‖φ (update X a x) - φ (update X a y)‖ ^ 2) (C := ℓ ^ 2 * D) (by
          filter_upwards [ae_lineUnif] with y hy
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact h1 x hx y hy)
      simpa using (le_abs_self _).trans this
    have h3 : ∫ x, ∫ y, ‖φ (update X a x) - φ (update X a y)‖ ^ 2 ∂lineUnif ℓ ∂lineUnif ℓ ≤
        ℓ ^ 2 * D := by
      have := norm_integral_le_of_norm_le_const (μ := lineUnif ℓ)
        (f := fun x => ∫ y, ‖φ (update X a x) - φ (update X a y)‖ ^ 2 ∂lineUnif ℓ) (C := ℓ ^ 2 * D) (by
          filter_upwards [ae_lineUnif] with x hx
          rw [Real.norm_of_nonneg (integral_nonneg fun y => sq_nonneg _)]
          exact h2 x hx)
      simpa using (le_abs_self _).trans this
    rw [integral_const_mul]
    linarith
  · congr 1
    simp only [gradSq]
    rw [integral_finsetSum _ fun a _ => ?_, mul_sum]
    · exact sum_congr rfl fun a _ => integral_const_mul _ _
    · exact integrable_of_continuous_pi isCompact_Icc ae_lineUnif ((hDc a).norm.pow 2)

/-- **The gap of the kinetic energy of `N` atoms in a cube**: `⟨|Ψ|²⟩ ≤ |⟨Ψ⟩|² + (ℓ²/2) ∑ᵢ ⟨|∇ᵢΨ|²⟩`,
with a factor that does not depend on `N`, and with no condition at the walls. -/
theorem box_gap {ι : Type*} [Fintype ι] [DecidableEq ι] (hℓ : 0 < ℓ) {Ψ : (ι → Pos 3) → ℂ}
    (hΨ : ContDiff ℝ 1 Ψ) :
    ∫ X, ‖Ψ X‖ ^ 2 ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤
      ‖∫ X, Ψ X ∂(Measure.pi fun _ : ι => cubeUnif ℓ)‖ ^ 2 +
        ℓ ^ 2 / 2 * ∑ i, ∫ X, gradAt i Ψ X ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := by
  have := cubeUnif_isProbability hℓ
  refine (gap_step isCompact_cube measurableSet_cube ae_cubeUnif hΨ.continuous
    (G := fun i X => ℓ ^ 2 / 2 * gradAt i Ψ X)
    (fun i => (continuous_gradAt hΨ i).const_mul _) fun i X => ?_).trans_eq ?_
  · have hφ : ContDiff ℝ 1 fun x => Ψ (update X i x) := hΨ.comp (contDiff_update 1 X i)
    have h1 := cube_gap_one hℓ hφ
    obtain ⟨C, hC⟩ := (isCompact_cube (ℓ := ℓ)).exists_bound_of_continuousOn hφ.continuous.continuousOn
    -- the variance as a double integral
    set f := (cube ℓ).indicator fun x => Ψ (update X i x) with hf
    have hfC : ∀ x, ‖f x‖ ≤ max C 0 := fun x => by
      by_cases hx : x ∈ cube ℓ
      · rw [hf, Set.indicator_of_mem hx]; exact (hC x hx).trans (le_max_left _ _)
      · rw [hf, Set.indicator_of_notMem hx, norm_zero]; exact le_max_right _ _
    have h2 := integral_norm_sq_eq (μ := cubeUnif ℓ)
      (hφ.continuous.measurable.indicator measurableSet_cube) hfC
    have e1 : ∫ x, ‖f x‖ ^ 2 ∂cubeUnif ℓ = ∫ x, ‖Ψ (update X i x)‖ ^ 2 ∂cubeUnif ℓ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_cubeUnif] with x hx
      rw [hf, Set.indicator_of_mem hx]
    have e2 : ∫ x, f x ∂cubeUnif ℓ = ∫ x, Ψ (update X i x) ∂cubeUnif ℓ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_cubeUnif] with x hx
      rw [hf, Set.indicator_of_mem hx]
    have e3 : ∫ x, ∫ y, ‖f x - f y‖ ^ 2 ∂cubeUnif ℓ ∂cubeUnif ℓ =
        ∫ x, ∫ y, ‖Ψ (update X i x) - Ψ (update X i y)‖ ^ 2 ∂cubeUnif ℓ ∂cubeUnif ℓ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_cubeUnif] with x hx
      refine integral_congr_ae ?_
      filter_upwards [ae_cubeUnif] with y hy
      rw [hf, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    rw [e1, e2, e3] at h2
    have e4 : ∫ x, gradAt i Ψ (update X i x) ∂cubeUnif ℓ =
        ∫ x, gradSq (fun x => Ψ (update X i x)) x ∂cubeUnif ℓ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [gradAt, update_idem, update_self]
    rw [integral_const_mul, e4]
    linarith
  · congr 1
    rw [mul_sum]
    exact sum_congr rfl fun i _ => integral_const_mul _ _

end Cube

end PhyslibColdAtoms.DiluteGas
