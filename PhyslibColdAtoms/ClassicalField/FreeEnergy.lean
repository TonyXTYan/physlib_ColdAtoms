/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import PhyslibColdAtoms.ClassicalField.FokkerPlanck

/-!
# The free energy never rises

## Overview

Let `p = h e^{-U}/Z` be a solution of the Fokker-Planck equation of `FokkerPlanck.lean` with
`Γₖ = Dₖ/kT`. The free energy `F = ⟨K⟩ - TS` exceeds its thermal value by `kT ∫ h log h e^{-U}/Z`.

## Key results

* `hasDerivAt_convex` : `d/dt ∫ φ(h) e^{-U} = -∑ₖ Dₖ ∫ φ''(h) (Xₖh)² e^{-U}` for any smooth `φ`. The motion
  `X₀` without damping drops out.
* `mass_conserved` : `φ(h) = h`, the total probability.
* `hasDerivAt_entropy`, `entropy_antitone` : `φ(h) = h log h`, the free energy.
* `eq_one_of_entropy_stationary` : it is at rest only in the thermal state, if the directions with noise
  span the space of states.
* `hasDerivAt_chiSq` : `φ(h) = (h - 1)²`, used for the rate in `Gap.lean`.
* `freeEnergy_eq` : the link to `⟨K⟩ - TS`.
* `klDiv_kernel_le` : the same for a simulation. Any random step, with any time step, that keeps the
  thermal state brings every distribution closer to it or leaves the distance as it is. No smoothness
  is assumed.

## What is assumed

`IsSolution`: `h` is twice continuously differentiable in `c`, solves the equation at every point, and
`h` and its first two derivatives grow at most like a power of `‖c‖`, near each time with the same
constants. That such a solution exists for given initial data is not proved in general; for modes
without interactions `OneMode.lean` gives it explicitly. For the free energy, `h > 0` and `log h` and its
derivative also grow at most like a power.
-/

namespace PhyslibColdAtoms.ClassicalField

open MeasureTheory Real Finset Filter Topology ProbabilityTheory InformationTheory
open scoped ContDiff

variable {E κ : Type*} [NormedAddCommGroup E]

/-! ## A. Bounds near a time -/

section LocBound

variable {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- `f s` grows at most like a power of `‖x‖`, with the same constants for all `s` near `t`. -/
def LocBound (t : ℝ) (f : ℝ → E → F) : Prop :=
  ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ s in 𝓝 t, ∀ x, ‖f s x‖ ≤ C * (1 + ‖x‖) ^ k

variable {t : ℝ}

theorem LocBound.at {f : ℝ → E → F} (h : LocBound t f) : PolyBound (f t) := by
  obtain ⟨k, C, -, h⟩ := h
  exact ⟨k, C, h.self_of_nhds⟩

theorem PolyBound.loc {f : E → F} (h : PolyBound f) : LocBound t fun _ => f := by
  obtain ⟨k, C, hC, h⟩ := h.exists_nonneg
  exact ⟨k, C, hC, Eventually.of_forall fun _ => h⟩

theorem LocBound.of_le {f : ℝ → E → F} {g : ℝ → E → G} (hg : LocBound t g)
    (h : ∀ᶠ s in 𝓝 t, ∀ x, ‖f s x‖ ≤ ‖g s x‖) : LocBound t f := by
  obtain ⟨k, C, hC, hg⟩ := hg
  exact ⟨k, C, hC, by filter_upwards [h, hg] with s h1 h2 x using (h1 x).trans (h2 x)⟩

theorem LocBound.mul {f g : ℝ → E → ℝ} (hf : LocBound t f) (hg : LocBound t g) :
    LocBound t fun s x => f s x * g s x := by
  obtain ⟨k, C, hC, hf⟩ := hf
  obtain ⟨l, D, hD, hg⟩ := hg
  refine ⟨k + l, C * D, by positivity, ?_⟩
  filter_upwards [hf, hg] with s h1 h2 x
  calc ‖f s x * g s x‖ = ‖f s x‖ * ‖g s x‖ := norm_mul _ _
    _ ≤ (C * (1 + ‖x‖) ^ k) * (D * (1 + ‖x‖) ^ l) :=
        mul_le_mul (h1 x) (h2 x) (norm_nonneg _) (by positivity)
    _ = C * D * (1 + ‖x‖) ^ (k + l) := by rw [pow_add]; ring

theorem LocBound.norm {f : ℝ → E → F} (hf : LocBound t f) : LocBound t fun s x => ‖f s x‖ :=
  hf.of_le (Eventually.of_forall fun s x => by rw [norm_norm])

theorem LocBound.add {f g : ℝ → E → F} (hf : LocBound t f) (hg : LocBound t g) :
    LocBound t fun s x => f s x + g s x := by
  obtain ⟨k, C, hC, hf⟩ := hf
  obtain ⟨l, D, hD, hg⟩ := hg
  refine ⟨k + l, C + D, by positivity, ?_⟩
  filter_upwards [hf, hg] with s h1 h2 x
  have h3 := one_le_growth x k
  have h4 := one_le_growth x l
  refine (norm_add_le _ _).trans ?_
  rw [pow_add, add_mul]
  refine add_le_add ((h1 x).trans ?_) ((h2 x).trans ?_)
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) h4) hC
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h3) hD

theorem LocBound.sum {ι : Type*} {f : ι → ℝ → E → F} (s : Finset ι) (hf : ∀ i ∈ s, LocBound t (f i)) :
    LocBound t fun r x => ∑ i ∈ s, f i r x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, Eventually.of_forall fun s x => by simp⟩
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

end LocBound

/-! ## B. Second derivatives along a field -/

variable [NormedSpace ℝ E]

section Second

variable {X : E → E} {h : E → ℝ}

theorem contDiff_along (hX : X.HasTemperateGrowth) (hh : ContDiff ℝ 2 h) : ContDiff ℝ 1 (along X h) :=
  (hh.fderiv_right (m := 1) (by norm_num)).clm_apply (hX.1.of_le (by simp))

theorem norm_along_le (x : E) : ‖along X h x‖ ≤ ‖fderiv ℝ h x‖ * ‖X x‖ :=
  (fderiv ℝ h x).le_opNorm _

theorem norm_fderiv_along_le (hX : X.HasTemperateGrowth) (hh : ContDiff ℝ 2 h) (x : E) :
    ‖fderiv ℝ (along X h) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ h) x‖ * ‖X x‖ + ‖fderiv ℝ h x‖ * ‖fderiv ℝ X x‖ := by
  have h1 := ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have h2 := (differentiable_of_temperate hX x).hasFDerivAt
  have h3 : HasFDerivAt (along X h) _ x := h1.clm_apply h2
  rw [h3.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  refine (norm_add_le _ _).trans ?_
  have h4 : ‖fderiv ℝ h x (fderiv ℝ X x v)‖ ≤ ‖fderiv ℝ h x‖ * (‖fderiv ℝ X x‖ * ‖v‖) :=
    ((fderiv ℝ h x).le_opNorm _).trans (by gcongr; exact (fderiv ℝ X x).le_opNorm v)
  have h5 : ‖fderiv ℝ (fderiv ℝ h) x v (X x)‖ ≤ ‖fderiv ℝ (fderiv ℝ h) x‖ * ‖v‖ * ‖X x‖ :=
    (fderiv ℝ (fderiv ℝ h) x).le_opNorm₂ v (X x)
  nlinarith [h4, h5]

theorem polyBound_fderiv_along (hX : X.HasTemperateGrowth) (hh : ContDiff ℝ 2 h)
    (h1 : PolyBound (fderiv ℝ h)) (h2 : PolyBound (fderiv ℝ (fderiv ℝ h))) :
    PolyBound (fderiv ℝ (along X h)) := by
  refine ((h2.norm.mul (polyBound_of_temperate hX).norm).add
    (h1.norm.mul (polyBound_fderiv hX).norm)).of_le fun x => ?_
  exact (norm_fderiv_along_le hX hh x).trans (le_abs_self _)

end Second

variable [Fintype κ] {M : Dynamics κ E} {U : E → ℝ}

/-- `h` solves `∂ₜh = relax h` for `t > 0`, is twice continuously differentiable, and is bounded with
its first two derivatives by a power of `‖x‖`, near each time with the same constants. -/
structure IsSolution (M : Dynamics κ E) (U : E → ℝ) (h : ℝ → E → ℝ) : Prop where
  smooth : ∀ t, 0 < t → ContDiff ℝ 2 (h t)
  eqn : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => h s x) (M.relax U (h t) x) t
  bound : ∀ t, 0 < t → LocBound t h
  bound₁ : ∀ t, 0 < t → LocBound t fun s => fderiv ℝ (h s)
  bound₂ : ∀ t, 0 < t → LocBound t fun s => fderiv ℝ (fderiv ℝ (h s))

/-- The right-hand side of the equation is bounded in the same way. -/
theorem IsSolution.bound_relax (hM : M.Regular U) (hU : U.HasTemperateGrowth) {h : ℝ → E → ℝ}
    (hh : IsSolution M U h) {t : ℝ} (ht : 0 < t) : LocBound t fun s => M.relax U (h s) := by
  have pos : ∀ᶠ s in 𝓝 t, 0 < s := lt_mem_nhds ht
  have b1 := (hh.bound₁ t ht).norm
  have b2 := (hh.bound₂ t ht).norm
  have a1 : ∀ X : E → E, X.HasTemperateGrowth → LocBound t fun s => along X (h s) := fun X hX =>
    (b1.mul (polyBound_of_temperate hX).loc.norm).of_le (Eventually.of_forall fun s x =>
      (norm_along_le x).trans (le_abs_self _))
  have a2 : ∀ X : E → E, X.HasTemperateGrowth → LocBound t fun s => along X (along X (h s)) :=
    fun X hX => by
      refine (((b2.mul (polyBound_of_temperate hX).loc.norm).add
        (b1.mul (polyBound_fderiv hX).loc.norm)).mul (polyBound_of_temperate hX).loc.norm).of_le ?_
      filter_upwards [pos] with s hs x
      refine (norm_along_le x).trans (le_trans ?_ (le_abs_self _))
      exact mul_le_mul_of_nonneg_right (norm_fderiv_along_le hX (hh.smooth s hs) x) (norm_nonneg _)
  have hn : LocBound t fun s x => -along M.stream (h s) x :=
    (a1 _ hM.stream_growth).of_le (Eventually.of_forall fun s x => by rw [norm_neg])
  refine hn.add (LocBound.sum _ fun k _ => ?_)
  have hm : LocBound t fun s x => -(along (M.dir k) U x * along (M.dir k) (h s) x) :=
    ((polyBound_of_temperate (temperate_along (hM.dir_growth k) hU)).loc.mul
      (a1 _ (hM.dir_growth k))).of_le (Eventually.of_forall fun s x => by rw [norm_neg])
  simpa only [sub_eq_add_neg] using
    (polyBound_const (M.noise k)).loc.mul ((a2 _ (hM.dir_growth k)).add hm)

section Integrals

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

omit [Fintype κ] in
/-- The motion without damping does not change averages of functions of the energy density. -/
theorem integral_stream (hU : Confined U) (hM : M.Regular U) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hf0 : PolyBound f) (hf1 : PolyBound (fderiv ℝ f)) :
    ∫ x, along M.stream f x * exp (-U x) ∂μ = 0 := by
  have h := integral_along (μ := μ) hU hM.stream_growth hf hf0 hf1
  simpa only [hM.stream_div, hM.stream_energy, mul_zero, add_zero, sub_zero] using h

/-- `∫ φ'(h) relax(h) e^{-U} = -∑ₖ Dₖ ∫ φ''(h) (Xₖh)² e^{-U}`. -/
theorem integral_relax (hU : Confined U) (hM : M.Regular U) {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    (h1 : PolyBound (fderiv ℝ h)) (h2 : PolyBound (fderiv ℝ (fderiv ℝ h)))
    {φ φ' φ'' : ℝ → ℝ} {J : Set ℝ} (d1 : ∀ y ∈ J, HasDerivAt φ (φ' y) y)
    (d2 : ∀ y ∈ J, HasDerivAt φ' (φ'' y) y) (hc : ContinuousOn φ'' J) (hJ : ∀ x, h x ∈ J)
    (b0 : PolyBound fun x => φ (h x)) (b1 : PolyBound fun x => φ' (h x))
    (b2 : PolyBound fun x => φ'' (h x) • fderiv ℝ h x) :
    ∫ x, φ' (h x) * M.relax U h x * exp (-U x) ∂μ =
      -∑ k, M.noise k * ∫ x, φ'' (h x) * along (M.dir k) h x ^ 2 * exp (-U x) ∂μ := by
  have hhd := hh.differentiable two_ne_zero
  have hdc := hh.continuous_fderiv two_ne_zero
  have e1 : ∀ x, HasFDerivAt (fun x => φ (h x)) (φ' (h x) • fderiv ℝ h x) x := fun x =>
    (d1 _ (hJ x)).comp_hasFDerivAt x (hhd x).hasFDerivAt
  have e2 : ∀ x, HasFDerivAt (fun x => φ' (h x)) (φ'' (h x) • fderiv ℝ h x) x := fun x =>
    (d2 _ (hJ x)).comp_hasFDerivAt x (hhd x).hasFDerivAt
  have hφ'c : Continuous fun x => φ' (h x) :=
    continuous_iff_continuousAt.2 fun x => (e2 x).continuousAt
  have hφ''c : Continuous fun x => φ'' (h x) := hc.comp_continuous hh.continuous hJ
  have s1 : ContDiff ℝ 1 fun x => φ (h x) := contDiff_one_iff_hasFDerivAt.2 ⟨_, hφ'c.smul hdc, e1⟩
  have s2 : ContDiff ℝ 1 fun x => φ' (h x) := contDiff_one_iff_hasFDerivAt.2 ⟨_, hφ''c.smul hdc, e2⟩
  have p1 : PolyBound (fderiv ℝ fun x => φ (h x)) := by
    rw [show (fderiv ℝ fun x => φ (h x)) = _ from funext fun x => (e1 x).fderiv]; exact b1.smul h1
  have p2 : PolyBound (fderiv ℝ fun x => φ' (h x)) := by
    rw [show (fderiv ℝ fun x => φ' (h x)) = _ from funext fun x => (e2 x).fderiv]; exact b2
  have a1 : ∀ X x, along X (fun x => φ (h x)) x = φ' (h x) * along X h x := fun X x => by
    rw [along, (e1 x).fderiv]; rfl
  have a2 : ∀ X x, along X (fun x => φ' (h x)) x = φ'' (h x) * along X h x := fun X x => by
    rw [along, (e2 x).fderiv]; rfl
  have hstream := integral_stream (μ := μ) hU hM s1 b0 p1
  simp only [a1] at hstream
  have hUt := hU.growth
  have cA := fun k => (contDiff_along (hM.dir_growth k) hh)
  have pA := fun k => polyBound_along (polyBound_of_temperate (hM.dir_growth k)) h1
  have pA' := fun k => polyBound_fderiv_along (hM.dir_growth k) hh h1 h2
  have tU := fun k => temperate_along (hM.dir_growth k) hUt
  have key : ∀ k, Integrable (fun x => φ' (h x) * (along (M.dir k) (along (M.dir k) h) x -
        along (M.dir k) U x * along (M.dir k) h x) * exp (-U x)) μ ∧
      ∫ x, φ' (h x) * (along (M.dir k) (along (M.dir k) h) x -
        along (M.dir k) U x * along (M.dir k) h x) * exp (-U x) ∂μ =
        -∫ x, φ'' (h x) * along (M.dir k) h x ^ 2 * exp (-U x) ∂μ := fun k => by
    have hXc := (differentiable_of_temperate (hM.dir_growth k)).continuous
    constructor
    · refine hU.integrable_mul (hφ'c.mul (((cA k).continuous_fderiv one_ne_zero |>.clm_apply hXc).sub
        ((differentiable_of_temperate (tU k)).continuous.mul (cA k).continuous))) ?_
      exact b1.mul ((polyBound_along (polyBound_of_temperate (hM.dir_growth k)) (pA' k)).sub
        ((polyBound_of_temperate (tU k)).mul (pA k)))
    · have hp := integral_along_mul (μ := μ) hU (hM.dir_growth k) (hM.dir_div k) s2 b1 p2 (cA k)
        (pA k) (pA' k)
      rw [eq_comm, neg_eq_iff_eq_neg]
      calc ∫ x, φ'' (h x) * along (M.dir k) h x ^ 2 * exp (-U x) ∂μ
          = ∫ x, along (M.dir k) (fun x => φ' (h x)) x * along (M.dir k) h x * exp (-U x) ∂μ :=
            integral_congr_ae (Eventually.of_forall fun x => by simp only [a2]; ring)
        _ = _ := hp
        _ = _ := by
            exact congrArg Neg.neg
              (integral_congr_ae (Eventually.of_forall fun x => by simp only; ring))
  have iS : Integrable (fun x => φ' (h x) * along M.stream h x * exp (-U x)) μ :=
    hU.integrable_mul (hφ'c.mul (hdc.clm_apply
      (differentiable_of_temperate hM.stream_growth).continuous))
      (b1.mul (polyBound_along (polyBound_of_temperate hM.stream_growth) h1))
  have e : ∀ x, φ' (h x) * M.relax U h x * exp (-U x) = -(φ' (h x) * along M.stream h x * exp (-U x)) +
      ∑ k, M.noise k * (φ' (h x) * (along (M.dir k) (along (M.dir k) h) x -
        along (M.dir k) U x * along (M.dir k) h x) * exp (-U x)) := fun x => by
    rw [Dynamics.relax, mul_add, add_mul, mul_sum, sum_mul]
    congr 1
    · ring
    · exact sum_congr rfl fun k _ => by ring
  simp only [e]
  have iK := fun k => (key k).1.const_mul (M.noise k)
  have iS' : Integrable (fun x => -(φ' (h x) * along M.stream h x * exp (-U x))) μ := iS.neg
  rw [integral_add iS' (integrable_finsetSum _ fun k _ => iK k), integral_neg, hstream, neg_zero,
    zero_add, integral_finsetSum _ fun k _ => iK k, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by rw [integral_const_mul, (key k).2, mul_neg]

/-- **Decay of `∫ φ(h) e^{-U}`**: the rate is `-∑ₖ Dₖ ∫ φ''(h) (Xₖh)² e^{-U}`, so it never grows for
convex `φ`. -/
theorem hasDerivAt_convex (hU : Confined U) (hM : M.Regular U) {h : ℝ → E → ℝ}
    (hh : IsSolution M U h) {t : ℝ} (ht : 0 < t) {φ φ' φ'' : ℝ → ℝ} {J : Set ℝ}
    (d1 : ∀ y ∈ J, HasDerivAt φ (φ' y) y) (d2 : ∀ y ∈ J, HasDerivAt φ' (φ'' y) y)
    (hc : ContinuousOn φ'' J) (hJ : ∀ᶠ s in 𝓝 t, ∀ x, h s x ∈ J)
    (b0 : LocBound t fun s x => φ (h s x)) (b1 : LocBound t fun s x => φ' (h s x))
    (b2 : PolyBound fun x => φ'' (h t x) • fderiv ℝ (h t) x) :
    HasDerivAt (fun s => ∫ x, φ (h s x) * exp (-U x) ∂μ)
      (-∑ k, M.noise k * ∫ x, φ'' (h t x) * along (M.dir k) (h t) x ^ 2 * exp (-U x) ∂μ) t := by
  have hUc := hU.differentiable.continuous
  obtain ⟨k, C, hC, hb⟩ := b1.mul (hh.bound_relax hM hU.growth ht)
  have hφc : ∀ s, 0 < s → (∀ x, h s x ∈ J) → Continuous fun x => φ (h s x) := fun s hs hs' =>
    continuous_iff_continuousAt.2 fun x =>
      (d1 _ (hs' x)).continuousAt.comp (hh.smooth s hs).continuous.continuousAt
  have hev := (hb.and hJ).and (lt_mem_nhds ht)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hJt := hJ.self_of_nhds
  have hB : Integrable (fun x : E => C * (1 + ‖x‖) ^ k * exp (-U x)) μ :=
    hU.integrable_mul (by fun_prop) ⟨k, C, fun x => by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hC, Real.norm_of_nonneg (by positivity)]⟩
  have hcont' : Continuous fun x => φ' (h t x) := continuous_iff_continuousAt.2 fun x =>
      (d2 _ (hJt x)).continuousAt.comp (hh.smooth t ht).continuous.continuousAt
  have hrel : AEStronglyMeasurable (fun x => φ' (h t x) * M.relax U (h t) x * exp (-U x)) μ := by
    have h2 := hh.smooth t ht
    have hX := fun k => (differentiable_of_temperate (hM.dir_growth k)).continuous
    have hX0 := (differentiable_of_temperate hM.stream_growth).continuous
    have hd := h2.continuous_fderiv two_ne_zero
    have hA := fun k => (contDiff_along (hM.dir_growth k) h2)
    have hUA := fun k => (differentiable_of_temperate
      (temperate_along (hM.dir_growth k) hU.growth)).continuous
    refine Continuous.aestronglyMeasurable ((hcont'.mul ?_).mul hUc.neg.rexp)
    refine (hd.clm_apply hX0).neg.add (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)
    exact ((hA k).continuous_fderiv one_ne_zero |>.clm_apply (hX k)).sub
      ((hUA k).mul (hA k).continuous)
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s x => φ (h s x) * exp (-U x))
    (F' := fun s x => φ' (h s x) * M.relax U (h s) x * exp (-U x)) (x₀ := t)
    (Metric.ball_mem_nhds t hr)
    (by
      filter_upwards [Metric.ball_mem_nhds t hr] with s hs
      exact ((hφc s (hball s hs).2 (hball s hs).1.2).mul hUc.neg.rexp).aestronglyMeasurable)
    (hU.integrable_mul (hφc t ht hJt) b0.at) hrel
    (Eventually.of_forall fun x s hs => by
      rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_right ((hball s hs).1.1 x) (exp_pos _).le) hB
    (Eventually.of_forall fun x s hs =>
      ((d1 _ ((hball s hs).1.2 x)).comp s (hh.eqn s (hball s hs).2 x)).mul_const _)).2
  rwa [integral_relax hU hM (hh.smooth t ht) (hh.bound₁ t ht).at (hh.bound₂ t ht).at d1 d2 hc hJt
    b0.at b1.at b2] at main

/-- **The total probability is conserved.** -/
theorem mass_conserved (hU : Confined U) (hM : M.Regular U) {h : ℝ → E → ℝ} (hh : IsSolution M U h)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ x, h s x * exp (-U x) ∂μ = ∫ x, h t x * exp (-U x) ∂μ := by
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s => ∫ x, h s x * exp (-U x) ∂μ) 0 t := fun t ht => by
    have := hasDerivAt_convex (μ := μ) hU hM hh ht (φ := id) (φ' := fun _ => 1) (φ'' := fun _ => 0)
      (J := Set.univ) (fun y _ => hasDerivAt_id y) (fun y _ => hasDerivAt_const y 1)
      continuousOn_const (by simp) (hh.bound t ht) (polyBound_const (1 : ℝ)).loc
      (by simpa using polyBound_const (E := E) (0 : E →L[ℝ] ℝ))
    simpa using this
  exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [fderivWithin_of_isOpen isOpen_Ioi ht]
      ext; simp [(hd t ht).deriv]) hs ht

/-- **Distance to the thermal state**, `∫ (h - 1)² e^{-U}`: it falls at the rate
`2 ∑ₖ Dₖ ∫ (Xₖh)² e^{-U}`. -/
theorem hasDerivAt_chiSq (hU : Confined U) (hM : M.Regular U) {h : ℝ → E → ℝ}
    (hh : IsSolution M U h) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, (h s x - 1) ^ 2 * exp (-U x) ∂μ)
      (-(2 * ∑ k, M.noise k * ∫ x, along (M.dir k) (h t) x ^ 2 * exp (-U x) ∂μ)) t := by
  have b : LocBound t fun s x => h s x - 1 := by
    simpa only [sub_eq_add_neg] using (hh.bound t ht).add (polyBound_const (-1 : ℝ)).loc
  have := hasDerivAt_convex (μ := μ) hU hM hh ht (φ := fun y => (y - 1) ^ 2) (φ' := fun y => 2 * (y - 1))
    (φ'' := fun _ => 2) (J := Set.univ)
    (fun y _ => by simpa using ((hasDerivAt_id' y).sub_const 1).fun_pow 2)
    (fun y _ => by simpa using ((hasDerivAt_id' y).sub_const 1).const_mul 2)
    continuousOn_const (by simp) (by simpa only [pow_two] using b.mul b)
    ((polyBound_const (2 : ℝ)).loc.mul b) ((polyBound_const (2 : ℝ)).smul (hh.bound₁ t ht).at)
  convert this using 2
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_assoc, integral_const_mul]
  ring

/-! ## C. The free energy -/

/-- What is needed of `h` for the free energy: `h > 0`, and `log h` and its derivative grow at most like
a power. -/
structure IsPositive (h : ℝ → E → ℝ) : Prop where
  pos : ∀ t, 0 < t → ∀ x, 0 < h t x
  bound_log : ∀ t, 0 < t → LocBound t fun s x => log (h s x)
  bound_log₁ : ∀ t, 0 < t → PolyBound fun x => (h t x)⁻¹ • fderiv ℝ (h t) x

/-- **The free energy falls** at the rate `kT ∑ₖ Dₖ ∫ (Xₖh)²/h e^{-U}`. -/
theorem hasDerivAt_entropy (hU : Confined U) (hM : M.Regular U) {h : ℝ → E → ℝ}
    (hh : IsSolution M U h) (hp : IsPositive h) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, h s x * log (h s x) * exp (-U x) ∂μ)
      (-∑ k, M.noise k * ∫ x, (h t x)⁻¹ * along (M.dir k) (h t) x ^ 2 * exp (-U x) ∂μ) t :=
  hasDerivAt_convex hU hM hh ht (φ := fun y => y * log y) (φ' := fun y => log y + 1)
    (φ'' := fun y => y⁻¹) (J := Set.Ioi 0) (fun y hy => hasDerivAt_mul_log (ne_of_gt hy))
    (fun y hy => (hasDerivAt_log (ne_of_gt hy)).add_const 1)
    (continuousOn_inv₀.mono fun y hy => ne_of_gt hy)
    (by filter_upwards [lt_mem_nhds ht] with s hs x using hp.pos s hs x)
    ((hh.bound t ht).mul (hp.bound_log t ht))
    ((hp.bound_log t ht).add (polyBound_const (1 : ℝ)).loc) (hp.bound_log₁ t ht)

/-- **The free energy never rises** along a solution. -/
theorem entropy_antitone (hU : Confined U) (hM : M.Regular U) (hD : ∀ k, 0 ≤ M.noise k)
    {h : ℝ → E → ℝ} (hh : IsSolution M U h) (hp : IsPositive h) :
    AntitoneOn (fun s => ∫ x, h s x * log (h s x) * exp (-U x) ∂μ) (Set.Ioi 0) := by
  have hd := fun t (ht : 0 < t) => hasDerivAt_entropy (μ := μ) hU hM hh hp ht
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [(hd t (interior_subset ht)).deriv, neg_nonpos]
  refine sum_nonneg fun k _ => mul_nonneg (hD k) (integral_nonneg fun x => ?_)
  have := hp.pos t (interior_subset ht) x
  positivity

/-- The directions with noise reach every state. -/
def Dynamics.Spanning (M : Dynamics κ E) : Prop :=
  ∀ x, Submodule.span ℝ {v | ∃ k, 0 < M.noise k ∧ v = M.dir k x} = ⊤

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
omit [Fintype κ] in
theorem Dynamics.Spanning.const (hs : M.Spanning) {f : E → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ k, 0 < M.noise k → ∀ x, along (M.dir k) f x = 0) (x y : E) : f x = f y := by
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) hf (fun x => ?_) x y
  have h1 : Submodule.span ℝ {v | ∃ k, 0 < M.noise k ∧ v = M.dir k x} ≤
      LinearMap.ker (fderiv ℝ f x : E →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    rintro v ⟨k, hk, rfl⟩
    exact h k hk x
  rw [hs x] at h1
  ext v
  exact h1 (Submodule.mem_top (x := v))

/-- **Only the thermal state is at rest**: if the free energy stops falling at one time, then `h = 1`
there. -/
theorem eq_one_of_entropy_stationary (hU : Confined U) (hM : M.Regular U) (hD : ∀ k, 0 ≤ M.noise k)
    (hs : M.Spanning) {h : ℝ → E → ℝ} (hh : IsSolution M U h) (hp : IsPositive h) {t : ℝ} (ht : 0 < t)
    (hm : ∫ x, h t x * exp (-U x) ∂μ = partition μ U)
    (h0 : deriv (fun s => ∫ x, h s x * log (h s x) * exp (-U x) ∂μ) t = 0) (x : E) : h t x = 1 := by
  rw [(hasDerivAt_entropy hU hM hh hp ht).deriv, neg_eq_zero] at h0
  have hsm := hh.smooth t ht
  have hpos := hp.pos t ht
  have hn : ∀ k x, 0 ≤ (h t x)⁻¹ * along (M.dir k) (h t) x ^ 2 := fun k x => by
    have := hpos x; positivity
  have hk : ∀ k, 0 < M.noise k → ∀ x, along (M.dir k) (h t) x = 0 := fun k hk x => by
    have h1 := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hD k)
      (integral_nonneg fun x => mul_nonneg (hn k x) (exp_pos _).le)).1 h0 k (mem_univ k)
    have h2 := (mul_eq_zero.1 h1).resolve_left hk.ne'
    have hX := hM.dir_growth k
    have cA := (contDiff_along hX hsm).continuous
    have bA := polyBound_along (polyBound_of_temperate hX) (hh.bound₁ t ht).at
    have h3 := hU.eq_zero_of_integral (μ := μ)
      ((hsm.continuous.inv₀ fun x => (hpos x).ne').mul (cA.pow 2)) ?_ (hn k) h2 x
    · exact pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 h3).resolve_left (inv_ne_zero (hpos x).ne'))
    · refine ((polyBound_along (polyBound_of_temperate hX) (f := h t) (X := M.dir k)
        (hh.bound₁ t ht).at).mul ((hp.bound_log₁ t ht).clm_apply (polyBound_of_temperate hX))).of_le
          fun x => le_of_eq (congrArg _ ?_)
      simp only [smul_apply, smul_eq_mul, along, Pi.mul_apply, Pi.pow_apply,
        Pi.inv_apply]
      ring
  have hc := hs.const (hsm.differentiable two_ne_zero) hk
  have h1 : ∫ y, h t y * exp (-U y) ∂μ = h t x * partition μ U := by
    rw [partition, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [hc y x])
  rw [h1] at hm
  exact mul_right_cancel₀ (hU.partition_pos (μ := μ)).ne' (by rw [hm, one_mul])

/-- **Free energy and `h`**: for `p = h e^{-U}/Z` with total probability one, in units of `kT`,
`⟨U⟩ - S/k = ∫ h log h e^{-U}/Z - log Z`. So the first term on the right is the excess over the thermal
value `-log Z`. -/
theorem freeEnergy_eq (hU : Confined U) {h : E → ℝ} (hc : Continuous h) (hpos : ∀ x, 0 < h x)
    (b0 : PolyBound h) (b1 : PolyBound fun x => log (h x))
    (hm : ∫ x, h x * exp (-U x) ∂μ = partition μ U) :
    let p := fun x => h x * exp (-U x) / partition μ U
    ∫ x, p x * U x ∂μ + ∫ x, p x * log (p x) ∂μ =
      (∫ x, h x * log (h x) * exp (-U x) ∂μ) / partition μ U - log (partition μ U) := by
  intro p
  have hZ := hU.partition_pos (μ := μ)
  have hUc := hU.differentiable.continuous
  have hlc : Continuous fun x => log (h x) := hc.log fun x => (hpos x).ne'
  have i1 : Integrable (fun x => p x * U x) μ :=
    ((hU.integrable_mul (μ := μ) (f := fun x => h x * U x) (hc.mul hUc) (b0.mul (polyBound_of_temperate hU.growth))).div_const
      (partition μ U)).congr (Eventually.of_forall fun x => by simp only [p]; ring)
  have i2 : Integrable (fun x => h x * log (h x) * exp (-U x)) μ :=
    hU.integrable_mul (hc.mul hlc) (b0.mul b1)
  have i3 : Integrable (fun x => h x * exp (-U x)) μ := hU.integrable_mul hc b0
  have e : ∀ x, p x * log (p x) = h x * log (h x) * exp (-U x) / partition μ U -
      log (partition μ U) / partition μ U * (h x * exp (-U x)) - p x * U x := fun x => by
    have : log (p x) = log (h x) - U x - log (partition μ U) := by
      simp only [p]
      rw [log_div (mul_pos (hpos x) (exp_pos _)).ne' hZ.ne', log_mul (hpos x).ne' (exp_pos _).ne',
        log_exp]
      ring
    rw [this]; simp only [p]; ring
  simp only [e]
  have i4 : Integrable (fun x => h x * log (h x) * exp (-U x) / partition μ U -
      log (partition μ U) / partition μ U * (h x * exp (-U x))) μ :=
    (i2.div_const _).sub (i3.const_mul _)
  rw [integral_sub i4 i1,
    integral_sub (i2.div_const _) (i3.const_mul _), integral_div, integral_const_mul, hm,
    div_mul_cancel₀ _ hZ.ne']
  ring

end Integrals

/-! ## D. Steps of a simulation -/

/-- **Any step that keeps the thermal state brings a distribution closer to it**, or leaves the distance
(relative entropy) as it is. The step may be any random map, exact or approximate, with any time step. -/
theorem klDiv_kernel_le {S : Type*} [MeasurableSpace S] {ρ ν : Measure S} [IsFiniteMeasure ρ]
    [IsFiniteMeasure ν] (step : Kernel S S) [IsMarkovKernel step] (hρ : step ∘ₘ ρ = ρ) :
    klDiv (step ∘ₘ ν) ρ ≤ klDiv ν ρ := by
  conv_lhs => rw [← hρ]
  exact klDiv_comp_right_le ν ρ step

/-- The same for a whole run of steps, which may differ from each other. -/
theorem klDiv_run_antitone {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsFiniteMeasure ρ]
    (step : ℕ → Kernel S S) [∀ n, IsMarkovKernel (step n)] (hρ : ∀ n, step n ∘ₘ ρ = ρ)
    (ν : ℕ → Measure S) [∀ n, IsFiniteMeasure (ν n)] (hν : ∀ n, ν (n + 1) = step n ∘ₘ ν n) :
    Antitone fun n => klDiv (ν n) ρ :=
  antitone_nat_of_succ_le fun n => by rw [hν n]; exact klDiv_kernel_le (step n) (hρ n)

end PhyslibColdAtoms.ClassicalField
