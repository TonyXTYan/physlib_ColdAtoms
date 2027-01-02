/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Simulation.FieldSampling
import PhyslibColdAtoms.Condensate.ZeroInterval

/-!
# Tracking a zero by corrections to a measured field

## Overview

A square contains a unique simple zero when a fixed linear correction
contracts the true field iteration and there is room for the first step.
Here even that first step is measured. Reserve two error allowances at the
centre, one for certifying the true first step and one for keeping the
measured iteration inside the square. The measurement errors may be
correlated and the interpolant may be discontinuous across cell boundaries.

The bound after `k` corrections tends to the amplified field uncertainty.
The true zero has a speed bound throughout the time set. No smoothness of
the initial guesses as a function of time is required.

## Key results

* `Patch.trajectory` certifies the continuously moving zero and its sign.
* `Patch.locate_error` bounds the position returned by the measured iteration.
* `Parameters.converges` and `Parameters.attainable` describe the accuracy
  attainable by increasing the number of corrections.
-/

noncomputable section
namespace PhyslibColdAtoms.Simulation.NoisyTracking

open Set Metric ZeroMotion FieldSampling Filter Topology

/-- Common bounds for a family of moving squares. `variation` bounds the
change of the preconditioned field per unit time at fixed position. -/
structure Parameters where
  limits : Limits
  radius : ℝ
  rate : ℝ
  gain : ℝ
  variation : ℝ
  radius_nonneg : 0 ≤ radius
  rate_nonneg : 0 ≤ rate
  strict : rate < 1
  gain_nonneg : 0 ≤ gain
  variation_nonneg : 0 ≤ variation
  room : 2 * (gain * limits.allowance) ≤ (1 - rate) * radius

namespace Parameters

variable (p : Parameters)

/-- Error in one application of the correction. -/
def perturbation : ℝ := p.gain * p.limits.allowance

/-- Limiting error bound for the iteration. -/
def uncertainty : ℝ := p.perturbation / (1-p.rate)

/-- Speed bound for the true zero. -/
def speed : ℝ := p.variation / (1-p.rate)

/-- The reserve in the centre test improves even the initial position
bound from `radius` to `radius - uncertainty`. -/
def error (k : ℕ) : ℝ := p.uncertainty + p.rate^k * (p.radius - 2*p.uncertainty)

theorem perturbation_nonneg : 0 ≤ p.perturbation :=
  mul_nonneg p.gain_nonneg p.limits.allowance_nonneg

theorem denominator : 0 < 1-p.rate := sub_pos.mpr p.strict

theorem uncertainty_nonneg : 0 ≤ p.uncertainty :=
  div_nonneg p.perturbation_nonneg p.denominator.le

theorem speed_nonneg : 0 ≤ p.speed :=
  div_nonneg p.variation_nonneg p.denominator.le

theorem reserve : 2*p.uncertainty ≤ p.radius := by
  rw [uncertainty, ← mul_div_assoc, div_le_iff₀ p.denominator, mul_comm p.radius]
  exact p.room

theorem lower (k : ℕ) : p.uncertainty ≤ p.error k :=
  le_add_of_nonneg_right (mul_nonneg (pow_nonneg p.rate_nonneg k) (sub_nonneg.mpr p.reserve))

theorem error_nonneg (k : ℕ) : 0 ≤ p.error k :=
  p.uncertainty_nonneg.trans (p.lower k)

theorem initial : p.error 0 = p.radius - p.uncertainty := by
  rw [error, pow_zero]
  ring

theorem next (k : ℕ) : p.error (k+1) = p.rate * p.error k + p.perturbation := by
  have h : p.uncertainty * (1-p.rate) = p.perturbation :=
    div_mul_cancel₀ _ p.denominator.ne'
  rw [error, error, pow_succ]
  linarith only [h]

theorem decreasing : Antitone p.error := by
  intro j k h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one p.rate_nonneg p.strict.le h) (sub_nonneg.mpr p.reserve))

/-- Convergence of the error envelope. No convergence of noisy iterates
is assumed or needed. -/
theorem converges : Tendsto p.error atTop (𝓝 p.uncertainty) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one p.rate_nonneg p.strict
  unfold error
  simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := p.uncertainty)).add
    (h.mul_const (p.radius-2*p.uncertainty))

theorem attainable (tol : ℝ) : (∃ k, p.error k < tol) ↔ p.uncertainty < tol := by
  constructor
  · rintro ⟨k, h⟩
    exact (p.lower k).trans_lt h
  · intro h
    exact (p.converges.eventually (gt_mem_nhds h)).exists

end Parameters

/-- A candidate square for one persistent zero. Derivative and time
bounds refer to the true field. `slack` tests only the interpolated field
at the supplied centre. The convex region can be local to this zero. -/
structure Patch (p : Parameters) (f : Field) (g : Grid) (I : Set ℝ) where
  centre : ℝ → Plane
  B : Plane →L[ℝ] Plane
  region : Set Plane
  convex : Convex ℝ region
  cover : ∀ t ∈ I, closedBall (centre t) p.radius ⊆ region
  invertible : jacobian B ≠ 0
  norm : ‖B‖ ≤ p.gain
  diff : ∀ t ∈ I, ∀ x ∈ region, DifferentiableAt ℝ (f t) x
  defect : ∀ t ∈ I, ∀ x ∈ region,
    ‖ContinuousLinearMap.id ℝ Plane - B.comp (fderiv ℝ (f t) x)‖ ≤ p.rate
  time : ∀ s ∈ I, ∀ t ∈ I, ∀ x ∈ region, ‖B (f s x - f t x)‖ ≤ p.variation * dist s t
  readings : ∀ t ∈ I, ∀ x ∈ closedBall (centre t) p.radius, g.Covers p.limits f t x
  slack : ∀ t ∈ I, ‖B (g.field t (centre t))‖ + 2*p.perturbation ≤ (1-p.rate)*p.radius

namespace Patch

variable {p : Parameters} {f : Field} {g : Grid} {I : Set ℝ} (a : Patch p f g I)
  {t : ℝ} {x : Plane}

theorem discrepancy (ht : t ∈ I) (hx : x ∈ closedBall (a.centre t) p.radius) :
    dist (a.B (g.field t x)) (a.B (f t x)) ≤ p.perturbation := by
  rw [dist_eq_norm, ← map_sub]
  refine (a.B.le_opNorm _).trans (mul_le_mul a.norm ?_ (norm_nonneg _) p.gain_nonneg)
  rw [← dist_eq_norm]
  exact Grid.error (a.readings t ht x hx)

theorem residual (ht : t ∈ I) :
    ‖a.B (f t (a.centre t))‖ + p.perturbation ≤ (1-p.rate)*p.radius := by
  have h := a.discrepancy ht (mem_closedBall_self p.radius_nonneg)
  have d := abs_norm_sub_norm_le (a.B (g.field t (a.centre t))) (a.B (f t (a.centre t)))
  rw [dist_eq_norm] at h
  linarith only [neg_le_abs _ |>.trans (d.trans h), a.slack t ht]

theorem enclosure (ht : t ∈ I) : Enclosure (f t) a.B (a.centre t) p.radius p.rate :=
  ⟨p.radius_nonneg, p.rate_nonneg, p.strict, a.invertible,
   (le_add_of_nonneg_right p.perturbation_nonneg).trans (a.residual ht),
   fun x hx => a.diff t ht x (a.cover t ht hx),
   fun x hx => a.defect t ht x (a.cover t ht hx)⟩

private theorem exists_path :
    ∃ z : ℝ → Plane, Trajectory f a.centre a.B p.radius I z ∧
      ∀ s ∈ I, ∀ t ∈ I, dist (z s) (z t) ≤ p.speed * dist s t :=
  interval_path (fun _ ht => a.enclosure ht) a.convex a.cover a.diff a.defect
    p.variation_nonneg a.time

/-- Used to state correctness. The algorithm has no access to this path. -/
def path : ℝ → Plane := Classical.choose a.exists_path

theorem trajectory : Trajectory f a.centre a.B p.radius I a.path :=
  (Classical.choose_spec a.exists_path).1

theorem motion : ∀ s ∈ I, ∀ t ∈ I, dist (a.path s) (a.path t) ≤ p.speed * dist s t :=
  (Classical.choose_spec a.exists_path).2

/-- The orientation of the correction matrix gives the true sign. -/
theorem sign (ht : t ∈ I) :
    0 < jacobian a.B ↔ 0 < jacobian (fderiv ℝ (f t) (a.path t)) := by
  rcases mul_pos_iff.mp (a.trajectory.orientation t ht) with h | h
  · exact iff_of_true h.1 h.2
  · exact iff_of_false (not_lt.mpr h.1.le) (not_lt.mpr h.2.le)

theorem step_error (ht : t ∈ I) (hx : x ∈ closedBall (a.centre t) p.radius) :
    dist (improve (g.field t) a.B x) (improve (f t) a.B x) ≤ p.perturbation := by
  simpa only [improve, dist_sub_left] using a.discrepancy ht hx

theorem stays (ht : t ∈ I) : MapsTo (improve (g.field t) a.B)
    (closedBall (a.centre t) p.radius) (closedBall (a.centre t) p.radius) := by
  intro w hw
  apply mem_closedBall.mpr
  refine (dist_triangle _ (improve (f t) a.B w) _).trans
    (add_le_add (a.step_error ht hw) (dist_triangle _ (improve (f t) a.B (a.centre t)) _)
      |>.trans ?_)
  have h := ((a.enclosure ht).contracts hw (mem_closedBall_self p.radius_nonneg)).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) p.rate_nonneg)
  have step : dist (improve (f t) a.B (a.centre t)) (a.centre t) = ‖a.B (f t (a.centre t))‖ :=
    by simp [improve]
  linarith only [h, step, a.residual ht]

/-- Perform exactly `k` corrections, each from the same measured field. -/
def locate (k : ℕ) (t : ℝ) : Plane :=
  (improve (g.field t) a.B)^[k] (a.centre t)

theorem inside (ht : t ∈ I) (k : ℕ) : a.locate k t ∈ closedBall (a.centre t) p.radius :=
  (a.stays ht).iterate k (mem_closedBall_self p.radius_nonneg)

theorem locate_error (ht : t ∈ I) (k : ℕ) : dist (a.locate k t) (a.path t) ≤ p.error k := by
  have hz := a.trajectory.inside t ht
  have zero := a.trajectory.zero t ht
  have e := a.enclosure ht
  induction k with
  | zero =>
    refine (e.error (mem_closedBall_self p.radius_nonneg) hz zero).trans ?_
    rw [p.initial, Parameters.uncertainty, div_le_iff₀ p.denominator, sub_mul,
      div_mul_cancel₀ _ p.denominator.ne']
    linarith only [a.residual ht]
  | succ k ih =>
    have h := e.contracts (a.inside ht k) hz
    rw [show improve (f t) a.B (a.path t) = a.path t from e.fixed.mpr zero] at h
    rw [show a.locate (k+1) t = improve (g.field t) a.B (a.locate k t) from
      Function.iterate_succ_apply' _ _ _, p.next]
    refine (dist_triangle _ (improve (f t) a.B (a.locate k t)) _).trans ?_
    rw [add_comm (p.rate * p.error k)]
    exact add_le_add (a.step_error ht (a.inside ht k))
      (h.trans (mul_le_mul_of_nonneg_left ih p.rate_nonneg))

end Patch

/-! ### A moving zero with biased readings -/

private def centred (x : ℝ) : Span :=
  ⟨x-1,x+1,by linarith,1/2,by norm_num⟩

private theorem centred_point (x : ℝ) : (centred x).point = x := by
  dsimp [Span.point, centred]
  ring

private def biasedGrid : Grid where
  read t x := x - (t-1,0)
  box t x := ⟨centred x.1, centred x.2, centred t⟩

private theorem bias (t : ℝ) (x : Plane) : biasedGrid.field t x = x - (t-1,0) := by
  ext <;> simp [Grid.field, biasedGrid, Box.interpolate, Span.blend, Span.edge, centred] <;> ring

private def sample : Parameters where
  limits := ⟨2,2,2,0,0,0,1,le_rfl,le_rfl,le_rfl,zero_le_one⟩
  radius := 3
  rate := 0
  gain := 1
  variation := 1
  radius_nonneg := by norm_num
  rate_nonneg := le_rfl
  strict := zero_lt_one
  gain_nonneg := zero_le_one
  variation_nonneg := zero_le_one
  room := by norm_num [Limits.allowance]

private theorem linear (a : Span) (m c : ℝ) : a.Smooth (fun u => m*u+c) 0 := by
  intro x _
  refine ⟨by fun_prop, ?_⟩
  have h : deriv (fun u : ℝ => m*u+c) = fun _ => m := by
    ext u
    simp
  simp [iteratedDeriv_succ, h]

/-- The uncertainty term can persist forever. Take a zero moving at
unit speed and translate every reading by one unit. Interpolate from
eight distinct corners at each evaluation. After the first correction
the position error is exactly one, however many further steps are taken. -/
theorem persistent_bias :
    ∃ (p : Parameters) (g : Grid) (a : Patch p (fun t x => x - (t,0)) g univ),
      p.speed = 1 ∧ p.uncertainty = 1 ∧
      ∀ (t : ℝ) (k : ℕ), dist (a.locate (k+1) t) (a.path t) = p.error (k+1) := by
  let f : Field := fun t x => x - (t,0)
  let B := ContinuousLinearMap.id ℝ Plane
  have hd (t : ℝ) (x : Plane) : HasFDerivAt (f t) B x := (hasFDerivAt_id x).sub_const (t,0)
  have cov (t : ℝ) (x : Plane) : biasedGrid.Covers sample.limits f t x := by
    refine ⟨centred_point _, by simp [biasedGrid, centred_point], ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [biasedGrid,centred,sample]; linarith
    · dsimp [biasedGrid,centred,sample]; linarith
    · dsimp [biasedGrid,centred,sample]; linarith
    · intro i j
      constructor
      · simpa [biasedGrid, f, sample, sub_eq_add_neg] using linear (centred x.1) 1 (-(centred t).edge i)
      · simpa [biasedGrid, f, sample] using linear (centred x.1) 0 ((centred x.2).edge j)
    · intro i
      constructor
      · simpa [biasedGrid, f, sample] using linear (centred x.2) 0 ((centred x.1).point - (centred t).edge i)
      · simpa [biasedGrid, f, sample] using linear (centred x.2) 1 0
    · constructor
      · simpa [biasedGrid, f, sample, sub_eq_add_neg, add_comm] using linear (centred t) (-1) (centred x.1).point
      · simpa [biasedGrid, f, sample] using linear (centred t) 0 (centred x.2).point
    · intro i j l
      simp [biasedGrid, f, sample, Prod.dist_eq, Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith
  have ht (s t : ℝ) (x : Plane) : ‖B (f s x - f t x)‖ ≤ sample.variation * dist s t := by
    simp [f, B, sample, Prod.norm_def, dist_eq_norm, abs_sub_comm s t]
  have slack (t : ℝ) : ‖B (biasedGrid.field t (t-2,0))‖ + 2*sample.perturbation ≤
      (1-sample.rate)*sample.radius := by
    rw [bias]
    norm_num [B, Prod.norm_def, Parameters.perturbation, sample, Limits.allowance,
      show t-2-(t-1) = -1 by ring]
  let a : Patch sample f biasedGrid univ :=
    ⟨fun t => (t-2,0), B, univ, convex_univ, fun _ _ => subset_univ _,
     by simp [B,jacobian], by simp [B,sample], fun t _ x _ => (hd t x).differentiableAt,
     fun t _ x _ => by rw [(hd t x).fderiv]; simp [B,sample],
     fun s _ t _ x _ => ht s t x, fun t _ x _ => cov t x, fun t _ => slack t⟩
  refine ⟨sample,biasedGrid,a,by norm_num [Parameters.speed,sample],
    by norm_num [Parameters.uncertainty, Parameters.perturbation, sample, Limits.allowance], ?_⟩
  intro t k
  have hz : a.path t = (t,0) := sub_eq_zero.mp (a.trajectory.zero t (mem_univ t))
  have hc : a.locate (k+1) t = (t-1,0) := by
    rw [Patch.locate, Function.iterate_succ_apply', improve, bias]
    change _ - (_ - ((t-1,0) : Plane)) = _
    exact sub_sub_cancel _ _
  rw [hz,hc]
  norm_num [Prod.dist_eq, Real.dist_eq, Parameters.error, Parameters.uncertainty,
    Parameters.perturbation, sample, Limits.allowance]

end PhyslibColdAtoms.Simulation.NoisyTracking
