/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Contracting
import PhyslibColdAtoms.ClassicalField.PhaseSpace

/-!
# Motion without divergence keeps volumes (Liouville's theorem)

## Overview

Let `X` be a continuously differentiable vector field on a finite-dimensional space, with `div X = 0`, and
let some quantity `ρ` with bounded sublevel sets be conserved along `X`. For the classical field `ρ` is the
number of atoms. Then every initial state has exactly one solution of `dx/dt = X(x)`, for all times, and
the motion keeps the volume of every set of states.

## Key results

* `IsFlow` : `Φ t x` is the state at time `t` that started from `x`.
* `exists_flow_of_compact` : a field that vanishes far out has a flow.
* `measurePreserving_of_compact` : without divergence, that flow keeps volumes.
* `exists_flow` : both for a field with a conserved quantity as above.

## The proof

For a short time `h` the flow differs from `x + hX(x)` by `O(h²)`, and the volume factor of `x + hX(x)` is
`det(1 + hX'(x)) = 1 + h div X + o(h)`. So the integral of any Lipschitz function changes by `o(h)`, and `n`
steps of length `t/n` change it by `n o(1/n) → 0`. This needs no derivative of the flow with respect to its
initial point, for which Mathlib has no theorem yet.
-/

namespace PhyslibColdAtoms.ClassicalField

open MeasureTheory Real Filter Topology Metric Module Set
open scoped ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Φ t x` solves `dx/dt = X(x)` and starts from `x`. -/
structure IsFlow (X : E → E) (Φ : ℝ → E → E) : Prop where
  zero : ∀ x, Φ 0 x = x
  deriv : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t

variable {X : E → E} {Φ : ℝ → E → E} {K : ℝ≥0}

/-! ## A. Uniqueness -/

theorem IsFlow.eq (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) {α : ℝ → E}
    (hα : ∀ t, HasDerivAt α (X (α t)) t) (t : ℝ) : α t = Φ t (α 0) := by
  have h := ODE_solution_unique_univ (v := fun _ => X) (s := fun _ => univ) (K := K) (t₀ := 0)
    (fun _ => hX.lipschitzOnWith) (fun t => ⟨hα t, mem_univ _⟩)
    (fun t => ⟨hΦ.deriv (α 0) t, mem_univ _⟩) (hΦ.zero _).symm
  exact congrFun h t

/-- Moving for `s` and then for `t` is moving for `s + t`. -/
theorem IsFlow.add (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (s t : ℝ) (x : E) :
    Φ (s + t) x = Φ t (Φ s x) := by
  have hd : ∀ t, HasDerivAt (fun t => Φ (s + t) x) (X (Φ (s + t) x)) t := fun t => by
    have h := (hΦ.deriv x (s + t)).scomp t ((hasDerivAt_id' t).const_add s)
    rw [one_smul] at h
    exact h
  have h := hΦ.eq hX hd t
  simpa using h

/-- The motion backwards in time. -/
theorem IsFlow.neg (hΦ : IsFlow X Φ) : IsFlow (fun x => -X x) fun t => Φ (-t) where
  zero x := by simp [hΦ.zero]
  deriv x t := by
    have h := (hΦ.deriv x (-t)).scomp t (hasDerivAt_neg t)
    rw [neg_smul, one_smul] at h
    exact h

/-- A state where the field vanishes stays there. -/
theorem IsFlow.fixed (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) {x : E} (hx : X x = 0) (t : ℝ) :
    Φ t x = x := by
  have h := hΦ.eq hX (α := fun _ => x) (fun t => by rw [hx]; exact hasDerivAt_const t x) t
  exact h.symm

/-- Two states move apart at most exponentially. -/
theorem IsFlow.lipschitz (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    ‖Φ t x - Φ t y‖ ≤ ‖x - y‖ * exp (K * t) := by
  have c := fun x => (fun t _ => (hΦ.deriv x t).continuousAt.continuousWithinAt :
    ContinuousOn (fun t => Φ t x) (Icc 0 t))
  have h := dist_le_of_trajectories_ODE (v := fun _ => X) (δ := ‖x - y‖) (a := 0) (b := t)
    (fun _ => hX) (c x) (fun t _ => (hΦ.deriv x t).hasDerivWithinAt) (c y)
    (fun t _ => (hΦ.deriv y t).hasDerivWithinAt)
    (by rw [hΦ.zero, hΦ.zero, dist_eq_norm]) t ⟨ht, le_rfl⟩
  simpa [dist_eq_norm] using h

/-! ## B. Existence for a field that vanishes far out -/

theorem exists_flow_of_bounded [CompleteSpace E] (hX : LipschitzWith K X) {L : ℝ≥0}
    (hL : ∀ x, ‖X x‖ ≤ L) : ∃ Φ, IsFlow X Φ := by
  have loc : ∀ (x : E) (n : ℕ), ∃ α : ℝ → E, α 0 = x ∧
      ∀ t ∈ Ioo (-(n + 1 : ℝ)) (n + 1), HasDerivAt α (X (α t)) t := fun x n => by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hp : IsPicardLindelof (fun _ => X) (tmin := -(n + 1 : ℝ)) (tmax := n + 1)
        ⟨0, by constructor <;> linarith⟩ x (L * (n + 1)) 0 L K :=
      .of_time_independent (fun x _ => hL x) hX.lipschitzOnWith (by simp)
    obtain ⟨α, h0, h⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, h0, fun t ht => (h t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α h0 h using loc
  have agree : ∀ x (m n : ℕ), m ≤ n → ∀ t ∈ Ioo (-(m + 1 : ℝ)) (m + 1), α x m t = α x n t := by
    intro x m n hmn t ht
    have hc : (m : ℝ) ≤ n := by exact_mod_cast hmn
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => X) (s := fun _ => univ) (K := K) (t₀ := 0)
      (a := -(m + 1 : ℝ)) (b := m + 1) (fun _ _ => hX.lipschitzOnWith)
      (by have : (0 : ℝ) ≤ m := m.cast_nonneg
          constructor <;> linarith) (fun s hs => ⟨h x m s hs, mem_univ _⟩)
      (fun s hs => ⟨h x n s ⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ _⟩)
      (by rw [h0, h0]) ht
  refine ⟨fun t x => α x ⌈|t|⌉₊ t, fun x => by simp [h0], fun x t => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈|t|⌉₊ + 1 := ⟨_, rfl⟩
  have hN' : (N : ℝ) = ⌈|t|⌉₊ + 1 := by rw [hN]; push_cast; rfl
  have mem : ∀ s : ℝ, s ∈ Ioo (-((⌈|s|⌉₊ : ℝ) + 1)) (⌈|s|⌉₊ + 1) := fun s => by
    have := Nat.le_ceil |s|
    constructor <;> linarith [neg_abs_le s, le_abs_self s]
  have near : ∀ᶠ s in 𝓝 t, α x ⌈|s|⌉₊ s = α x N s := by
    have h1 : ∀ᶠ s : ℝ in 𝓝 t, |s| < (N : ℝ) := by
      refine (continuous_abs.tendsto t).eventually (gt_mem_nhds ?_)
      have := Nat.le_ceil |t|
      linarith
    filter_upwards [h1] with s hs
    exact agree x _ _ (Nat.ceil_le.2 hs.le) s (mem s)
  have ht : t ∈ Ioo (-((N : ℝ) + 1)) (N + 1) := by
    have := mem t
    rw [hN']
    constructor <;> linarith [this.1, this.2]
  have hd := (h x N t ht).congr_of_eventuallyEq near
  rwa [← near.self_of_nhds] at hd

/-- A continuously differentiable field that vanishes far out has a flow. -/
theorem exists_flow_of_compact [FiniteDimensional ℝ E] (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) : (∃ K, LipschitzWith K X) ∧ ∃ Φ, IsFlow X Φ := by
  obtain ⟨K, hK⟩ := hX.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hX.continuous
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact ⟨⟨K, hK⟩, exists_flow_of_bounded hK (L := C.toNNReal) fun x =>
    (hC x).trans (le_coe_toNNReal C)⟩

/-! ## C. The volume factor of a short step -/

section Det

variable [FiniteDimensional ℝ E]

theorem contDiff_det : ContDiff ℝ 1 fun A : E →L[ℝ] E => A.det := by
  classical
  let b := finBasis ℝ E
  have e : ∀ A : E →L[ℝ] E, A.det = ∑ σ : Equiv.Perm (Fin (finrank ℝ E)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, LinearMap.toContinuousLinearMap (b.coord (σ i)) (A (b i)) :=
    fun A => by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply']
      simp [LinearMap.toMatrix_apply]
  simp only [e]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact (ContinuousLinearMap.contDiff _).comp (contDiff_id.clm_apply contDiff_const)

theorem hasDerivAt_det (A : E →L[ℝ] E) : HasDerivAt (fun r : ℝ => (1 + r • A).det)
    (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)) 0 := by
  classical
  let b := finBasis ℝ E
  set M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) with hM
  have e : ∀ r : ℝ, (1 + r • A).det = 1 + M.trace * r +
      (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).divX.divX.eval r * r ^ 2 :=
    fun r => by
      rw [← Matrix.det_one_add_smul, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hM,
        ← map_smul, ← LinearMap.toMatrix_one b, ← map_add]
      rfl
  simp only [e]
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  set q := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).divX.divX
  have h := (((hasDerivAt_id' (0 : ℝ)).const_mul M.trace).const_add 1).add
    ((q.hasDerivAt 0).mul ((hasDerivAt_id' (0 : ℝ)).fun_pow 2))
  refine h.congr_deriv ?_
  simp [hM]

/-- `|det(1 + hA) - 1| ≤ εh` for small `h`, uniformly for bounded `A` with trace zero. -/
theorem det_near_one (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ h : ℝ, 0 ≤ h → h ≤ δ →
    ∀ A : E →L[ℝ] E, ‖A‖ ≤ C → LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) = 0 →
      |(1 + h • A).det - 1| ≤ ε * h := by
  have hd := (contDiff_det (E := E)).differentiable one_ne_zero 1
  have ht : ∀ A : E →L[ℝ] E, fderiv ℝ (fun A : E →L[ℝ] E => A.det) 1 A =
      LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) := fun A => by
    have h1 : HasDerivAt (fun r : ℝ => 1 + r • A) A 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add 1
    have h2 : HasFDerivAt (fun A : E →L[ℝ] E => A.det) (fderiv ℝ (fun A : E →L[ℝ] E => A.det) 1)
        (1 + (0 : ℝ) • A) := by simpa using hd.hasFDerivAt
    have h3 : HasDerivAt (fun r : ℝ => (1 + r • A).det)
        (fderiv ℝ (fun A : E →L[ℝ] E => A.det) 1 A) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun A : E →L[ℝ] E => A.det) (f := fun r : ℝ => 1 + r • A) 0 h2 h1
    exact h3.unique (hasDerivAt_det A)
  have hC : 0 < |C| + 1 := by positivity
  have ho := hd.hasFDerivAt.isLittleO.def (div_pos hε hC)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 ho
  refine ⟨r / (2 * (|C| + 1)), by positivity, fun h h0 h1 A hA htr => ?_⟩
  have hn : ‖h • A‖ ≤ h * (|C| + 1) := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hA.trans (by linarith [le_abs_self C])) h0
  have h2 : h * (|C| + 1) < r := by
    calc h * (|C| + 1) ≤ r / (2 * (|C| + 1)) * (|C| + 1) := by gcongr
      _ = r / 2 := by field_simp
      _ < r := by linarith
  have hone : (1 : E →L[ℝ] E).det = 1 := by
    rw [ContinuousLinearMap.det]; exact LinearMap.det_id
  have h3 := hb (y := 1 + h • A) (by rw [dist_eq_norm, add_sub_cancel_left]; exact hn.trans_lt h2)
  rw [add_sub_cancel_left, map_smul, ht, htr, smul_zero, sub_zero, hone,
    Real.norm_eq_abs] at h3
  calc _ ≤ ε / (|C| + 1) * ‖h • A‖ := h3
    _ ≤ ε / (|C| + 1) * (h * (|C| + 1)) := by gcongr
    _ = ε * h := by field_simp

end Det

/-! ## D. Volumes -/

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a short time the flow is close to `x + hX(x)`. -/
theorem IsFlow.near (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) {L : ℝ} (hL : ∀ x, ‖X x‖ ≤ L) {h : ℝ}
    (h0 : 0 ≤ h) (x : E) : ‖Φ h x - (x + h • X x)‖ ≤ K * L * h * h := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x)
  have h1 : ∀ s ∈ Icc 0 h, ‖Φ s x - x‖ ≤ L * h := fun s hs => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => Φ t x)
      (fun t _ => (hΦ.deriv x t).hasDerivWithinAt) (fun t _ => hL _) s hs
    rw [hΦ.zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hs.2 hL0)
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := h) (C := K * (L * h))
    (f := fun t => Φ t x - t • X x) (f' := fun t => X (Φ t x) - X x)
    (fun t _ => by
      have h3 := (hΦ.deriv x t).fun_sub ((hasDerivAt_id' t).smul_const (X x))
      rw [one_smul] at h3
      exact h3.hasDerivWithinAt)
    (fun t ht => (hX.norm_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left (h1 t ⟨ht.1, ht.2.le⟩) K.2)) h ⟨h0, le_rfl⟩
  simp only [hΦ.zero, zero_smul, sub_zero] at h2
  calc ‖Φ h x - (x + h • X x)‖ = ‖Φ h x - h • X x - x‖ := by congr 1; abel
    _ ≤ K * (L * h) * h := h2
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- A short step `x + hX(x)` is one-to-one and reaches every state. -/
theorem step_bijective (hX : LipschitzWith K X) {h : ℝ} (h0 : 0 ≤ h) (h1 : h * K ≤ 1 / 2) :
    Function.Bijective fun x => x + h • X x := by
  have hl : ∀ y : E, ContractingWith (1 / 2) fun x => y - h • X x := fun y => by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_smul,
      Real.norm_of_nonneg h0]
    have := hX.norm_sub_le b a
    calc h * ‖X b - X a‖ ≤ h * (K * ‖b - a‖) := by gcongr
      _ = h * K * ‖a - b‖ := by rw [norm_sub_rev]; ring
      _ ≤ _ := by push_cast; gcongr
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  constructor
  · intro a b hab
    simp only at hab
    exact (hl (a + h • X a)).fixedPoint_unique' (by simp [Function.IsFixedPt])
      (by simp [Function.IsFixedPt, hab])
  · intro y
    refine ⟨(hl y).fixedPoint _, ?_⟩
    have := (hl y).fixedPoint_isFixedPt
    rw [Function.IsFixedPt] at this
    simp only
    nth_rewrite 1 [← this]
    abel

/-- **One short step** changes the integral of a Lipschitz function by at most `εh`. -/
theorem IsFlow.short_step (hΦ : IsFlow X Φ) (hX : ContDiff ℝ 1 X) (hK : LipschitzWith K X)
    (hdiv : ∀ x, divergence X x = 0) {R : ℝ} (hsupp : tsupport X ⊆ closedBall 0 R) (Λ m : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ h : ℝ, 0 ≤ h → h ≤ δ → ∀ g : E → ℝ, (∀ x y, |g x - g y| ≤ Λ * ‖x - y‖) →
      (∀ x, |g x| ≤ m) → (∀ x, x ∉ closedBall 0 R → g x = 0) →
        |∫ x, g (Φ h x) ∂μ - ∫ x, g x ∂μ| ≤ ε * h := by
  have hc : HasCompactSupport X := (isCompact_closedBall 0 R).of_isClosed_subset
    (isClosed_tsupport X) hsupp
  obtain ⟨L, hL⟩ := hc.exists_bound_of_continuous hX.continuous
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set B := closedBall (0 : E) R
  have hB : MeasurableSet B := measurableSet_closedBall
  have hBf : μ B ≠ ⊤ := measure_closedBall_lt_top.ne
  set V := μ.real B with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  -- choose the step
  obtain ⟨δ₁, hδ₁, hdet⟩ := det_near_one (E := E) K (ε := ε / (2 * (|m| * V + 1))) (by positivity)
  set c := |Λ| * (K * L) * V + 1 with hcdef
  have hc0 : 0 < c := by positivity
  refine ⟨min δ₁ (min (ε / (2 * c)) (1 / (2 * (K + 1)))), by positivity, fun h h0 hh g hg hm hg0 => ?_⟩
  have hh1 : h ≤ δ₁ := hh.trans (min_le_left _ _)
  have hh2 : h ≤ ε / (2 * c) := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh3 : h * K ≤ 1 / 2 := by
    have h1 : h ≤ 1 / (2 * (K + 1)) := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc h * K ≤ 1 / (2 * (K + 1)) * (K + 1) := by gcongr; linarith
      _ = 1 / 2 := by field_simp
  let G : E → E := fun x => x + h • X x
  have hout : ∀ x, x ∉ B → X x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
  have gc : Continuous g := by
    refine (LipschitzWith.of_dist_le_mul (K := |Λ|.toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg _)]
    exact (hg x y).trans (by gcongr; exact le_abs_self Λ)
  have Φc : Continuous (Φ h) := by
    refine (LipschitzWith.of_dist_le_mul (K := (exp (K * h)).toNNReal) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (exp_pos _).le, mul_comm]
    exact hΦ.lipschitz hK h0 x y
  have Gc : Continuous G := continuous_id.add (hX.continuous.const_smul h)
  have csupp : ∀ f : E → ℝ, Continuous f → (∀ x, x ∉ B → f x = 0) → Integrable f μ := fun f hf hf0 =>
    hf.integrable_of_hasCompactSupport (.intro (isCompact_closedBall 0 R) hf0)
  have i1 : Integrable (fun x => g (Φ h x)) μ := csupp _ (gc.comp Φc) fun x hx => by
    rw [hΦ.fixed hK (hout x hx), hg0 x hx]
  have i2 : Integrable (fun x => g (G x)) μ := csupp _ (gc.comp Gc) fun x hx => by
    simp only [G, hout x hx, smul_zero, add_zero, hg0 x hx]
  -- first the difference between the flow and the step
  have bound : ∀ f : E → ℝ, ∀ C, (∀ x, x ∉ B → f x = 0) → (∀ x, |f x| ≤ C) →
      |∫ x, f x ∂μ| ≤ C * V := fun f C hf0 hC => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0]
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := B) (f := f) (C := C) hBf.lt_top
      fun x _ => by rw [Real.norm_eq_abs]; exact hC x
    rwa [Real.norm_eq_abs] at h1
  have e1 : |∫ x, g (Φ h x) ∂μ - ∫ x, g (G x) ∂μ| ≤ |Λ| * (K * L * h * h) * V := by
    rw [← integral_sub i1 i2]
    refine bound _ _ (fun x hx => ?_) fun x => ?_
    · simp only [G, hout x hx, smul_zero, add_zero, hΦ.fixed hK (hout x hx), sub_self]
    · refine (hg _ _).trans ?_
      calc Λ * ‖Φ h x - G x‖ ≤ |Λ| * ‖Φ h x - G x‖ := by gcongr; exact le_abs_self Λ
        _ ≤ |Λ| * (K * L * h * h) := by gcongr; exact hΦ.near hK hL h0 x
  -- then the volume factor of the step
  have hXd := hX.differentiable one_ne_zero
  have hG' : ∀ x, HasFDerivAt G (1 + h • fderiv ℝ X x) x := fun x =>
    (hasFDerivAt_id x).add ((hXd x).hasFDerivAt.const_smul h)
  have hbij := step_bijective hK h0 hh3
  have hcv : ∫ x, g x ∂μ = ∫ x, |(1 + h • fderiv ℝ X x).det| * g (G x) ∂μ := by
    have := integral_image_eq_integral_abs_det_fderiv_smul μ MeasurableSet.univ
      (fun x _ => (hG' x).hasFDerivWithinAt) hbij.1.injOn g
    rwa [image_univ, hbij.2.range_eq, setIntegral_univ, setIntegral_univ] at this
  have hdc : Continuous fun x => |(1 + h • fderiv ℝ X x).det| :=
    (ContinuousLinearMap.continuous_det.comp
      (continuous_const.add ((hX.continuous_fderiv one_ne_zero).const_smul h))).abs
  have hn : ∀ x, ‖fderiv ℝ X x‖ ≤ K := fun x => norm_fderiv_le_of_lipschitz ℝ hK
  have e2 : |∫ x, g (G x) ∂μ - ∫ x, g x ∂μ| ≤ ε / (2 * (|m| * V + 1)) * h * |m| * V := by
    have i3 : Integrable (fun x => |(1 + h • fderiv ℝ X x).det| * g (G x)) μ :=
      csupp _ (hdc.mul (gc.comp Gc)) fun x hx => by
        simp only [G, hout x hx, smul_zero, add_zero, hg0 x hx, mul_zero]
    rw [hcv, ← integral_sub i2 i3]
    refine bound _ _ (fun x hx => ?_) fun x => ?_
    · simp only [G, hout x hx, smul_zero, add_zero, hg0 x hx, mul_zero, sub_self]
    · rw [show g (G x) - |(1 + h • fderiv ℝ X x).det| * g (G x) =
        -(|(1 + h • fderiv ℝ X x).det| - 1) * g (G x) by ring, abs_mul, abs_neg]
      refine mul_le_mul ?_ ((hm _).trans (le_abs_self m)) (abs_nonneg _) (by positivity)
      have h1 := hdet h h0 hh1 (fderiv ℝ X x) (hn x) (hdiv x)
      have h2 := abs_abs_sub_abs_le_abs_sub (1 + h • fderiv ℝ X x).det 1
      rw [abs_one] at h2
      exact h2.trans h1
  have s1 : |Λ| * (K * L * h * h) * V ≤ ε / 2 * h := by
    have h1 : |Λ| * (K * L) * V * h ≤ ε / 2 := by
      calc |Λ| * (K * L) * V * h ≤ c * (ε / (2 * c)) := by
            refine mul_le_mul (by linarith) hh2 h0 hc0.le
        _ = ε / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 h0]
  have s2 : ε / (2 * (|m| * V + 1)) * h * |m| * V ≤ ε / 2 * h := by
    have h1 : ε / (2 * (|m| * V + 1)) * (|m| * V) ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [mul_nonneg (abs_nonneg m) hV0]
    nlinarith [mul_le_mul_of_nonneg_right h1 h0]
  calc |∫ x, g (Φ h x) ∂μ - ∫ x, g x ∂μ|
      ≤ |∫ x, g (Φ h x) ∂μ - ∫ x, g (G x) ∂μ| + |∫ x, g (G x) ∂μ - ∫ x, g x ∂μ| :=
        abs_sub_le _ _ _
    _ ≤ ε / 2 * h + ε / 2 * h := add_le_add (e1.trans s1) (e2.trans s2)
    _ = ε * h := by ring

/-- The flow keeps the integral of Lipschitz functions that vanish far out. -/
theorem IsFlow.integral_comp (hΦ : IsFlow X Φ) (hX : ContDiff ℝ 1 X) (hK : LipschitzWith K X)
    (hdiv : ∀ x, divergence X x = 0) {R : ℝ} (hsupp : tsupport X ⊆ closedBall 0 R) {Λ m : ℝ}
    (hΛ : 0 ≤ Λ) {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ Λ * ‖x - y‖) (hm : ∀ x, |f x| ≤ m)
    (hf0 : ∀ x, x ∉ closedBall 0 R → f x = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, f (Φ t x) ∂μ = ∫ x, f x ∂μ := by
  have hout : ∀ x, x ∉ closedBall (0 : E) R → X x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  refine le_of_forall_pos_le_add fun η hη => ?_
  rw [zero_add]
  obtain ⟨δ, hδ, hstep⟩ := hΦ.short_step (μ := μ) hX hK hdiv hsupp (Λ * exp (K * t)) m
    (ε := η / (t + 1)) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  have hn0 : (0 : ℝ) < n := (div_nonneg ht hδ.le).trans_lt hn
  set h := t / n with hh
  have h0 : 0 ≤ h := by positivity
  have h1 : h ≤ δ := by
    rw [hh, div_le_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have key : ∀ k : ℕ, k ≤ n → |∫ x, f (Φ (k * h) x) ∂μ - ∫ x, f x ∂μ| ≤ k * (η / (t + 1) * h) := by
    intro k
    induction k with
    | zero => intro _; simp [hΦ.zero]
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) * h ≤ t := by
        have : (k : ℝ) ≤ n := by exact_mod_cast (Nat.le_succ k).trans hk
        calc (k : ℝ) * h ≤ n * h := by gcongr
          _ = t := by rw [hh]; field_simp
      have hk0 : 0 ≤ (k : ℝ) * h := by positivity
      have h2 := hstep h h0 h1 (fun x => f (Φ (k * h) x))
        (fun x y => (hf _ _).trans (by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ((hΦ.lipschitz hK hk0 x y).trans ?_) hΛ
          rw [mul_comm]
          gcongr))
        (fun x => hm _) (fun x hx => by rw [hΦ.fixed hK (hout x hx), hf0 x hx])
      have h3 : ∀ x, Φ ((k + 1 : ℕ) * h) x = Φ (k * h) (Φ h x) := fun x => by
        rw [← hΦ.add hK]; congr 1; push_cast; ring
      simp only [h3]
      calc _ ≤ |∫ x, f (Φ (k * h) (Φ h x)) ∂μ - ∫ x, f (Φ (k * h) x) ∂μ| +
            |∫ x, f (Φ (k * h) x) ∂μ - ∫ x, f x ∂μ| := abs_sub_le _ _ _
        _ ≤ η / (t + 1) * h + k * (η / (t + 1) * h) :=
            add_le_add h2 (ih ((Nat.le_succ k).trans hk))
        _ = _ := by push_cast; ring
  have h2 := key n le_rfl
  have h3 : (n : ℝ) * h = t := by rw [hh]; field_simp
  rw [h3] at h2
  refine h2.trans ?_
  calc (n : ℝ) * (η / (t + 1) * h) = η * (t / (t + 1)) := by rw [hh]; field_simp
    _ ≤ η * 1 := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = η := mul_one _

/-- **Liouville's theorem** for a field that vanishes far out: the flow keeps the volume of every set. -/
theorem IsFlow.measurePreserving_of_nonneg (hΦ : IsFlow X Φ) (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) (hdiv : ∀ x, divergence X x = 0) {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (Φ t) μ μ := by
  obtain ⟨K, hK⟩ := hX.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  -- the flow is a homeomorphism
  have hback := hΦ.neg
  have hK' : LipschitzWith K fun x => -X x := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_neg_neg]; exact hK.dist_le_mul x y
  have contpos : ∀ {Y : E → E} {Ψ : ℝ → E → E}, IsFlow Y Ψ → LipschitzWith K Y → Continuous (Ψ t) :=
    fun hΨ hY => by
      refine (LipschitzWith.of_dist_le_mul (K := (exp (K * t)).toNNReal) fun x y => ?_).continuous
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (exp_pos _).le, mul_comm]
      exact hΨ.lipschitz hY ht x y
  let H : E ≃ₜ E :=
    { toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun x => by rw [← hΦ.add hK, add_neg_cancel, hΦ.zero]
      right_inv := fun x => by rw [← hΦ.add hK, neg_add_cancel, hΦ.zero]
      continuous_toFun := contpos hΦ hK
      continuous_invFun := contpos hback hK' }
  have hmeas : Measurable (Φ t) := H.continuous.measurable
  refine ⟨hmeas, ?_⟩
  have : (Measure.map (Φ t) μ).OuterRegular := Measure.OuterRegular.map H μ
  refine Measure.OuterRegular.ext_isOpen_isBounded fun U hU hUb => ?_
  rw [Measure.map_apply hmeas hU.measurableSet]
  -- approximate the indicator of `U` from below
  obtain ⟨u, hsu, hus, hur⟩ := hU.exists_contDiff_support_eq (n := 1)
  have hu01 : ∀ x, u x ∈ Icc (0 : ℝ) 1 := fun x => hur (mem_range_self x)
  obtain ⟨R₁, hR₁⟩ := hUb.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hc.isBounded.subset_closedBall 0
  set R := max R₁ R₂
  have hUR : U ⊆ closedBall 0 R := hR₁.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hXR : tsupport X ⊆ closedBall 0 R := hR₂.trans (closedBall_subset_closedBall (le_max_right _ _))
  have huc : HasCompactSupport u := .intro (isCompact_closedBall 0 R) fun x hx => by
    by_contra h; exact hx (hUR (hsu ▸ h))
  obtain ⟨Λ, hΛ⟩ := hus.lipschitzWith_of_hasCompactSupport huc (by simp)
  let f : ℕ → E → ℝ := fun n x => min 1 (n * u x)
  have f01 : ∀ n x, 0 ≤ f n x ∧ f n x ≤ 1 := fun n x =>
    ⟨le_min zero_le_one (mul_nonneg n.cast_nonneg (hu01 x).1), min_le_left _ _⟩
  have fout : ∀ n x, x ∉ U → f n x = 0 := fun n x hx => by
    have : u x = 0 := by by_contra h; exact hx (hsu ▸ h)
    simp [f, this]
  have feq : ∀ n, ∫ x, f n (Φ t x) ∂μ = ∫ x, f n x ∂μ := fun n => by
    refine hΦ.integral_comp hX hK hdiv hXR (Λ := n * Λ) (m := 1) (by positivity) (fun x y => ?_)
      (fun x => by rw [abs_of_nonneg (f01 n x).1]; exact (f01 n x).2)
      (fun x hx => fout n x fun h => hx (hUR h)) ht
    have hmin := abs_min_sub_min_le_max 1 ((n : ℝ) * u x) 1 (n * u y)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg ((n : ℝ) * u x - n * u y))] at hmin
    calc |f n x - f n y| ≤ |(n : ℝ) * u x - n * u y| := hmin
      _ = n * |u x - u y| := by rw [← mul_sub, abs_mul, Nat.abs_cast]
      _ ≤ n * (Λ * ‖x - y‖) := by gcongr; exact hΛ.norm_sub_le x y
      _ = _ := by ring
  have flim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (U.indicator (fun _ => 1) x)) := fun x => by
    by_cases hx : x ∈ U
    · have hpos : 0 < u x := lt_of_le_of_ne (hu01 x).1 (Ne.symm (by
        have : x ∈ Function.support u := hsu ▸ hx
        exact this))
      rw [indicator_of_mem hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈(u x)⁻¹⌉₊] with n hn
      have : (u x)⁻¹ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      rw [inv_le_iff_one_le_mul₀ hpos] at this
      exact (min_eq_left this).symm
    · rw [indicator_of_notMem hx]
      simp only [fout _ x hx]
      exact tendsto_const_nhds
  have fc : ∀ n, Continuous (f n) := fun n => continuous_const.min (continuous_const.mul hus.continuous)
  have cB : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hU1 : μ U ≠ ⊤ := ((measure_mono hUR).trans_lt cB.measure_lt_top).ne
  have hpre : Φ t ⁻¹' U ⊆ closedBall 0 R := fun x hx => by
    by_contra h
    rw [mem_preimage, hΦ.fixed hK (image_eq_zero_of_notMem_tsupport fun h' => h (hXR h'))] at hx
    exact h (hUR hx)
  have hU2 : μ (Φ t ⁻¹' U) ≠ ⊤ := ((measure_mono hpre).trans_lt cB.measure_lt_top).ne
  have hmU : MeasurableSet (Φ t ⁻¹' U) := hmeas hU.measurableSet
  have l1 : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (μ.real U)) := by
    rw [← integral_indicator_one hU.measurableSet]
    refine tendsto_integral_of_dominated_convergence (U.indicator fun _ => 1)
      (fun n => (fc n).aestronglyMeasurable)
      ((integrable_indicator_iff hU.measurableSet).2 (integrableOn_const hU1))
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall flim)
    rw [Real.norm_of_nonneg (f01 n x).1]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]; exact (f01 n x).2
    · rw [indicator_of_notMem hx, fout n x hx]
  have l2 : Tendsto (fun n => ∫ x, f n (Φ t x) ∂μ) atTop (𝓝 (μ.real (Φ t ⁻¹' U))) := by
    rw [← integral_indicator_one hmU]
    refine tendsto_integral_of_dominated_convergence ((Φ t ⁻¹' U).indicator fun _ => 1)
      (fun n => ((fc n).comp H.continuous).aestronglyMeasurable)
      ((integrable_indicator_iff hmU).2 (integrableOn_const hU2))
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => flim (Φ t x))
    rw [Real.norm_of_nonneg (f01 n _).1]
    by_cases hx : Φ t x ∈ U
    · rw [indicator_of_mem (mem_preimage.2 hx)]; exact (f01 n _).2
    · rw [indicator_of_notMem (by simpa using hx), fout n _ hx]
  simp only [feq] at l2
  have := tendsto_nhds_unique l2 l1
  rwa [Measure.real, Measure.real, ENNReal.toReal_eq_toReal_iff' hU2 hU1] at this

theorem IsFlow.measurePreserving_of_compact (hΦ : IsFlow X Φ) (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) (hdiv : ∀ x, divergence X x = 0) (t : ℝ) :
    MeasurePreserving (Φ t) μ μ := by
  rcases le_total 0 t with ht | ht
  · exact hΦ.measurePreserving_of_nonneg hX hc hdiv ht
  · have hback := hΦ.neg
    have hd : ∀ x, divergence (fun x => -X x) x = 0 := fun x => by
      have : fderiv ℝ (fun x => -X x) x = -fderiv ℝ X x := fderiv_fun_neg
      rw [divergence, this, ContinuousLinearMap.toLinearMap_neg, map_neg, neg_eq_zero]
      exact hdiv x
    have := hback.measurePreserving_of_nonneg (μ := μ) hX.neg hc.neg hd (neg_nonneg.2 ht)
    simpa using this

end Volume

/-! ## E. A field with a conserved quantity -/

/-- **Existence, uniqueness and Liouville's theorem.** Let `X` be smooth without divergence, and let it
conserve a smooth `ρ` whose sublevel sets are bounded. Then the equation `dx/dt = X(x)` has a solution for
all times from every initial state, no other solution exists, `ρ` is conserved, and the motion keeps the
volume of every set of states. -/
theorem exists_flow [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {ρ : E → ℝ} (hX : ContDiff ℝ 1 X) (hρ : ContDiff ℝ 1 ρ)
    (hdiv : ∀ x, divergence X x = 0) (hcons : ∀ x, along X ρ x = 0)
    (hb : ∀ r, Bornology.IsBounded {x | ρ x ≤ r}) :
    ∃ Φ : ℝ → E → E, IsFlow X Φ ∧ (∀ t x, ρ (Φ t x) = ρ x) ∧ (∀ t, MeasurePreserving (Φ t) μ μ) ∧
      ∀ α : ℝ → E, (∀ t, HasDerivAt α (X (α t)) t) → ∀ t, α t = Φ t (α 0) := by
  have hXd := hX.differentiable one_ne_zero
  have hρd := hρ.differentiable one_ne_zero
  -- switch the field off where `ρ > n + 2`
  let χ : ℕ → ℝ → ℝ := fun n r => Real.smoothTransition (n + 2 - r)
  have hχ : ∀ n, ContDiff ℝ 1 (χ n) := fun n =>
    (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub contDiff_id)
  let Y : ℕ → E → E := fun n x => χ n (ρ x) • X x
  have hY : ∀ n, ContDiff ℝ 1 (Y n) := fun n => ((hχ n).comp hρ).smul hX
  have hYc : ∀ n, HasCompactSupport (Y n) := fun n => by
    obtain ⟨R, hR⟩ := (hb (n + 2)).subset_closedBall 0
    refine .intro (isCompact_closedBall 0 R) fun x hx => ?_
    have : (n : ℝ) + 2 < ρ x := by by_contra h; exact hx (hR (not_lt.1 h))
    simp only [Y, χ]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  have hYone : ∀ (n : ℕ) x, ρ x ≤ n + 1 → Y n x = X x := fun n x hx => by
    simp only [Y, χ]
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  have hχd : ∀ n x, along X (fun x => χ n (ρ x)) x = 0 := fun n x => by
    have h1 : HasFDerivAt (fun x => χ n (ρ x)) (deriv (χ n) (ρ x) • fderiv ℝ ρ x) x :=
      ((hχ n).differentiable one_ne_zero (ρ x)).hasDerivAt.comp_hasFDerivAt x (hρd x).hasFDerivAt
    have h2 : fderiv ℝ ρ x (X x) = 0 := hcons x
    rw [along, h1.fderiv, smul_apply, h2, smul_zero]
  have hYdiv : ∀ n x, divergence (Y n) x = 0 := fun n x => by
    rw [divergence_smul (f := fun x => χ n (ρ x)) (((hχ n).comp hρ).differentiable one_ne_zero x)
      (hXd x), hdiv, hχd, mul_zero, add_zero]
  have hflow := fun n => exists_flow_of_compact (hY n) (hYc n)
  choose Ψ hΨ using fun n => (hflow n).2
  -- the quantity `ρ` is conserved by every one of these flows
  have cons : ∀ {Z : E → E} {α : ℝ → E}, (∀ x, fderiv ℝ ρ x (Z x) = 0) →
      (∀ t, HasDerivAt α (Z (α t)) t) → ∀ t, ρ (α t) = ρ (α 0) := fun {Z α} hZ hα t => by
    have hd : ∀ t, HasDerivAt (fun t => ρ (α t)) 0 t := fun t => by
      have := (hρd (α t)).hasFDerivAt.comp_hasDerivAt t (hα t)
      rwa [hZ] at this
    exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  have hYρ : ∀ n x, fderiv ℝ ρ x (Y n x) = 0 := fun n x => by
    have h2 : fderiv ℝ ρ x (X x) = 0 := hcons x
    simp only [Y, map_smul, h2, smul_zero]
  have Ψρ : ∀ n t x, ρ (Ψ n t x) = ρ x := fun n t x => by
    have := cons (hYρ n) ((hΨ n).deriv x) t
    rwa [(hΨ n).zero] at this
  -- each solution of the full equation is one of these
  have uniq : ∀ (n : ℕ) (α : ℝ → E), (∀ t, HasDerivAt α (X (α t)) t) → ρ (α 0) ≤ n + 1 →
      ∀ t, α t = Ψ n t (α 0) := fun n α hα h0 t => by
    obtain ⟨K, hK⟩ := (hflow n).1
    refine (hΨ n).eq hK (fun t => ?_) t
    rw [hYone n _ (by rw [cons (Z := X) (fun x => hcons x) hα t]; exact h0)]
    exact hα t
  have solves : ∀ (n : ℕ) x, ρ x ≤ n + 1 → ∀ t, HasDerivAt (fun t => Ψ n t x) (X (Ψ n t x)) t :=
    fun n x hx t => by
      have := (hΨ n).deriv x t
      rwa [hYone n _ (by rw [Ψρ]; exact hx)] at this
  let N : E → ℕ := fun x => ⌈ρ x⌉₊
  have hN : ∀ x, ρ x ≤ N x + 1 := fun x => (Nat.le_ceil _).trans (by simp [N])
  let Φ : ℝ → E → E := fun t x => Ψ (N x) t x
  have hΦ : IsFlow X Φ :=
    { zero := fun x => (hΨ _).zero x
      deriv := fun x t => solves (N x) x (hN x) t }
  have same : ∀ (n : ℕ) x, ρ x ≤ n + 1 → ∀ t, Φ t x = Ψ n t x := fun n x hx t => by
    have := uniq n (fun t => Φ t x) (fun t => hΦ.deriv x t) (by rw [hΦ.zero]; exact hx) t
    rwa [hΦ.zero] at this
  have Φρ : ∀ t x, ρ (Φ t x) = ρ x := fun t x => Ψρ (N x) t x
  have mp : ∀ n t, MeasurePreserving (Ψ n t) μ μ := fun n t =>
    (hΨ n).measurePreserving_of_compact (hY n) (hYc n) (hYdiv n) t
  have hρm : Measurable ρ := hρ.continuous.measurable
  let S : ℕ → Set E := fun n => {x | ρ x ≤ n + 1}
  have hS : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le hρm measurable_const
  have hSU : ⋃ n, S n = univ := eq_univ_of_forall fun x => mem_iUnion.2 ⟨N x, hN x⟩
  have hSm : Monotone S := fun m n hmn x hx => by
    have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h2 : ρ x ≤ m + 1 := hx
    change ρ x ≤ n + 1
    linarith
  have pre : ∀ t n (A : Set E), Φ t ⁻¹' A ∩ S n = Ψ n t ⁻¹' (A ∩ S n) := fun t n A => by
    ext x
    simp only [mem_inter_iff, mem_preimage, S, mem_ofPred_eq, Ψρ]
    exact and_congr_left fun hx => by rw [same n x hx]
  have hΦm : ∀ t, Measurable (Φ t) := fun t A hA => by
    rw [← inter_univ (Φ t ⁻¹' A), ← hSU, inter_iUnion]
    exact MeasurableSet.iUnion fun n => by
      rw [pre]; exact (mp n t).measurable (hA.inter (hS n))
  refine ⟨Φ, hΦ, Φρ, fun t => ⟨hΦm t, ?_⟩, fun α hα t => uniq _ α hα (hN _) t⟩
  ext A hA
  rw [Measure.map_apply (hΦm t) hA]
  have lim : ∀ B : Set E, Tendsto (fun n => μ (B ∩ S n)) atTop (𝓝 (μ B)) := fun B => by
    have h1 := tendsto_measure_iUnion_atTop (μ := μ) (s := fun n => B ∩ S n)
      fun m n hmn => inter_subset_inter_right B (hSm hmn)
    rwa [← inter_iUnion, hSU, inter_univ] at h1
  refine tendsto_nhds_unique (lim _) ((lim A).congr fun n => ?_)
  rw [pre, (mp n t).measure_preimage (hA.inter (hS n)).nullMeasurableSet]

end PhyslibColdAtoms.ClassicalField
