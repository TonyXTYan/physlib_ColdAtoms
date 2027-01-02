/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ZeroContinuation
import PhyslibColdAtoms.Simulation.VortexSampling
import Mathlib.Basic.Real.Sign

/-!
# Winding around a simple zero

## Overview

Follow a closed loop of four arcs in the displacement plane, once
anticlockwise around zero. An invertible real linear map preserves this
winding if its determinant is positive, and reverses it if negative.
In the first case the image vector makes an acute angle with a fixed
complex multiple of the original one. In the second, use a fixed multiple
of its conjugate. The quotient of two such fields has a continuous
principal argument, so the added phase changes telescope.

The same comparison works for the true field if the linearisation error
along the loop is strictly smaller than the modulus of the linear term.
At a simple zero differentiability ensures this estimate on a sufficiently
small punctured neighbourhood. The winding is then the sign of the spatial
Jacobian determinant. Under the separate sampling bounds the vertex
winding recovers that sign.

## Key results

* `HasTurns.linear` computes winding under any invertible linear map.
* `HasTurns.of_remainder` transfers it to a field on the boundary.
* `local_remainder` and `isolated` supply a neighbourhood from the derivative.
* `sampled_orientation` connects the result to the noisy four-vertex rule.
* `three_zeros` and `three_winding` give a loop with charge one around three simple zeros.
-/

noncomputable section

namespace PhyslibColdAtoms.ZeroMotion

open PhyslibColdAtoms.Simulation.VortexSampling PhyslibColdAtoms.Simulation.VortexCell
open ComplexConjugate Filter Set Topology

/-- The four arcs have continuous lifts with the specified total change
of phase in turns. The `LiftedFace` condition includes closure and nonvanishing. -/
def HasTurns (ψ : Fin 4 → ℝ → ℂ) (h : Fin 4 → ℝ) (n : ℝ) : Prop :=
  ∃ p φ, LiftedFace ψ p h φ ∧ liftedTurns φ h = n

variable {ψ χ : Fin 4 → ℝ → ℂ} {h p q : Fin 4 → ℝ}
  {φ : Fin 4 → ℝ → ℝ} {n : ℝ}

/-- Any other choice of continuous lifts gives the same total. -/
theorem HasTurns.value (A : HasTurns ψ h n) (B : LiftedFace ψ p h φ) :
    liftedTurns φ h = n := by
  obtain ⟨_, _, C, e⟩ := A
  exact (liftedTurns_eq B C).trans e

private theorem shift_phase {u : ℝ} {a b : ℂ} (ha : a ≠ 0)
    (hb : (phase u : ℂ) = b / ↑‖b‖) :
    (phase (a.arg / (2 * Real.pi) + u) : ℂ) = a * b / ↑‖a * b‖ := by
  have hc : Complex.exp (↑a.arg * Complex.I) = a / ↑‖a‖ :=
    (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))).mpr
      ((mul_comm _ _).trans (Complex.norm_mul_exp_arg_mul_I a))
  unfold phase at *
  rw [add_mul, div_mul_cancel₀ _ (show 2 * Real.pi ≠ 0 by positivity),
    Circle.exp_add, Circle.coe_mul, Circle.coe_exp, hc, hb, norm_mul,
    Complex.ofReal_mul, div_mul_div_comm]

private theorem HasTurns.product (A : HasTurns ψ h n)
    (ρ : Fin 4 → ℝ → ℂ) (hc : ∀ i, ContinuousOn (ρ i) (Icc 0 (h i)))
    (hn : ∀ i x, x ∈ Icc 0 (h i) → ρ i x ≠ 0)
    (hj : ∀ i, ρ i (h i) = ρ (i + 1) 0)
    (ha : ∀ i, ContinuousOn (fun x => (ρ i x).arg) (Icc 0 (h i))) :
    HasTurns (fun i x => ρ i x * ψ i x) h n := by
  obtain ⟨_, φ, B, rfl⟩ := A
  let θ := fun i x => (ρ i x).arg / (2 * Real.pi)
  let ξ := fun i x => θ i x + φ i x
  refine ⟨fun i => ξ i 0, ξ, ?_, ?_⟩
  · exact {
      spacing := B.spacing
      field_continuous i := (hc i).mul (B.field_continuous i)
      nonzero i x hx := mul_ne_zero (hn i x hx) (B.nonzero i x hx)
      join i := by rw [hj, B.join]
      continuous i := ((ha i).div_const _).add (B.continuous i)
      lift i x hx := shift_phase (hn i x hx) (B.lift i x hx)
      sample _ := rfl }
  · have he : ∑ i, θ i (h i) = ∑ i, θ i 0 := by
      simp only [θ, hj]
      exact Equiv.sum_comp (Equiv.addRight (1 : Fin 4)) (fun i => θ i 0)
    unfold liftedTurns ξ
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      he, Finset.sum_sub_distrib]
    abel

/-- A fixed nonzero complex multiplier changes no winding. -/
theorem HasTurns.scale (A : HasTurns ψ h n) {c : ℂ} (hc : c ≠ 0) :
    HasTurns (fun i x => c * ψ i x) h n :=
  A.product (fun _ _ => c) (fun _ => continuousOn_const)
    (fun _ _ _ => hc) (fun _ => rfl) (fun _ => continuousOn_const)

/-- Conjugation negates the number of turns. -/
theorem HasTurns.conjugate (A : HasTurns ψ h n) :
    HasTurns (fun i x => conj (ψ i x)) h (-n) := by
  obtain ⟨_, φ, B, rfl⟩ := A
  refine ⟨fun i => -φ i 0, fun i x => -φ i x, ?_, ?_⟩
  · exact {
      spacing := B.spacing
      field_continuous i := Complex.continuous_conj.comp_continuousOn (B.field_continuous i)
      nonzero i x hx := by simpa using B.nonzero i x hx
      join i := by rw [B.join]
      continuous i := (B.continuous i).neg
      lift i x hx := by
        have he := B.lift i x hx
        unfold phase at *
        rw [neg_mul, Circle.exp_neg, Circle.coe_inv_eq_conj, he, map_div₀,
          Complex.conj_ofReal, Complex.norm_conj]
      sample _ := rfl }
  · simp only [liftedTurns, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

private def dot (z w : ℂ) := z.re * w.re + z.im * w.im

private theorem HasTurns.of_dot (A : HasTurns ψ h n)
    (hc : ∀ i, ContinuousOn (χ i) (Icc 0 (h i)))
    (hj : ∀ i, χ i (h i) = χ (i + 1) 0)
    (hd : ∀ i x, x ∈ Icc 0 (h i) → 0 < dot (χ i x) (ψ i x)) :
    HasTurns χ h n := by
  obtain ⟨p, φ, B, he⟩ := A
  let ρ := fun i x => χ i x / ψ i x
  have cc (i) : ContinuousOn (ρ i) (Icc 0 (h i)) :=
    (hc i).div (B.field_continuous i) (B.nonzero i)
  have hp (i) (x) (hx : x ∈ Icc 0 (h i)) : ρ i x ∈ Complex.slitPlane := by
    left
    unfold ρ
    rw [Complex.div_re, ← add_div]
    exact div_pos (hd i x hx) (Complex.normSq_pos.mpr (B.nonzero i x hx))
  have hρ := HasTurns.product (ψ := ψ) (h := h) (n := n) ⟨p, φ, B, he⟩ ρ cc
    (fun i x hx => Complex.slitPlane_ne_zero (hp i x hx))
    (by intro i; simp only [ρ, hj, B.join])
    (fun i => Complex.continuousOn_arg.comp (cc i) (hp i))
  obtain ⟨v, ξ, C, eq⟩ := hρ
  have hm (i) (x) (hx : x ∈ Icc 0 (h i)) : ρ i x * ψ i x = χ i x :=
    div_mul_cancel₀ _ (B.nonzero i x hx)
  refine ⟨v, ξ, ?_, eq⟩
  exact {
    spacing := C.spacing
    field_continuous := hc
    nonzero i x hx := (hm i x hx) ▸ C.nonzero i x hx
    join := hj
    continuous := C.continuous
    lift i x hx := by simpa only [hm i x hx] using C.lift i x hx
    sample := C.sample }

/-- If the change in the field is strictly smaller than its original
modulus pointwise along the boundary, the changed field has the same turns. -/
theorem HasTurns.of_remainder (A : HasTurns ψ h n)
    (hc : ∀ i, ContinuousOn (χ i) (Icc 0 (h i)))
    (hj : ∀ i, χ i (h i) = χ (i + 1) 0)
    (hd : ∀ i x, x ∈ Icc 0 (h i) → ‖χ i x - ψ i x‖ < ‖ψ i x‖) :
    HasTurns χ h n := by
  refine A.of_dot hc hj ?_
  intro i x hx
  have he := pow_lt_pow_left₀ (hd i x hx) (norm_nonneg _) (by norm_num : 2 ≠ (0 : ℕ))
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at he
  have hn := Complex.normSq_nonneg (χ i x)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at he hn
  unfold dot
  nlinarith

/-- Apply a real linear map to a complex displacement, returning the image
again in complex notation. -/
def linearValue (J : Plane →L[ℝ] Plane) (z : ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (J (Complex.equivRealProdCLM z))

variable {J : Plane →L[ℝ] Plane}

private def direct (J : Plane →L[ℝ] Plane) : ℂ :=
  ⟨(J (1, 0)).1 + (J (0, 1)).2, (J (1, 0)).2 - (J (0, 1)).1⟩

private def reflected (J : Plane →L[ℝ] Plane) : ℂ :=
  ⟨(J (1, 0)).1 - (J (0, 1)).2, (J (1, 0)).2 + (J (0, 1)).1⟩

private theorem linear_columns (J : Plane →L[ℝ] Plane) (z : ℂ) :
    J (Complex.equivRealProdCLM z) = z.re • J (1, 0) + z.im • J (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp [Prod.smul_mk, Prod.mk_add_mk]

private theorem direct_pos (hJ : 0 < jacobian J) {z : ℂ} (hz : z ≠ 0) :
    0 < dot (linearValue J z) (direct J * z) := by
  have he : dot (linearValue J z) (direct J * z) =
      Complex.normSq (linearValue J z) + jacobian J * Complex.normSq z := by
    unfold linearValue
    rw [linear_columns]
    simp [dot, direct, jacobian, Complex.normSq_apply, Complex.equivRealProdCLM_symm_apply]
    ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (mul_pos hJ (Complex.normSq_pos.mpr hz))

private theorem reflected_pos (hJ : jacobian J < 0) {z : ℂ} (hz : z ≠ 0) :
    0 < dot (linearValue J z) (reflected J * conj z) := by
  have he : dot (linearValue J z) (reflected J * conj z) =
      Complex.normSq (linearValue J z) + (-jacobian J) * Complex.normSq z := by
    unfold linearValue
    rw [linear_columns]
    simp [dot, reflected, jacobian, Complex.normSq_apply, Complex.equivRealProdCLM_symm_apply]
    ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
    (mul_pos (neg_pos.mpr hJ) (Complex.normSq_pos.mpr hz))

/-- An invertible linear map preserves or reverses the winding of any
nonvanishing loop, according to the sign of its determinant. -/
theorem HasTurns.linear (A : HasTurns ψ h n) (hJ : jacobian J ≠ 0) :
    HasTurns (fun i x => linearValue J (ψ i x)) h (Real.sign (jacobian J) * n) := by
  obtain ⟨p, φ, B, e⟩ := A
  have A : HasTurns ψ h n := ⟨p, φ, B, e⟩
  have hc (i) : ContinuousOn (fun x => linearValue J (ψ i x)) (Icc 0 (h i)) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (J.continuous.comp_continuousOn
        (Complex.equivRealProdCLM.continuous.comp_continuousOn (B.field_continuous i)))
  have hj (i) : linearValue J (ψ i (h i)) = linearValue J (ψ (i + 1) 0) := by rw [B.join]
  rcases hJ.lt_or_gt with hn | hp
  · have he : reflected J ≠ 0 := by
      intro e
      have h₁ := reflected_pos hn (one_ne_zero : (1 : ℂ) ≠ 0)
      simp [e, dot] at h₁
    rw [Real.sign_of_neg hn, neg_one_mul]
    exact (A.conjugate.scale he).of_dot hc hj
      (fun i x hx => reflected_pos hn (B.nonzero i x hx))
  · have he : direct J ≠ 0 := by
      intro e
      have h₁ := direct_pos hp (one_ne_zero : (1 : ℂ) ≠ 0)
      simp [e, dot] at h₁
    rw [Real.sign_of_pos hp, one_mul]
    exact (A.scale he).of_dot hc hj (fun i x hx => direct_pos hp (B.nonzero i x hx))

/-- A reference loop traversing the unit circle exactly once anticlockwise. -/
def unitLoop (i : Fin 4) (x : ℝ) : ℂ := phase ((i.val + x) / 4)

/-- The four quarters of the circle, all scaled by a positive radius. -/
theorem circle_turns {r : ℝ} (hr : 0 < r) :
    HasTurns (fun i x => (r : ℂ) * unitLoop i x) (fun _ => 1) 1 := by
  have hc : HasTurns unitLoop (fun _ => 1) 1 := by
    exact ⟨_, _, quarter_turns.1, by norm_num [liftedTurns, Fin.sum_univ_four]⟩
  exact hc.scale (Complex.ofReal_ne_zero.mpr hr.ne')

/-- The image of a positively oriented circle about zero winds exactly
once with the sign of the spatial determinant. -/
theorem linear_circle (hJ : jacobian J ≠ 0) {r : ℝ} (hr : 0 < r) :
    HasTurns (fun i x => linearValue J ((r : ℂ) * unitLoop i x))
      (fun _ => 1) (Real.sign (jacobian J)) := by
  simpa using (circle_turns hr).linear hJ

variable {f : Plane → Plane} {x : Plane}

/-- The complex linearisation error at `y` is strictly smaller than the
modulus of the linear term about a zero at `x`. -/
def SmallRemainder (f : Plane → Plane) (J : Plane →L[ℝ] Plane) (x y : Plane) : Prop :=
  ‖Complex.equivRealProdCLM.symm (f y) - Complex.equivRealProdCLM.symm (J (y - x))‖ <
    ‖Complex.equivRealProdCLM.symm (J (y - x))‖

/-- Differentiability at a simple zero gives a uniform radius within which
the linear term dominates the error in every nonzero direction. -/
theorem local_remainder (h0 : f x = 0) (hd : HasFDerivAt f J x) (hJ : jacobian J ≠ 0) :
    ∃ δ > 0, ∀ y, dist y x < δ → y ≠ x → SmallRemainder f J x y := by
  obtain ⟨E, rfl⟩ := invertible_of_jacobian hJ
  let e := E.trans Complex.equivRealProdCLM.symm
  let g := Complex.equivRealProdCLM.symm ∘ f
  have hg : HasFDerivAt g (e : Plane →L[ℝ] ℂ) x :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp x hd
  have h₀ : g x = 0 := by simp [g, h0]
  let M := ‖e.symm.toContinuousLinearMap‖
  have hp : 0 < M + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp
    (hg.isLittleO.bound (inv_pos.mpr hp))
  refine ⟨δ, hδ, ?_⟩
  intro y hy hn
  have hu := hb hy
  change ‖g y - g x - e (y - x)‖ ≤ (M + 1)⁻¹ * ‖y - x‖ at hu
  rw [h₀, sub_zero] at hu
  have he : ‖y - x‖ ≤ M * ‖e (y - x)‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
      e.symm.toContinuousLinearMap.le_opNorm (e (y - x))
  have hn' : 0 < ‖e (y - x)‖ := norm_pos_iff.mpr
    (fun hzero => (sub_ne_zero.mpr hn) (e.injective (hzero.trans (map_zero e).symm)))
  change ‖g y - e (y - x)‖ < ‖e (y - x)‖
  refine hu.trans_lt ?_
  rw [inv_mul_lt_iff₀ hp, add_mul, one_mul]
  exact lt_add_of_le_of_pos he hn'

/-- A simple zero is isolated. The strict remainder comparison is needed
throughout this punctured neighbourhood, not just at the sampled vertices. -/
theorem isolated (h0 : f x = 0) (hd : HasFDerivAt f J x) (hJ : jacobian J ≠ 0) :
    ∃ δ > 0, ∀ y, dist y x < δ → (f y = 0 ↔ y = x) := by
  obtain ⟨δ, hδ, hb⟩ := local_remainder h0 hd hJ
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  refine ⟨?_, fun e => e.symm ▸ h0⟩
  intro he
  by_contra hn
  have h := hb y hy hn
  simp only [SmallRemainder, he, map_zero, zero_sub, norm_neg, lt_self_iff_false] at h

/-- Evaluate a planar field around `x`, using complex displacements for the
four arcs. This is the complex field whose phases can be sampled. -/
def boundaryField (f : Plane → Plane) (x : Plane) (ψ : Fin 4 → ℝ → ℂ)
    (i : Fin 4) (u : ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (f (x + Complex.equivRealProdCLM (ψ i u)))

/-- On a positively oriented loop about a zero, the strict remainder
comparison along the entire boundary transfers the linear winding.
The boundary values of the field must be continuous on each arc. -/
theorem boundary_orientation (A : HasTurns ψ h 1) (hJ : jacobian J ≠ 0)
    (hc : ∀ i, ContinuousOn (boundaryField f x ψ i) (Icc 0 (h i)))
    (hb : ∀ i u, u ∈ Icc 0 (h i) →
      SmallRemainder f J x (x + Complex.equivRealProdCLM (ψ i u))) :
    HasTurns (boundaryField f x ψ) h (Real.sign (jacobian J)) := by
  have B := A.linear hJ
  rw [mul_one] at B
  obtain ⟨_, _, C, _⟩ := A
  apply B.of_remainder hc
  · intro i
    simp only [boundaryField, C.join]
  · intro i u hu
    simpa only [SmallRemainder, add_sub_cancel_left, boundaryField, linearValue] using hb i u hu

private theorem add_dist (x : Plane) (z : ℂ) :
    dist (x + Complex.equivRealProdCLM z) x ≤ ‖z‖ := by
  rw [dist_eq_norm, add_sub_cancel_left]
  exact Complex.equivRealProd_apply_le z

/-- Every sufficiently small loop of winding one around a simple zero
has image winding equal to the orientation, provided the field is continuous
along the arcs. Differentiability is required only at the zero itself. -/
theorem local_orientation (h0 : f x = 0) (hd : HasFDerivAt f J x) (hJ : jacobian J ≠ 0) :
    ∃ δ > 0, ∀ {ψ : Fin 4 → ℝ → ℂ} {h : Fin 4 → ℝ}, HasTurns ψ h 1 →
      (∀ i u, u ∈ Icc 0 (h i) → ‖ψ i u‖ < δ) →
      (∀ i, ContinuousOn (boundaryField f x ψ i) (Icc 0 (h i))) →
      HasTurns (boundaryField f x ψ) h (Real.sign (jacobian J)) := by
  obtain ⟨δ, hδ, hb⟩ := local_remainder h0 hd hJ
  refine ⟨δ, hδ, ?_⟩
  intro ψ h A hr hc
  apply boundary_orientation A hJ hc
  obtain ⟨_, _, B, _⟩ := A
  intro i u hu
  apply hb _ ((add_dist x _).trans_lt (hr i u hu))
  intro he
  have ez : Complex.equivRealProdCLM (ψ i u) = 0 :=
    add_left_cancel (he.trans (add_zero x).symm)
  exact B.nonzero i u hu (Complex.equivRealProdCLM.injective
    (ez.trans (map_zero Complex.equivRealProdCLM).symm))

/-- For a C¹ field near a simple zero, all sufficiently small circles give
the determinant sign without having to assume boundary lifts for the field. -/
theorem small_circles (hc : ContDiffAt ℝ 1 f x) (h0 : f x = 0)
    (hd : HasFDerivAt f J x) (hJ : jacobian J ≠ 0) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      HasTurns (boundaryField f x (fun i u => (r : ℂ) * unitLoop i u))
        (fun _ => 1) (Real.sign (jacobian J)) := by
  obtain ⟨δ, hδ, ho⟩ := local_orientation h0 hd hJ
  obtain ⟨η, hη, hn⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (by norm_num))
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro r hr hm
  let ψ : Fin 4 → ℝ → ℂ := fun i u => (r : ℂ) * unitLoop i u
  have he (i u) : ‖ψ i u‖ = r := by simp [ψ, unitLoop, abs_of_pos hr]
  have hloop := circle_turns hr
  apply ho hloop (fun i u _ => (he i u).trans_lt (lt_min_iff.mp hm).1)
  obtain ⟨_, _, A, _⟩ := hloop
  intro i u hu
  have hcont : ContinuousWithinAt (fun v => x + Complex.equivRealProdCLM (ψ i v)) (Icc 0 1) u :=
    continuousWithinAt_const.add
      (Complex.equivRealProdCLM.continuous.comp_continuousOn (A.field_continuous i) u hu)
  have hs := hn ((add_dist x (ψ i u)).trans_lt ((he i u).trans_lt (lt_min_iff.mp hm).2))
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp_continuousWithinAt
    (hs.continuousAt.comp_continuousWithinAt_of_eq hcont rfl)

/-- A strictly resolved continuous lift on each arc makes the exact
four-vertex winding equal to the determinant sign under the boundary
remainder test. This test alone does not imply uniqueness inside the loop. -/
theorem exact_orientation (A : HasTurns ψ h 1) (hJ : jacobian J ≠ 0)
    (hb : ∀ i u, u ∈ Icc 0 (h i) →
      SmallRemainder f J x (x + Complex.equivRealProdCLM (ψ i u)))
    (B : LiftedFace (boundaryField f x ψ) p h φ)
    (hs : ∀ i, |φ i (h i) - φ i 0| < 1/2) :
    Regular p ∧ (winding p : ℝ) = Real.sign (jacobian J) := by
  obtain ⟨reg, eq⟩ := winding_of_short_edges B hs
  exact ⟨reg, eq.trans ((boundary_orientation A hJ B.field_continuous hb).value B)⟩

/-- Near a differentiable simple zero there is a common radius for all
positively oriented loops. Given lifts along such a loop, an edgewise
phase rate bound and vertex error with `R i * h i + 2 * ε < 1/2` guarantee
that the possibly noisy sampled winding recovers the orientation. -/
theorem sampled_orientation (h0 : f x = 0) (hd : HasFDerivAt f J x) (hJ : jacobian J ≠ 0) :
    ∃ δ > 0, ∀ {ψ : Fin 4 → ℝ → ℂ} {h p q : Fin 4 → ℝ} {φ ω : Fin 4 → ℝ → ℝ}
      {R : Fin 4 → ℝ} {ε : ℝ}, HasTurns ψ h 1 →
      (∀ i u, u ∈ Icc 0 (h i) → ‖ψ i u‖ < δ) →
      LiftedFace (boundaryField f x ψ) p h φ →
      (∀ i u, u ∈ Icc 0 (h i) → HasDerivWithinAt (φ i) (ω i u) (Icc 0 (h i)) u) →
      (∀ i u, u ∈ Ico 0 (h i) → |ω i u| ≤ R i) →
      (∀ i, |step (p i) (q i)| ≤ ε) →
      (∀ i, R i * h i + 2 * ε < 1/2) →
      Regular q ∧ (winding q : ℝ) = Real.sign (jacobian J) := by
  obtain ⟨δ, hδ, ho⟩ := local_orientation h0 hd hJ
  refine ⟨δ, hδ, ?_⟩
  intro ψ h p q φ ω R ε A hr B hφ hω he hs
  obtain ⟨reg, eq⟩ := winding_of_rate B hφ hω he hs
  exact ⟨reg, eq.trans ((ho A hr B.field_continuous).value B)⟩

/-- This polynomial agrees with the identity on the unit circle. Inside
there is a negative zero between two positive ones. -/
def threeField (p : Plane) : Plane :=
  (p.1 * ((4/3) * (p.1^2 + p.2^2) - 1/3), p.2)

/-- All three zeros lie strictly inside the unit circle. -/
theorem three_zeros (p : Plane) :
    threeField p = 0 ↔ p = 0 ∨ p = (1/2, 0) ∨ p = (-(1/2), 0) := by
  rcases p with ⟨u, v⟩
  simp only [threeField, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero]
  by_cases hv : v = 0
  · subst v
    have he : (4/3 : ℝ) * (u^2 + 0^2) - 1/3 = 0 ↔ u^2 = (1/2)^2 := by
      constructor <;> intro h <;> linarith
    simp only [he, sq_eq_sq_iff_eq_or_eq_neg, and_true]
  · simp [hv]

/-- The determinant along the horizontal axis is negative at zero and
positive at both outer roots. -/
theorem three_jacobian (u : ℝ) :
    jacobian (fderiv ℝ threeField (u, 0)) = 4 * u ^ 2 - 1/3 := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (u, 0))
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (u, 0))
  have hd := (hx.mul ((((hx.mul hx).add (hy.mul hy)).const_mul (4/3 : ℝ)).sub
    (hasFDerivAt_const (1/3 : ℝ) (u, 0)))).prodMk hy
  unfold threeField
  simp only [sq]
  rw [show fderiv ℝ (fun p : Plane => (p.1 * ((4/3) * (p.1 * p.1 + p.2 * p.2) - 1/3),
    p.2)) (u, 0) = _ from hd.fderiv]
  simp [jacobian]
  ring

private theorem three_boundary : boundaryField threeField 0 unitLoop = unitLoop := by
  funext i u
  have he : Complex.normSq (unitLoop i u) = 1 := by
    simp [Complex.normSq_eq_norm_sq, unitLoop]
  rw [Complex.normSq_apply] at he
  have hp : threeField (Complex.equivRealProdCLM (unitLoop i u)) =
      Complex.equivRealProdCLM (unitLoop i u) := by
    simp only [threeField, Complex.equivRealProdCLM_apply, sq, he]
    norm_num
  rw [boundaryField, zero_add, hp, ContinuousLinearEquiv.symm_apply_apply]

/-- A loop with three enclosed zeros gives one turn, even with vertex
errors up to a tenth of a turn. Counting turns does not count the zeros. -/
theorem three_winding :
    let p : Fin 4 → ℝ := fun i => i.val / 4
    let φ : Fin 4 → ℝ → ℝ := fun i u => (i.val + u) / 4
    LiftedFace (boundaryField threeField 0 unitLoop) p (fun _ => 1) φ ∧
      liftedTurns φ (fun _ => 1) = 1 ∧
      ∀ q : Fin 4 → ℝ, (∀ i, |step (p i) (q i)| ≤ 1/10) → Regular q ∧ winding q = 1 := by
  rw [three_boundary]
  exact ⟨quarter_turns.1, by norm_num [liftedTurns, Fin.sum_univ_four], quarter_turns.2⟩


/-- The three-zero example on a circle of arbitrary positive radius.
The horizontal component is scaled by a constant on the circle. Its
sign changes at radius one half, where two zeros lie on the boundary. -/
theorem three_radius {r : ℝ} (hr : 0 < r) (avoid : r ≠ 1/2) :
    HasTurns (boundaryField threeField 0 (fun i x => (r : ℂ) * unitLoop i x))
      (fun _ => 1) (Real.sign (4*r^2-1)) := by
  let a := (4*r^2 - 1)/3
  let J : Plane →L[ℝ] Plane :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have det : jacobian J = a := by simp [jacobian,J]
  have nz : 4*r^2 - 1 ≠ 0 := by
    rw [show 4*r^2 - 1 = (2*r-1)*(2*r+1) by ring]
    exact mul_ne_zero (by intro eq; apply avoid; linarith) (ne_of_gt (by positivity))
  have simple : jacobian J ≠ 0 := by rw [det]; exact div_ne_zero nz (by norm_num)
  have e : boundaryField threeField 0 (fun i x => (r : ℂ) * unitLoop i x) =
      (fun i x => linearValue J ((r : ℂ) * unitLoop i x)) := by
    funext i x
    let z := (r : ℂ) * unitLoop i x
    have he : Complex.normSq z = r^2 := by
      simp [Complex.normSq_eq_norm_sq, z, unitLoop, abs_of_pos hr]
    rw [Complex.normSq_apply] at he
    unfold boundaryField linearValue
    rw [zero_add]
    apply congrArg Complex.equivRealProdCLM.symm
    change threeField (Complex.equivRealProdCLM z) = J (Complex.equivRealProdCLM z)
    ext <;> simp [threeField, J, a, sq, he]
    ring
  rw [e]
  have circle := linear_circle simple hr
  rw [det] at circle
  rcases nz.lt_or_gt with neg | pos
  · rwa [Real.sign_of_neg neg, ← Real.sign_of_neg (show a < 0 by unfold a; linarith)]
  · rw [Real.sign_of_pos pos]
    rwa [Real.sign_of_pos (show 0 < a by unfold a; linarith)] at circle

end PhyslibColdAtoms.ZeroMotion
