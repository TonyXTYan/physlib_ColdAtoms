/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Physlib.QuantumMechanics.PlanckConstant
import PhyslibColdAtoms.Scattering.ScatteringLength

/-!
# From two atoms in space to the radial equation

## Overview

Two atoms of mass `m` interact through `V(|x₁ - x₂|)`. When their centre of mass is at rest the wave
is a function of `x₁ - x₂` alone, and for no relative angular momentum it is `u(r)/r`. This file
shows that such a wave solves the two-atom Schrödinger equation in three dimensions when `u` solves
the radial equation `u'' = (mV/ħ² - k²) u`.

## Key results

* `laplacian_radial` : `Δ f(|x|) = f'' + 2f'/r` in three dimensions.
* `laplacian_radialWave` : `Δ (u(r)/r) = W u/r` for a radial wave.
* `ShortRange.potential` : the potential energy `V = ħ²U/m` for atoms of mass `m`.
* `ShortRange.two_atom_equation` : `Ψ(x₁, x₂) = u(r)/r` with `r = |x₁ - x₂|` obeys
  `-ħ²/2m (Δ₁ + Δ₂)Ψ + VΨ = (ħ²k²/m) Ψ` at each point outside the core where `V` is continuous.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter InnerProductSpace Laplacian
open scoped Topology

/-- Physical space. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-! ## A. The Laplacian of a radial function -/

lemma hasFDerivAt_norm {x : Space3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space3 => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  refine h1.congr_fderiv ?_
  ext y
  simp
  field_simp

/-- **Laplacian of a radial function** in three dimensions: `f'' + 2f'/r`. -/
theorem laplacian_radial {f f' : ℝ → ℝ} {f'' : ℝ} {x : Space3} (hx : x ≠ 0)
    (hf : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt f (f' r) r) (hf' : HasDerivAt f' f'' ‖x‖) :
    (Δ fun y : Space3 => f ‖y‖) x = f'' + 2 / ‖x‖ * f' ‖x‖ := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  -- the gradient near `x`
  have h1 : (fderiv ℝ fun y : Space3 => f ‖y‖) =ᶠ[𝓝 x]
      fun y => (f' ‖y‖ * ‖y‖⁻¹) • innerSL ℝ y := by
    filter_upwards [continuous_norm.continuousAt.eventually hf, isOpen_ne.mem_nhds hx] with y hy hy0
    have := hy.comp_hasFDerivAt y (hasFDerivAt_norm hy0)
    rw [show (fun y : Space3 => f ‖y‖) = f ∘ fun y => ‖y‖ from rfl, this.fderiv, smul_smul]
  -- its derivative at `x`
  have h2 : HasDerivAt (fun r => f' r * r⁻¹) (f'' * ‖x‖⁻¹ + f' ‖x‖ * -(‖x‖ ^ 2)⁻¹) ‖x‖ :=
    hf'.mul (hasDerivAt_inv hn)
  have h3 : HasFDerivAt (fun y : Space3 => f' ‖y‖ * ‖y‖⁻¹)
      ((f'' * ‖x‖⁻¹ + f' ‖x‖ * -(‖x‖ ^ 2)⁻¹) • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    h2.comp_hasFDerivAt x (hasFDerivAt_norm hx)
  have h4 := h3.smul (innerSL ℝ (E := Space3)).hasFDerivAt (x := x)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have h5 : ∀ i : Fin 3, iteratedFDeriv ℝ 2 (fun y : Space3 => f ‖y‖) x
      ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] =
      f' ‖x‖ * ‖x‖⁻¹ + (f'' * ‖x‖⁻¹ + f' ‖x‖ * -(‖x‖ ^ 2)⁻¹) * ‖x‖⁻¹ * x i ^ 2 := by
    intro i
    rw [iteratedFDeriv_two_apply, h1.fderiv_eq]
    erw [h4.fderiv]
    have e : ∀ y z : Space3, (innerSL ℝ y) z = inner ℝ y z := fun _ _ => rfl
    simp [e, EuclideanSpace.inner_single_right]
    ring
  simp only [h5]
  have h6 : ∑ i : Fin 3, x i ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, h6, Finset.card_univ,
    Fintype.card_fin]
  simp only [nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The radial equation is the Schrödinger equation**: for a radial wave `u'' = W u`, the function
`u(|x|)/|x|` in space has Laplacian `W(|x|) u(|x|)/|x|`. -/
theorem laplacian_radialWave {W u p : ℝ → ℝ} {M : ℝ} (h : IsRadialWave W u p) (hW : BoundedBy W M)
    {x : Space3} (hx : x ≠ 0) (hc : ContinuousAt W ‖x‖) :
    (Δ fun y : Space3 => u ‖y‖ / ‖y‖) x = W ‖x‖ * (u ‖x‖ / ‖x‖) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt (fun r => u r / r) ((p r * r - u r * 1) / r ^ 2) r := by
    filter_upwards [isOpen_ne.mem_nhds hn] with r hr
    exact (h.hasDerivAt r).div (hasDerivAt_id r) hr
  have h2 : HasDerivAt (fun r => (p r * r - u r * 1) / r ^ 2)
      (((W ‖x‖ * u ‖x‖ * ‖x‖ + p ‖x‖ * 1 - p ‖x‖ * 1) * ‖x‖ ^ 2 -
        (p ‖x‖ * ‖x‖ - u ‖x‖ * 1) * (2 * ‖x‖)) / (‖x‖ ^ 2) ^ 2) ‖x‖ :=
    ((((h.hasDerivAt_slope hW hc).mul (hasDerivAt_id ‖x‖)).sub
      ((h.hasDerivAt ‖x‖).mul_const 1)).div (hasDerivAt_pow 2 ‖x‖) (pow_ne_zero 2 hn)).congr_deriv
      (by simp)
  rw [laplacian_radial (f := fun r => u r / r) hx h1 h2]
  field_simp
  ring

/-! ## B. Two atoms -/

namespace ShortRange

variable (S : ShortRange)

open Constants in
/-- The potential energy `V = ħ²U/m` of two atoms of mass `m` at distance `r`. -/
noncomputable def potential (m r : ℝ) : ℝ := ℏ ^ 2 / m * S.U r

/-- The wave of two atoms with centre of mass at rest and no relative angular momentum:
`Ψ(x₁, x₂) = u(r)/r` with `r = |x₁ - x₂|`. -/
noncomputable def twoAtomWave (k : ℝ) (x₁ x₂ : Space3) : ℝ :=
  S.u k ‖x₁ - x₂‖ / ‖x₁ - x₂‖

lemma twoAtomWave_symm (k : ℝ) (x₁ x₂ : Space3) :
    S.twoAtomWave k x₁ x₂ = S.twoAtomWave k x₂ x₁ := by
  rw [twoAtomWave, twoAtomWave, norm_sub_rev]

/-- Shifting a function shifts its Laplacian. -/
lemma laplacian_shift (g : Space3 → ℝ) (a x : Space3) :
    (Δ fun y => g (y - a)) x = (Δ g) (x - a) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_comp_sub]

lemma laplacian_twoAtomWave (k : ℝ) {x₁ x₂ : Space3} (hx : x₁ ≠ x₂)
    (hc : ContinuousAt S.U ‖x₁ - x₂‖) :
    (Δ fun y => S.twoAtomWave k y x₂) x₁ =
      (S.U ‖x₁ - x₂‖ - k ^ 2) * S.twoAtomWave k x₁ x₂ := by
  have h := laplacian_shift (fun y => S.u k ‖y‖ / ‖y‖) x₂ x₁
  rw [laplacian_radialWave (S.isRadialWave k) (S.coeff_boundedBy k) (sub_ne_zero.2 hx)
    (hc.sub continuousAt_const)] at h
  exact h

open Constants in
/-- **The two-atom Schrödinger equation.** With energy `ħ²k²/m`,
`-ħ²/2m (Δ₁ + Δ₂)Ψ + V(|x₁ - x₂|)Ψ = (ħ²k²/m) Ψ` at every pair of positions outside the core where
`V` is continuous. At the core `Ψ = 0`. -/
theorem two_atom_equation {m : ℝ} (hm : m ≠ 0) (k : ℝ) {x₁ x₂ : Space3} (hx : x₁ ≠ x₂)
    (hc : ContinuousAt S.U ‖x₁ - x₂‖) :
    -(ℏ ^ 2 / (2 * m)) * ((Δ fun y => S.twoAtomWave k y x₂) x₁ +
        (Δ fun y => S.twoAtomWave k x₁ y) x₂) +
      S.potential m ‖x₁ - x₂‖ * S.twoAtomWave k x₁ x₂ =
    ℏ ^ 2 * k ^ 2 / m * S.twoAtomWave k x₁ x₂ := by
  have h2 : (Δ fun y => S.twoAtomWave k x₁ y) x₂ =
      (S.U ‖x₁ - x₂‖ - k ^ 2) * S.twoAtomWave k x₁ x₂ := by
    have e : (fun y => S.twoAtomWave k x₁ y) = fun y => S.twoAtomWave k y x₁ :=
      funext fun y => S.twoAtomWave_symm k x₁ y
    rw [e, S.laplacian_twoAtomWave k hx.symm (by rwa [norm_sub_rev]), S.twoAtomWave_symm k x₂ x₁,
      norm_sub_rev]
  rw [S.laplacian_twoAtomWave k hx hc, h2, potential]
  field_simp
  ring

/-- The two-atom wave vanishes where the hard cores touch. -/
theorem twoAtomWave_core (k : ℝ) {x₁ x₂ : Space3} (h : ‖x₁ - x₂‖ = S.core) :
    S.twoAtomWave k x₁ x₂ = 0 := by
  rw [twoAtomWave, h, u_core, zero_div]

end ShortRange

end PhyslibColdAtoms.Scattering
