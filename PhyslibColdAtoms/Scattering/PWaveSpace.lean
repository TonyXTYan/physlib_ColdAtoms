/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PWave

/-!
# The p-wave in space

## Overview

`PWave.lean` solves the radial equation `(r⁴v')' = r⁴(U - k²)v`. Here `ψ(x) = (x·e) v(|x|)` is
shown to solve the Schrödinger equation of two atoms in space, for any two masses, and to change
sign when the atoms are exchanged, as the wave of two identical fermions must.

## Key results

* `laplacian_inner_mul_radial` : `Δ((x·e) g(|x|)) = (x·e)(g'' + 4g'/r)` in three dimensions.
* `ShortRange.laplacian_pWave` : `Δψ = (U - k²)ψ`.
* `ShortRange.p_wave_equation` : two atoms with total momentum `ħK` in this wave have the energy
  `ħ²K²/2M + ħ²k²/2m_r`.
* `ShortRange.pairPWave_swap` : for equal masses the wave changes sign under exchange.
-/

namespace PhyslibColdAtoms.Scattering

open Set Filter Constants InnerProductSpace Laplacian
open scoped Topology

/-- **`(x·e) g(|x|)`** is twice differentiable where `g` is, and
`Δ((x·e) g(|x|)) = (x·e)(g'' + 4g'/r)` in three dimensions. -/
theorem laplacian_inner_mul_radial (e : Space3) {g g' : ℝ → ℝ} {g'' : ℝ} {x : Space3} (hx : x ≠ 0)
    (hg : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt g (g' r) r) (hg' : HasDerivAt g' g'' ‖x‖) :
    TwiceDiffAt (fun y : Space3 => inner ℝ e y * g ‖y‖) x ∧
      (Δ fun y : Space3 => inner ℝ e y * g ‖y‖) x =
        inner ℝ e x * (g'' + 4 / ‖x‖ * g' ‖x‖) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  -- the gradient near `x`
  have h0 : ∀ᶠ y in 𝓝 x, HasFDerivAt (fun y : Space3 => inner ℝ e y * g ‖y‖)
      ((inner ℝ e y * (g' ‖y‖ * ‖y‖⁻¹)) • innerSL ℝ y + g ‖y‖ • innerSL ℝ e) y := by
    filter_upwards [continuous_norm.continuousAt.eventually hg, isOpen_ne.mem_nhds hx] with y hy hy0
    have h1 := ((innerSL ℝ e).hasFDerivAt (x := y)).mul
      (hy.comp_hasFDerivAt y (hasFDerivAt_norm hy0))
    refine h1.congr_fderiv ?_
    simp only [smul_smul]
    rfl
  -- its derivative at `x`
  have h2 : HasDerivAt (fun r => g' r * r⁻¹) (g'' * ‖x‖⁻¹ + g' ‖x‖ * -(‖x‖ ^ 2)⁻¹) ‖x‖ :=
    hg'.mul (hasDerivAt_inv hn)
  have h3 : HasFDerivAt (fun y : Space3 => g' ‖y‖ * ‖y‖⁻¹)
      ((g'' * ‖x‖⁻¹ + g' ‖x‖ * -(‖x‖ ^ 2)⁻¹) • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    h2.comp_hasFDerivAt x (hasFDerivAt_norm hx)
  have h4 : HasFDerivAt (fun y : Space3 => g ‖y‖) (g' ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    hg.self_of_nhds.comp_hasFDerivAt x (hasFDerivAt_norm hx)
  have h5 := ((((innerSL ℝ e).hasFDerivAt (x := x)).mul h3).smul
    (innerSL ℝ (E := Space3)).hasFDerivAt (x := x)).add (h4.smul_const (innerSL ℝ e))
  have h6 : HasFDerivAt (fun y : Space3 =>
      (inner ℝ e y * (g' ‖y‖ * ‖y‖⁻¹)) • innerSL ℝ y + g ‖y‖ • innerSL ℝ e) _ x := h5
  have hev : (fderiv ℝ fun y : Space3 => inner ℝ e y * g ‖y‖) =ᶠ[𝓝 x] fun y =>
      (inner ℝ e y * (g' ‖y‖ * ‖y‖⁻¹)) • innerSL ℝ y + g ‖y‖ • innerSL ℝ e :=
    h0.mono fun y hy => hy.fderiv
  refine ⟨⟨h0.mono fun y hy => hy.differentiableAt,
    h6.differentiableAt.congr_of_eventuallyEq hev⟩, ?_⟩
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  set q := g'' * ‖x‖⁻¹ + g' ‖x‖ * -(‖x‖ ^ 2)⁻¹ with hq
  have h7 : ∀ i : Fin 3, iteratedFDeriv ℝ 2 (fun y : Space3 => inner ℝ e y * g ‖y‖) x
      ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] =
      inner ℝ e x * (g' ‖x‖ * ‖x‖⁻¹) + inner ℝ e x * (q * ‖x‖⁻¹) * x i ^ 2 +
        2 * (g' ‖x‖ * ‖x‖⁻¹) * (e i * x i) := by
    intro i
    rw [iteratedFDeriv_two_apply, hev.fderiv_eq, h6.fderiv]
    have e : ∀ y z : Space3, (innerSL ℝ y) z = inner ℝ y z := fun _ _ => rfl
    simp [e, EuclideanSpace.inner_single_right]
    ring
  simp only [h7]
  have h8 : ∑ i : Fin 3, x i ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have h9 : ∑ i : Fin 3, e i * x i = inner ℝ e x := by
    rw [PiLp.inner_apply]; simp [mul_comm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
    ← Finset.mul_sum, h8, h9, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, hq]
  push_cast
  field_simp
  ring

namespace ShortRange

variable (S : ShortRange)

/-- **The p-wave solves the equation of the relative motion**: `Δψ = (U - k²)ψ` for
`ψ = (x·e)v(|x|)`, at every point outside the core where the potential is continuous. -/
theorem laplacian_pWave (e : Space3) (k : ℝ) {x : Space3} (hx : x ≠ 0) (hcx : S.core < ‖x‖)
    (hc : ContinuousAt S.U ‖x‖) :
    TwiceDiffAt (fun y : Space3 => inner ℝ e y * S.pWave k ‖y‖) x ∧
      (Δ fun y : Space3 => inner ℝ e y * S.pWave k ‖y‖) x =
        S.coeff k ‖x‖ * (inner ℝ e x * S.pWave k ‖x‖) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt (S.pWave k) (S.pFlux k r / r ^ 4) r := by
    filter_upwards [lt_mem_nhds hcx] with r hr using S.hasDerivAt_pWave k hr.le
  have h2 := (S.hasDerivAt_pFlux k hc).div (hasDerivAt_pow 4 ‖x‖) (pow_ne_zero 4 hn)
  obtain ⟨a, b⟩ := laplacian_inner_mul_radial e hx h1 h2
  refine ⟨a, b.trans ?_⟩
  field_simp
  push_cast
  ring

/-- The wave `e^{iK·X} (x·e) v(|x|)` of two atoms with total momentum `ħK` and one unit of relative
angular momentum. -/
noncomputable def pairPWave (m₁ m₂ : ℝ) (K e : Space3) (k : ℝ) (x₁ x₂ : Space3) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ K (centre m₁ m₂ x₁ x₂) : ℝ)) *
    (inner ℝ e (x₁ - x₂) * S.pWave k ‖x₁ - x₂‖ : ℝ)

/-- **For two atoms of equal mass the p-wave changes sign under exchange**: it is a wave of
identical fermions. -/
theorem pairPWave_swap (m : ℝ) (K e : Space3) (k : ℝ) (x₁ x₂ : Space3) :
    S.pairPWave m m K e k x₂ x₁ = -S.pairPWave m m K e k x₁ x₂ := by
  rw [pairPWave, pairPWave, centre_swap, ← neg_sub x₁ x₂, norm_neg, inner_neg_right]
  push_cast
  ring

/-- **The Schrödinger equation of two atoms in the p-wave**, for any two masses:
`(-ħ²Δ₁/2m₁ - ħ²Δ₂/2m₂ + V)Ψ = (ħ²K²/2M + ħ²k²/2m_r)Ψ`. -/
theorem p_wave_equation {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (K e : Space3) (k : ℝ)
    {x₁ x₂ : Space3} (hx : x₁ ≠ x₂) (hcx : S.core < ‖x₁ - x₂‖)
    (hc : ContinuousAt S.U ‖x₁ - x₂‖) :
    -(ℏ ^ 2 / (2 * m₁) : ℝ) * (Δ fun y => S.pairPWave m₁ m₂ K e k y x₂) x₁ -
        (ℏ ^ 2 / (2 * m₂) : ℝ) * (Δ fun y => S.pairPWave m₁ m₂ K e k x₁ y) x₂ +
        S.speciesPotential m₁ m₂ ‖x₁ - x₂‖ * S.pairPWave m₁ m₂ K e k x₁ x₂ =
      (ℏ ^ 2 * ‖K‖ ^ 2 / (2 * (m₁ + m₂)) + ℏ ^ 2 * k ^ 2 / (2 * reducedMass m₁ m₂) : ℝ) *
        S.pairPWave m₁ m₂ K e k x₁ x₂ := by
  obtain ⟨hψ, hΔ⟩ := S.laplacian_pWave e k (sub_ne_zero.2 hx) hcx hc
  have hm := (reducedMass_pos h₁ h₂).ne'
  have hM := (add_pos h₁ h₂).ne'
  have hψ' : TwiceDiffAt (fun y : Space3 => ((inner ℝ e y * S.pWave k ‖y‖ : ℝ) : ℂ)) (x₁ - x₂) :=
    hψ.clm Complex.ofRealCLM
  simp only [pairPWave]
  refine schroedinger_product (ħ := (ℏ : ℝ)) (V := S.speciesPotential m₁ m₂ ‖x₁ - x₂‖)
    (Ec := ℏ ^ 2 * ‖K‖ ^ 2 / (2 * (m₁ + m₂)))
    (Er := ℏ ^ 2 * k ^ 2 / (2 * reducedMass m₁ m₂))
    (χ := fun X : Space3 => Complex.exp (Complex.I * (inner ℝ K X : ℝ)))
    (ψ := fun y : Space3 => ((inner ℝ e y * S.pWave k ‖y‖ : ℝ) : ℂ))
    h₁ h₂ (laplacian_planeWave K _).1 hψ' ?_ ?_
  · rw [(laplacian_planeWave K _).2, ← mul_assoc]
    congr 1
    push_cast
    ring
  · have e' : (Δ fun y : Space3 => ((inner ℝ e y * S.pWave k ‖y‖ : ℝ) : ℂ)) (x₁ - x₂) =
        ((S.coeff k ‖x₁ - x₂‖ * (inner ℝ e (x₁ - x₂) * S.pWave k ‖x₁ - x₂‖) : ℝ) : ℂ) := by
      rw [← hΔ]
      exact laplacian_clm Complex.ofRealCLM hψ
    rw [e']
    norm_cast
    rw [speciesPotential, coeff]
    field_simp
    ring

end ShortRange

end PhyslibColdAtoms.Scattering
