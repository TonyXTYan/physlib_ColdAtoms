/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.Examples
import PhyslibColdAtoms.Scattering.ReducedMass

/-!
# One potential, different masses

## Overview

Two isotopes of an element interact with a third atom, and with each other, through nearly the same
potential `V(r)`: the electrons do not notice the mass of the nucleus. What enters the radial
equation is `U = 2m_r V/ħ²`, so a change of the reduced mass multiplies `U` by a number and changes
the scattering length. This file says how.

## Key results

* `ShortRange.sub_scatteringLength` : for two potentials with the same core and range,
  `u₁'(R) u₂'(R) (a₂ - a₁) = ∫ (U₂ - U₁) u₁ u₂ dr`, with the zero-energy waves `u₁`, `u₂`.
* `ShortRange.scatteringLength_mono` : a stronger repulsion has a larger scattering length.
* `ShortRange.speciesPotential_massScale` : `S.massScale` is the same potential energy for another
  reduced mass.
* `ShortRange.scatteringLength_massScale_mono` : **for a repulsive potential the scattering length
  grows with the reduced mass**; `hardSphere_massScale` : for hard spheres it does not change.

That `V` is the same for all isotopes is the Born-Oppenheimer approximation, a hypothesis here.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Constants
open scoped Topology

/-- **Two radial waves compared**: `(u₁p₂ - p₁u₂)(b) - (u₁p₂ - p₁u₂)(a) = ∫ₐᵇ (W₂ - W₁) u₁ u₂`. -/
theorem IsRadialWave.wronskian {W₁ W₂ u₁ p₁ u₂ p₂ : ℝ → ℝ} {M₁ M₂ : ℝ} (h₁ : IsRadialWave W₁ u₁ p₁)
    (h₂ : IsRadialWave W₂ u₂ p₂) (hW₁ : BoundedBy W₁ M₁) (hW₂ : BoundedBy W₂ M₂) (a b : ℝ) :
    (u₁ b * p₂ b - p₁ b * u₂ b) - (u₁ a * p₂ a - p₁ a * u₂ a) =
      ∫ s in a..b, (W₂ s - W₁ s) * (u₁ s * u₂ s) := by
  -- `∫ u (W v)` by parts, for `v'' = W v` and `u' = p`
  have key : ∀ {W v q u p : ℝ → ℝ} {M : ℝ}, IsRadialWave W v q → BoundedBy W M →
      (∀ r, HasDerivAt u (p r) r) → Continuous p →
      ∫ s in a..b, u s * (W s * v s) = u b * q b - u a * q a - ∫ s in a..b, p s * q s := by
    intro W v q u p M h hW hu hp
    have hi := hW.intervalIntegrable_mul h.continuous a b
    have hq : q = fun r => q a + ∫ s in a..r, W s * v s := funext (h.slope_eq a)
    have ac1 : AbsolutelyContinuousOnInterval u a b := by
      have h1 := (hp.intervalIntegrable a b).absolutelyContinuousOnInterval_intervalIntegral
        (c := a) left_mem_uIcc
      have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => u a) a b :=
        ((LipschitzWith.const (u a)).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
      have e : u = fun r => u a + ∫ s in a..r, p s := funext fun r => by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu x)
          (hp.intervalIntegrable a r)]
        ring
      rw [e]
      exact h2.add h1
    have ac2 : AbsolutelyContinuousOnInterval q a b := by
      have h1 := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
      have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => q a) a b :=
        ((LipschitzWith.const (q a)).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
      rw [hq]
      exact h2.add h1
    have h3 := ac1.integral_mul_deriv_eq_deriv_mul ac2
    have h4 : ∫ s in a..b, u s * deriv q s = ∫ s in a..b, u s * (W s * v s) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hi.ae_hasDerivAt_integral] with s hs hs'
      have := (hs (uIoc_subset_uIcc hs') a left_mem_uIcc).const_add (q a)
      rw [← hq] at this
      rw [this.deriv]
    have h5 : ∫ s in a..b, deriv u s * q s = ∫ s in a..b, p s * q s := by
      simp only [(hu _).deriv]
    rw [← h4, h3, h5]
  have k1 := key h₂ hW₂ h₁.hasDerivAt (h₁.continuous_slope hW₁)
  have k2 := key h₁ hW₁ h₂.hasDerivAt (h₂.continuous_slope hW₂)
  have i1 : IntervalIntegrable (fun s => u₁ s * (W₂ s * u₂ s)) volume a b := by
    refine (hW₂.intervalIntegrable_mul (h₁.continuous.mul h₂.continuous) a b).congr fun s _ => ?_
    simp only [Pi.mul_apply]; ring
  have i2 : IntervalIntegrable (fun s => u₂ s * (W₁ s * u₁ s)) volume a b := by
    refine (hW₁.intervalIntegrable_mul (h₁.continuous.mul h₂.continuous) a b).congr fun s _ => ?_
    simp only [Pi.mul_apply]; ring
  have e : ∀ s, (W₂ s - W₁ s) * (u₁ s * u₂ s) =
      u₁ s * (W₂ s * u₂ s) - u₂ s * (W₁ s * u₁ s) := fun s => by ring
  simp only [e]
  rw [intervalIntegral.integral_sub i1 i2, k1, k2]
  have e2 : ∫ s in a..b, p₂ s * p₁ s = ∫ s in a..b, p₁ s * p₂ s := by simp only [mul_comm]
  rw [e2]
  ring

namespace ShortRange

variable (S T : ShortRange)

/-- **How the scattering length depends on the potential.** For two potentials with the same core
and range, both away from a resonance,
`u₁'(R) u₂'(R) (a₂ - a₁) = ∫ (U₂ - U₁) u₁ u₂ dr` with the zero-energy waves. -/
theorem sub_scatteringLength (hc : T.core = S.core) (hR : T.range = S.range)
    (hS : S.p 0 S.range ≠ 0) (hT : T.p 0 S.range ≠ 0) :
    S.p 0 S.range * T.p 0 S.range * (T.scatteringLength - S.scatteringLength) =
      ∫ s in S.core..S.range, (T.U s - S.U s) * (S.u 0 s * T.u 0 s) := by
  have h := (S.isRadialWave 0).wronskian (T.isRadialWave 0) (S.coeff_boundedBy 0)
    (T.coeff_boundedBy 0) S.core S.range
  have h0 : T.u 0 S.core = 0 := by rw [← hc]; exact T.u_core 0
  simp only [coeff_zero, u_core, h0, zero_mul, mul_zero, sub_zero] at h
  rw [← h, scatteringLength, scatteringLength, hR]
  field_simp
  ring

/-- **A stronger repulsion has a larger scattering length.** -/
theorem scatteringLength_mono (hc : T.core = S.core) (hR : T.range = S.range)
    (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) (hST : ∀ r, S.core ≤ r → S.U r ≤ T.U r) :
    S.scatteringLength ≤ T.scatteringLength := by
  have hT : ∀ r, T.core ≤ r → 0 ≤ T.U r := fun r hr => by
    rw [hc] at hr; exact (hU r hr).trans (hST r hr)
  have p1 := zero_lt_one.trans_le (S.one_le_p hU S.core_le)
  have p2 := zero_lt_one.trans_le (T.one_le_p hT (hc ▸ S.core_le : T.core ≤ S.range))
  have h := S.sub_scatteringLength T hc hR p1.ne' p2.ne'
  have h1 : 0 ≤ ∫ s in S.core..S.range, (T.U s - S.U s) * (S.u 0 s * T.u 0 s) := by
    refine intervalIntegral.integral_nonneg S.core_le fun s hs => ?_
    have u1 := (sub_nonneg.2 hs.1).trans (S.le_u hU hs.1)
    have u2 := (sub_nonneg.2 (hc ▸ hs.1 : T.core ≤ s)).trans (T.le_u hT (hc ▸ hs.1))
    exact mul_nonneg (sub_nonneg.2 (hST s hs.1)) (mul_nonneg u1 u2)
  rw [← h] at h1
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h1 (mul_pos p1 p2))

/-- The potential `U = 2m_r V/ħ²` of a pair with reduced mass `μ`, written for the same potential
energy `V` and the reduced mass `μ'`. -/
noncomputable def massScale (μ μ' : ℝ) : ShortRange := S.scale (μ' / μ)

/-- **It is the same potential energy**: `S` for the atoms `m₁`, `m₂` and its rescaled version for
the atoms `m₃`, `m₄` have the same `V(r)`. -/
theorem speciesPotential_massScale {m₁ m₂ m₃ m₄ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (h₄ : 0 < m₄) : (S.massScale (reducedMass m₁ m₂) (reducedMass m₃ m₄)).speciesPotential m₃ m₄ =
      S.speciesPotential m₁ m₂ := by
  have hm := (reducedMass_pos h₁ h₂).ne'
  have hm' := (reducedMass_pos h₃ h₄).ne'
  ext r
  simp only [speciesPotential, massScale, scale_U]
  field_simp

/-- **For a repulsive potential the scattering length grows with the reduced mass.** -/
theorem scatteringLength_massScale_mono (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {μ μ₁ μ₂ : ℝ}
    (hμ : 0 < μ) (h₁ : 0 ≤ μ₁) (h : μ₁ ≤ μ₂) :
    (S.massScale μ μ₁).scatteringLength ≤ (S.massScale μ μ₂).scatteringLength := by
  refine scatteringLength_mono _ _ rfl rfl (fun r hr => ?_) fun r hr => ?_
  · exact mul_nonneg (div_nonneg h₁ hμ.le) (hU r hr)
  · exact mul_le_mul_of_nonneg_right (by gcongr) (hU r hr)

end ShortRange

/-- **Hard spheres do not notice the mass**: `a = R` for every reduced mass. -/
theorem hardSphere_massScale {R : ℝ} (hR : 0 ≤ R) (μ μ' : ℝ) :
    ((hardSphere R hR).massScale μ μ').scatteringLength = R := by
  have h : ((hardSphere R hR).massScale μ μ').u 0 R = 0 :=
    ((hardSphere R hR).massScale μ μ').u_core 0
  change R - ((hardSphere R hR).massScale μ μ').u 0 R / _ = R
  rw [h, zero_div, sub_zero]

end PhyslibColdAtoms.Scattering
