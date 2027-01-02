/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DensityOfStates
import PhyslibColdAtoms.Scattering.ReducedMass
import PhyslibColdAtoms.Scattering.HigherWaves
import PhyslibQuantumMechanics.Dynamics.ThresholdRate

/-!
# The collision rate of two distinguishable atoms

## Overview

Start with the leading transition probability to a final plane wave. Integrate over
the outgoing relative wave vector at fixed total momentum, with one internal channel.
Dividing by the observation time gives a rate. The density of states and Fermi's
golden rule evaluate its limit. For a contact interaction of strength g = 2πħ²a/μ,
the factor (g/Ω)² combines with the density to give 4πa² times the incident flux v/Ω.

## Key results

* `rate_eq_firstRate` changes variables from wave vector to energy.
* `tendsto_contact_rate` only needs the contact strength at the incident energy.
* `tendsto_pairRate` gives 4πa²v/Ω and `tendsto_rate_per_flux` recovers 4πa².
* `pairRate_error_le` bounds the error uniformly in the incident wave number.
* `flux_error_le` and `tendsto_rate_per_flux_of_energy_time` allow the incident
  energy to decrease as the observation time grows.
* `tendsto_crossSection_sub_rate` compares the result with every partial wave.
  `hardSphere_comparison` verifies the extra scattering hypotheses for a hard sphere.
* `tendsto_targetRate` gives nσv for additive rates at a common relative speed.

## Hypotheses

The masses and the volume are positive. Count distinguishable particles with empty
outgoing modes. Use Ω d³k/(2π)³ for the continuum of final states and keep only the
leading perturbative probability. There is no long-time limit of the exact finite-box
dynamics here. The scattering length enters through the low-energy contact model.
-/

namespace PhyslibColdAtoms.Scattering.RelativeStates

open Bogoliubov (kinetic)
open Constants Filter MeasureTheory Real Set
open PhyslibQuantumMechanics.Dynamics.Transitions
open scoped Topology

noncomputable section

variable {μ Ω k m₁ m₂ C : ℝ} {M : ℝ → ℂ}

/-! ## From the outgoing wave vector to energy -/

/-- Leading probability to one mode of outgoing wave number k. -/
def modeProbability (μ E₀ : ℝ) (M : ℝ → ℂ) (t k : ℝ) : ℝ :=
  firstProbability ℏ t (kinetic μ k - E₀) (‖M (kinetic μ k)‖ ^ 2)

/-- Integrate the leading transition probability over outgoing wave vectors,
then divide by time. The matrix element M may depend on the outgoing energy. -/
def rate (μ Ω E₀ : ℝ) (M : ℝ → ℂ) (t : ℝ) : ℝ :=
  Ω / (2 * π) ^ 3 * (∫ K : Space3, modeProbability μ E₀ M t ‖K‖) / t

/-- The three-dimensional integral has the spectral weight ρ(E) |M(E)|². -/
theorem rate_eq_firstRate (hμ : 0 < μ) (Ω E₀ : ℝ) (M : ℝ → ℂ) :
    rate μ Ω E₀ M = firstRate ℏ E₀ (fun E => density μ Ω E * ‖M E‖ ^ 2) := by
  funext t
  unfold rate modeProbability firstRate
  rw [← integral_density hμ Ω (fun E => firstProbability ℏ t (E - E₀) (‖M E‖ ^ 2))]
  simp only [firstProbability, mul_assoc]

/-- A bounded matrix element suffices even though the density itself is unbounded. -/
theorem integrable_weight (hμ : 0 < μ) (Ω : ℝ) (hm : Measurable M) (hb : ∀ E, ‖M E‖ ≤ C) :
    Integrable (fun E => density μ Ω E * ‖M E‖ ^ 2 / (1 + E ^ 2)) := by
  have hi := (integrable_sqrt_div_one_add_sq.const_mul (density μ Ω 1)).mul_bdd
    (hm.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun E => show ‖‖M E‖ ^ 2‖ ≤ C ^ 2 by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb E) 2)
  refine hi.congr (ae_of_all _ fun E => ?_)
  dsimp only
  rw [density_eq_sqrt hμ Ω E]
  ring

/-- The outgoing wave vector integral is absolutely convergent at every finite time. -/
theorem integrable_probability (hμ : 0 < μ) (hΩ : 0 < Ω) (E₀ t : ℝ)
    (hm : Measurable M) (hb : ∀ E, ‖M E‖ ≤ C) :
    Integrable (fun K : Space3 => modeProbability μ E₀ M t ‖K‖) := by
  apply (integrable_density_iff hμ hΩ
    (fun E => firstProbability ℏ t (E - E₀) (‖M E‖ ^ 2))).mp
  simpa only [firstProbability, mul_assoc] using
    integrable_firstProbability_of_weighted ℏ t E₀ (integrable_weight hμ Ω hm hb)

/-- **Golden rule in three dimensions.** Only the matrix element at the incident
energy enters the limit. Continuity is needed there alone. -/
theorem tendsto_rate (hμ : 0 < μ) (Ω E₀ : ℝ) (hm : Measurable M)
    (hb : ∀ E, ‖M E‖ ≤ C) (hc : ContinuousAt M E₀) :
    Tendsto (rate μ Ω E₀ M) atTop (𝓝 (2 * π / ℏ * (density μ Ω E₀ * ‖M E₀‖ ^ 2))) := by
  rw [rate_eq_firstRate hμ]
  exact tendsto_firstRate_of_weighted ℏ_pos
    ((continuous_density μ Ω).measurable.mul (hm.norm.pow_const 2))
    (integrable_weight hμ Ω hm hb) ((continuous_density μ Ω).continuousAt.mul (hc.norm.pow 2))

/-! ## The contact interaction -/

/-- Relative speed for wave number k. -/
def speed (μ k : ℝ) : ℝ := ℏ * k / μ

/-- The leading rate for a pair, using the constant matrix element g/Ω. -/
def pairRate (m₁ m₂ a Ω k : ℝ) : ℝ → ℝ :=
  rate (reducedMass m₁ m₂) Ω (kinetic (reducedMass m₁ m₂) k)
    (fun _ => (speciesCoupling m₁ m₂ a / Ω : ℝ))

private theorem on_shell (hμ : 0 < reducedMass m₁ m₂) (a : ℝ) (hΩ : 0 < Ω) (hk : 0 ≤ k) :
    2 * π / ℏ * (density (reducedMass m₁ m₂) Ω (kinetic (reducedMass m₁ m₂) k) *
      (speciesCoupling m₁ m₂ a / Ω) ^ 2) =
      4 * π * a ^ 2 * speed (reducedMass m₁ m₂) k / Ω := by
  rw [density_kinetic hμ Ω hk, speciesCoupling, speed]
  field_simp
  ring

/-- **One pair, one channel.** The on-shell value |M|² = (g/Ω)² suffices.
The matrix element away from that energy need only be bounded and measurable. -/
theorem tendsto_contact_rate (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω)
    (hk : 0 ≤ k) (hm : Measurable M) (hb : ∀ E, ‖M E‖ ≤ C)
    (hc : ContinuousAt M (kinetic (reducedMass m₁ m₂) k))
    (hs : ‖M (kinetic (reducedMass m₁ m₂) k)‖ ^ 2 = (speciesCoupling m₁ m₂ a / Ω) ^ 2) :
    Tendsto (rate (reducedMass m₁ m₂) Ω (kinetic (reducedMass m₁ m₂) k) M) atTop
      (𝓝 (4 * π * a ^ 2 * speed (reducedMass m₁ m₂) k / Ω)) := by
  have hμ := reducedMass_pos h₁ h₂
  have h := tendsto_rate hμ Ω _ hm hb hc
  rwa [hs, on_shell hμ a hΩ hk] at h

/-- **The per-pair rate is 4πa²v/Ω.** This includes the zero limit at threshold. -/
theorem tendsto_pairRate (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω) (hk : 0 ≤ k) :
    Tendsto (pairRate m₁ m₂ a Ω k) atTop
      (𝓝 (4 * π * a ^ 2 * speed (reducedMass m₁ m₂) k / Ω)) := by
  refine tendsto_contact_rate h₁ h₂ a hΩ hk measurable_const (fun _ => le_rfl) continuousAt_const ?_
  rw [Complex.norm_real, norm_eq_abs, sq_abs]

/-- **Finite observation time.** The same bound works at every incoming wave
number k, including zero. The coefficient of √E in the spectral weight is D. -/
theorem pairRate_error_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω)
    (hk : 0 ≤ k) {t : ℝ} (ht : 0 < t) :
    let D := density (reducedMass m₁ m₂) Ω 1 * (speciesCoupling m₁ m₂ a / Ω) ^ 2
    |pairRate m₁ m₂ a Ω k t - 4 * π * a ^ 2 * speed (reducedMass m₁ m₂) k / Ω| ≤
      12 * D / ℏ * √(2 * ℏ / t) := by
  intro D
  have hμ := reducedMass_pos h₁ h₂
  have hD : 0 ≤ D := mul_nonneg (density_pos hμ hΩ zero_lt_one).le (sq_nonneg _)
  have h (E : ℝ) :
      density (reducedMass m₁ m₂) Ω E * (speciesCoupling m₁ m₂ a / Ω) ^ 2 = D * √(E - 0) := by
    rw [density_eq_sqrt hμ Ω E, sub_zero]
    unfold D
    ring
  rw [pairRate, rate_eq_firstRate hμ, ← on_shell hμ a hΩ hk]
  simp_rw [Complex.norm_real, norm_eq_abs, sq_abs, h]
  exact firstRate_sqrt_error_le ℏ_pos ht _ 0 hD

/-- **Rate divided by incident flux** for a non-stationary pair. -/
theorem tendsto_rate_per_flux (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω)
    (hk : 0 < k) :
    Tendsto (fun t => pairRate m₁ m₂ a Ω k t / (speed (reducedMass m₁ m₂) k / Ω))
      atTop (𝓝 (4 * π * a ^ 2)) := by
  have hμ := reducedMass_pos h₁ h₂
  have hv : 0 < speed (reducedMass m₁ m₂) k := by
    have := ℏ_pos
    unfold speed
    positivity
  convert (tendsto_pairRate h₁ h₂ a hΩ hk.le).div_const (speed (reducedMass m₁ m₂) k / Ω) using 2
  field_simp

/-- **Resolving a nonzero energy.** The absolute error in the cross section
inferred from the rate is bounded by 24a²√(2ħ/(Et)). Dividing by the flux
requires a strictly positive wave number. -/
theorem flux_error_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω)
    (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    |pairRate m₁ m₂ a Ω k t / (speed (reducedMass m₁ m₂) k / Ω) - 4 * π * a ^ 2| ≤
      24 * a ^ 2 * √(2 * ℏ / (kinetic (reducedMass m₁ m₂) k * t)) := by
  let μ := reducedMass m₁ m₂
  let E := kinetic μ k
  let D := density μ Ω 1 * (speciesCoupling m₁ m₂ a / Ω) ^ 2
  have hμ : 0 < μ := reducedMass_pos h₁ h₂
  have hE : 0 < E := Bogoliubov.kinetic_pos hμ hk.ne'
  have := ℏ_pos
  have hf : 0 < speed μ k / Ω := by
    unfold speed
    positivity
  have hD : 2 * π / ℏ * (D * √E) = 4 * π * a ^ 2 * speed μ k / Ω := by
    rw [← on_shell hμ a hΩ hk.le, density_eq_sqrt hμ]
    unfold D E
    ring
  rw [div_sub' hf.ne', abs_div, abs_of_pos hf, div_le_iff₀ hf,
    show speed μ k / Ω * (4 * π * a ^ 2) = 4 * π * a ^ 2 * speed μ k / Ω by ring]
  refine (pairRate_error_le h₁ h₂ a hΩ hk.le ht).trans_eq ?_
  calc
    12 * D / ℏ * √(2 * ℏ / t) =
        6 / π * √(2 * ℏ / (E * t)) * (2 * π / ℏ * (D * √E)) := by
      rw [sqrt_div (by positivity), sqrt_div (by positivity), sqrt_mul hE.le]
      field_simp
      ring
    _ = _ := by
      rw [hD]
      unfold E μ
      field_simp
      ring

/-- **A joint limit.** Even if the beam slows down as t grows, the cross section
tends to 4πa² provided E(t)t grows without bound. -/
theorem tendsto_rate_per_flux_of_energy_time (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω)
    {k : ℝ → ℝ} (hk : ∀ᶠ t in atTop, 0 < k t)
    (hEt : Tendsto (fun t => kinetic (reducedMass m₁ m₂) (k t) * t) atTop atTop) :
    Tendsto (fun t => pairRate m₁ m₂ a Ω (k t) t / (speed (reducedMass m₁ m₂) (k t) / Ω))
      atTop (𝓝 (4 * π * a ^ 2)) := by
  have h := ((tendsto_const_nhds (x := 2 * (ℏ : ℝ))).div_atTop hEt).sqrt.const_mul (24 * a ^ 2)
  rw [sqrt_zero, mul_zero] at h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h)
  filter_upwards [hk, eventually_gt_atTop 0] with t hkt ht
  rw [Real.norm_eq_abs]
  exact flux_error_le h₁ h₂ a hΩ hkt ht

/-- A sharp upper energy cut-off above the incident energy gives the same limit.
This permits a finite bandwidth for the effective contact interaction. -/
theorem tendsto_cutoff (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω) (hk : 0 ≤ k)
    {Λ : ℝ} (hΛ : kinetic (reducedMass m₁ m₂) k < Λ) :
    Tendsto (rate (reducedMass m₁ m₂) Ω (kinetic (reducedMass m₁ m₂) k)
      ((Iio Λ).indicator (fun _ => (speciesCoupling m₁ m₂ a / Ω : ℝ) : ℝ → ℂ))) atTop
      (𝓝 (4 * π * a ^ 2 * speed (reducedMass m₁ m₂) k / Ω)) := by
  let z : ℂ := (speciesCoupling m₁ m₂ a / Ω : ℝ)
  refine tendsto_contact_rate h₁ h₂ a hΩ hk (C := ‖z‖)
    (measurable_const.indicator measurableSet_Iio) ?_ ?_ ?_
  · intro E
    change ‖(Iio Λ).indicator (fun _ => z) E‖ ≤ ‖z‖
    by_cases h : E ∈ Iio Λ <;> simp [h]
  · refine (continuousAt_const (y := z)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hΛ] with E hE
    exact indicator_of_mem hE _
  · rw [indicator_of_mem (mem_Iio.mpr hΛ), Complex.norm_real, norm_eq_abs, sq_abs]

/-! ## Comparison with scattering waves -/

/-- **Agreement at low energy.** The cross section from every partial wave
approaches the rate per flux from the contact model. First take the long-time
limit of the leading transition rate at each positive k, then send k to zero.
The hypotheses on the higher waves and resonances are those of the scattering theorem. -/
theorem tendsto_crossSection_sub_rate {S : ShortRange} {e : Space3}
    (hR : 0 < S.range) (he : ‖e‖ = 1)
    (hg : ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ l, 1 < l → S.GrowsAtEdge l k)
    (hp : S.p 0 S.range ≠ 0) (hA : S.pFar ≠ 0)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hΩ : 0 < Ω) :
    Tendsto (fun k => totalCrossSection (S.fullAmplitude k e) -
      limUnder atTop (fun t => pairRate m₁ m₂ S.scatteringLength Ω k t /
        (speed (reducedMass m₁ m₂) k / Ω))) (𝓝[>] 0) (𝓝 0) := by
  have h := (ShortRange.tendsto_crossSection_all_waves hR he hg hp hA).1
  have h' := h.sub_const (4 * π * S.scatteringLength ^ 2)
  rw [sub_self] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [(tendsto_rate_per_flux h₁ h₂ S.scatteringLength hΩ hk).limUnder_eq]

/-- A hard sphere satisfies the comparison hypotheses at every positive radius.
Use its radius for the scattering length in the contact model. -/
theorem hardSphere_comparison {R : ℝ} (hR : 0 < R) {e : Space3} (he : ‖e‖ = 1)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hΩ : 0 < Ω) :
    Tendsto (fun k => totalCrossSection ((hardSphere R hR.le).fullAmplitude k e) -
      limUnder atTop (fun t => pairRate m₁ m₂ R Ω k t /
        (speed (reducedMass m₁ m₂) k / Ω))) (𝓝[>] 0) (𝓝 0) := by
  have hg : ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ l, 1 < l → (hardSphere R hR.le).GrowsAtEdge l k := by
    filter_upwards [ShortRange.eventually_small (S := hardSphere R hR.le) hR] with k hk l hl
    exact hardSphere_growsAtEdge hR.le hl.le hk.1.le hk.2
  have hp : (hardSphere R hR.le).p 0 R ≠ 0 := by rw [hardSphere_p]; exact one_ne_zero
  simpa only [hardSphere_scatteringLength] using tendsto_crossSection_sub_rate
    hR he hg hp (hardSphere_scatteringVolume hR).1 h₁ h₂ hΩ

/-! ## A dilute gas of targets -/

/-- Wave number from the relative velocity of two atoms, ħk = μ |v₁ − v₂|. -/
def incoming (μ : ℝ) (v₁ v₂ : Space3) : ℝ := μ * ‖v₁ - v₂‖ / ℏ

/-- Relative kinetic energy for the incoming velocities. -/
theorem kinetic_incoming (hμ : 0 < μ) (v₁ v₂ : Space3) :
    kinetic μ (incoming μ v₁ v₂) = μ / 2 * ‖v₁ - v₂‖ ^ 2 := by
  unfold kinetic incoming
  field_simp

/-- **A sum over targets with different velocities.** The input is that
distinct collision channels contribute additively, with no final-state occupation. -/
theorem tendsto_sum_rates (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω)
    {N : ℕ} (v : Space3) (w : Fin N → Space3) :
    Tendsto (fun t => ∑ i, pairRate m₁ m₂ a Ω (incoming (reducedMass m₁ m₂) v (w i)) t)
      atTop (𝓝 (4 * π * a ^ 2 / Ω * ∑ i, ‖v - w i‖)) := by
  have hμ := reducedMass_pos h₁ h₂
  have := ℏ_pos
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hk : 0 ≤ incoming (reducedMass m₁ m₂) v (w i) := by unfold incoming; positivity
  convert tendsto_pairRate h₁ h₂ a hΩ hk using 2
  unfold speed incoming
  field_simp

/-- **The dilute-gas rate nσv.** Add the leading rates for N targets
in volume Ω, each at the same relative speed v. -/
theorem tendsto_targetRate (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω)
    {N : ℕ} (v : Space3) (w : Fin N → Space3) {s : ℝ} (hs : ∀ i, ‖v - w i‖ = s) :
    Tendsto (fun t => ∑ i, pairRate m₁ m₂ a Ω (incoming (reducedMass m₁ m₂) v (w i)) t)
      atTop (𝓝 ((N : ℝ) / Ω * (4 * π * a ^ 2) * s)) := by
  convert tendsto_sum_rates h₁ h₂ a hΩ v w using 2
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end
end PhyslibColdAtoms.Scattering.RelativeStates
