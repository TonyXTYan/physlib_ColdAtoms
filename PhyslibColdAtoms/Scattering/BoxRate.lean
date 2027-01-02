/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CollisionRate
import PhyslibColdAtoms.Scattering.TransferSum

/-!
# Taking the large-box limit of the leading collision rate

## Overview

Fix the incoming relative wave vector K. A transfer Q changes it to K + Q.
The leading probability oscillates with the new energy. At large transfer
it is bounded by a constant times 1/‖Q‖⁴, which is integrable in three dimensions.
This allows summation over the reciprocal lattice and passage to the continuum
for each fixed observation time.

The matrix element is g/L³. Squaring it gives L⁻⁶ and the number of final modes
is proportional to L³. Multiply the per-pair rate by L³ to obtain a finite
rate coefficient. In the large-box limit the measure becomes d³Q/(2π)³.
Taking the long-time limit next gives 4πa² times the relative speed.

## Key results

* `summable_probabilities` proves summability over all nonzero transfers.
* `tendsto_boxRate` passes to the continuum at fixed time.
* `tendsto_box_collision` takes the limits in order, with no exchange of limits.

## Hypotheses

The calculation uses the leading perturbative probabilities for one distinguishable
pair with a constant contact interaction in a periodic cube. The sum includes
every nonzero integer transfer. The incident wave vector is held fixed as the
box grows. In a physical box its two initial plane waves must be available.
No convergence of exact many-body propagators is asserted.
-/

namespace PhyslibColdAtoms.Scattering.RelativeStates

open Bogoliubov (kinetic)
open BoxSum Constants Filter MeasureTheory Real Set
open PhyslibQuantumMechanics.Dynamics.Transitions
open scoped Topology

noncomputable section

variable {μ L m₁ m₂ : ℝ}

/-- The outgoing mode for a transfer Q has wave vector K + Q.
The real parameter z is the contact matrix element. -/
def probability (μ : ℝ) (K : Space3) (z t : ℝ) (Q : Space3) : ℝ :=
  modeProbability μ (kinetic μ ‖K‖) (fun _ => z) t ‖K + Q‖

/-- The transfer changes the relative kinetic energy by the gap in the first-order formula. -/
theorem probability_eq (μ : ℝ) (K : Space3) (z t : ℝ) (Q : Space3) :
    probability μ K z t Q =
      firstProbability ℏ t (kinetic μ ‖K + Q‖ - kinetic μ ‖K‖) (z ^ 2) := by
  rw [probability, modeProbability, Complex.norm_real, norm_eq_abs, sq_abs]

/-- Multiplication by the squared energy gap cancels the denominator in the
transition probability. The resulting bound is uniform in the observation time. -/
theorem probability_gap_le (μ : ℝ) (K : Space3) (z t : ℝ) (Q : Space3) :
    (kinetic μ ‖K + Q‖ - kinetic μ ‖K‖) ^ 2 * ‖probability μ K z t Q‖ ≤ 4 * z ^ 2 := by
  let Δ := kinetic μ ‖K + Q‖ - kinetic μ ‖K‖
  let u := Δ * t / (2 * ℏ)
  let P := firstProbability ℏ t Δ (z ^ 2)
  have hP : 0 ≤ P := by unfold P firstProbability; positivity
  rw [probability_eq, Real.norm_of_nonneg hP]
  change Δ ^ 2 * P ≤ _
  have hs : sinc u * u = sin u := by
    by_cases h : u = 0
    · simp [h]
    · rw [sinc_of_ne_zero h, div_mul_cancel₀ _ h]
  calc
    _ = 4 * z ^ 2 * (sinc u * u) ^ 2 := by unfold P firstProbability u; ring
    _ ≤ _ := by rw [hs]; exact mul_le_of_le_one_right (by positivity) (sin_sq_le_one u)

private lemma energy_transfer_le (hμ : 0 < μ) (K Q : Space3) :
    (kinetic μ ‖Q‖) ^ 2 ≤ 16 * (kinetic μ ‖K + Q‖ - kinetic μ ‖K‖) ^ 2 +
      24 * (kinetic μ ‖K‖) ^ 2 := by
  have h : ‖Q‖ ≤ ‖K + Q‖ + ‖K‖ := by simpa using norm_sub_le (K + Q) K
  have hs : ‖Q‖ ^ 2 ≤ 2 * (‖K + Q‖ ^ 2 + ‖K‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg Q) h 2, sq_nonneg (‖K + Q‖ - ‖K‖)]
  have he : kinetic μ ‖Q‖ ≤ 2 * (kinetic μ ‖K + Q‖ + kinetic μ ‖K‖) := by
    unfold kinetic
    convert mul_le_mul_of_nonneg_left hs (show 0 ≤ (ℏ : ℝ) ^ 2 / (2 * μ) by positivity) using 1 <;> ring
  nlinarith [pow_le_pow_left₀ (Bogoliubov.kinetic_nonneg hμ _) he 2,
    sq_nonneg (kinetic μ ‖K + Q‖ - kinetic μ ‖K‖),
    sq_nonneg (kinetic μ ‖K + Q‖ - 2 * kinetic μ ‖K‖)]

/-- A bound on the probability multiplied by one plus the squared transfer energy. -/
private def bound (E z t : ℝ) : ℝ := z ^ 2 * ((1 + 24 * E ^ 2) * (t / ℏ) ^ 2 + 64)

private lemma probability_le (hμ : 0 < μ) (K : Space3) (z t : ℝ) (Q : Space3) :
    ‖probability μ K z t Q‖ ≤ bound (kinetic μ ‖K‖) z t / (1 + kinetic μ ‖Q‖ ^ 2) := by
  let Δ := kinetic μ ‖K + Q‖ - kinetic μ ‖K‖
  let u := Δ * t / (2 * ℏ)
  let P := firstProbability ℏ t Δ (z ^ 2)
  have hP : 0 ≤ P := by unfold P firstProbability; positivity
  have h₁ : P ≤ z ^ 2 * (t / ℏ) ^ 2 :=
    mul_le_of_le_one_right (by positivity) ((sq_le_one_iff_abs_le_one _).mpr (abs_sinc_le_one u))
  have h₂ := probability_gap_le μ K z t Q
  rw [probability_eq, Real.norm_of_nonneg hP] at h₂
  rw [probability_eq, Real.norm_of_nonneg hP, le_div_iff₀ (by positivity)]
  calc
    P * (1 + kinetic μ ‖Q‖ ^ 2) ≤ P *
        (1 + (16 * Δ ^ 2 + 24 * (kinetic μ ‖K‖) ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (energy_transfer_le hμ K Q) 1) hP
    _ ≤ _ := by
      unfold bound
      linarith only [mul_le_mul_of_nonneg_left h₁
        (show 0 ≤ 1 + 24 * kinetic μ ‖K‖ ^ 2 by positivity), h₂]

private lemma envelope_antitone (hμ : 0 < μ) (E z t : ℝ) :
    AntitoneOn (fun r => bound E z t / (1 + kinetic μ r ^ 2)) (Ioi 0) := by
  intro r hr s hs hrs
  have h := kinetic_mono hμ hr hs hrs
  exact div_le_div_of_nonneg_left (by unfold bound; positivity) (by positivity)
    (add_le_add_right (pow_le_pow_left₀ (Bogoliubov.kinetic_nonneg hμ _) h 2) 1)

private lemma envelope_integrable (hμ : 0 < μ) (C : ℝ) :
    Integrable (fun Q : Space3 => C / (1 + kinetic μ ‖Q‖ ^ 2)) := by
  apply (integrable_density_iff hμ zero_lt_one (fun E => C / (1 + E ^ 2))).mp
  have hi := integrable_sqrt_div_one_add_sq.const_mul (density μ 1 1 * C)
  refine hi.congr (ae_of_all _ fun E => ?_)
  dsimp only
  rw [density_eq_sqrt hμ 1 E]
  ring

/-- **The sum over outgoing modes converges.** In particular its value is
the limit of sums over finite sets of nonzero transfers. -/
theorem summable_probabilities (hμ : 0 < μ) (K : Space3) (z t : ℝ) {h : ℝ} (hh : 0 < h) :
    Summable (transfer (probability μ K z t) h) :=
  summable_transfers (probability_le hμ K z t) (fun _ _ => by unfold bound; positivity)
    (envelope_antitone hμ _ _ _) (envelope_integrable hμ _) hh

/-- The leading per-pair rate in the periodic cube of side L, summing over all
transfers Q = 2πn/L except the incident channel n = 0. -/
def boxRate (μ : ℝ) (K : Space3) (g L t : ℝ) : ℝ :=
  (∑' n, transfer (probability μ K (g / L ^ 3) t) (2 * π / L) n) / t

/-- A matrix element g/L³ contributes a factor L⁻⁶ to every transfer probability,
including the convention that the incident channel contributes zero. -/
theorem transfer_volume (μ : ℝ) (K : Space3) (g t L : ℝ) (n : Fin 3 → ℤ) :
    transfer (probability μ K (g / L ^ 3) t) (2 * π / L) n =
      ((L ^ 3)⁻¹ ^ 2) * transfer (probability μ K g t) (2 * π / L) n := by
  unfold transfer
  split
  · rw [mul_zero]
  · rw [probability_eq, probability_eq]
    unfold firstProbability
    ring

/-- Squaring g/L³ and grouping the volume factors produces exactly the
reciprocal cell volume (2π/L)³ and the factor 1/(2π)³. -/
theorem boxRate_eq (μ : ℝ) (K : Space3) (g t : ℝ) (hL : 0 < L) :
    L ^ 3 * boxRate μ K g L t =
      1 / (2 * π) ^ 3 * ((2 * π / L) ^ 3 *
        ∑' n, transfer (probability μ K g t) (2 * π / L) n) / t := by
  unfold boxRate
  simp_rw [transfer_volume μ K g t L]
  rw [tsum_mul_left]
  field_simp

/-- Integration over transfers gives the same total probability as integration
over outgoing wave vectors, by translation through K. -/
theorem integral_probability (μ : ℝ) (K : Space3) (g t : ℝ) :
    (∫ Q, probability μ K g t Q) =
      ∫ Q : Space3, modeProbability μ (kinetic μ ‖K‖) (fun _ => g) t ‖Q‖ :=
  integral_add_left_eq_self (fun Q : Space3 =>
    modeProbability μ (kinetic μ ‖K‖) (fun _ => g) t ‖Q‖) K

/-- **Large box at fixed time.** The volume times the leading rate tends to
the continuum rate evaluated at unit volume. The incident vector K is fixed.
No high-energy cut-off or isotropy in the transfer variable is needed. -/
theorem tendsto_boxRate (hμ : 0 < μ) (K : Space3) (g t : ℝ) :
    Tendsto (fun L : ℝ => L ^ 3 * boxRate μ K g L t) atTop
      (𝓝 (rate μ 1 (kinetic μ ‖K‖) (fun _ => g) t)) := by
  have hc : Continuous (probability μ K g t) := by
    unfold probability modeProbability firstProbability kinetic
    fun_prop
  have hh : Tendsto (fun L : ℝ => 2 * π / L) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with L hL
    exact div_pos two_pi_pos hL
  have h := (((tendsto_transfers hc (probability_le hμ K g t)
    (fun _ _ => by unfold bound; positivity) (envelope_antitone hμ _ _ _)
    (envelope_integrable hμ _)).comp hh).const_mul (1 / (2 * π) ^ 3)).div_const t
  rw [integral_probability] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  simpa only [Function.comp_apply, Fintype.card_fin] using (boxRate_eq μ K g t hL).symm

/-- **Collision rate coefficient from the discrete sum.** First take the side
length L to infinity at fixed t. Then take the long-time limit of this leading
term. The result is the distinguishable cross section times the relative speed. -/
theorem tendsto_box_collision (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (K : Space3) :
    Tendsto (fun t => limUnder atTop (fun L : ℝ =>
      L ^ 3 * boxRate (reducedMass m₁ m₂) K (speciesCoupling m₁ m₂ a) L t)) atTop
        (𝓝 (4 * π * a ^ 2 * speed (reducedMass m₁ m₂) ‖K‖)) := by
  have h := tendsto_pairRate h₁ h₂ a zero_lt_one (norm_nonneg K)
  rw [div_one] at h
  refine h.congr fun t => ?_
  rw [(tendsto_boxRate (reducedMass_pos h₁ h₂) K (speciesCoupling m₁ m₂ a) t).limUnder_eq,
    pairRate, div_one]

end
end PhyslibColdAtoms.Scattering.RelativeStates
