/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Correlations.GaussianResolution
import PhyslibColdAtoms.Correlations.TrappedGas

/-!
# Counting pairs with finite position resolution

## Overview

The measured correlation is the number of coincidences divided by the product of
the two single counts. Each detector samples the cloud with a weight equal to the
density times its position response. This weighting matters when the density varies
appreciably over a detector width.

For an ideal line shape `1 + ε exp(−r²/L²)`, take `ε = 1` for bunching and
`ε = −1` for antibunching. With a uniform density and equal Gaussian errors of
rms width σ, the measured width is `√(L² + 4σ²)`. The contrast falls by the
factor `L / √(L² + 4σ²)`. A cloud of finite Gaussian width also changes which
positions are most likely to have produced each count.

## Key results

* `measured_flat` gives the measured peak or dip on a uniform background.
* `contrast_lt_one` and `tendsto_measured_flat` give the strict contrast loss and ideal limit.
* `measured_flat_area` shows that the signed area above the baseline is unchanged.
* `measured_cloud` accounts for the spatial density in both singles and coincidences.
* `measured_released` derives both Gaussian widths from a released harmonic trap
  with Boltzmann weights.

## Hypotheses

Independent Gaussian position errors in one dimension, positive widths and positive
count scales. In the general formula the ideal pair correlation is an input.
The application to a trap takes the exchange law `1 + ε |g⁽¹⁾|²` and evaluates
the density and coherence using Boltzmann occupations at positive temperature.
Detector saturation, dead time and background counts are excluded.
-/

namespace PhyslibColdAtoms.Correlations

open MeasureTheory Real Filter
open scoped Topology

noncomputable section

/-- Integrate the local pair rate and divide by the two singles. The weights include
the spatial density and detector response. The ratio describes counts for positive
integrated weights. -/
def measuredG2 (f g : ℝ → ℝ) (C : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x, f x * ∫ y, g y * C x y) / ((∫ x, f x) * ∫ y, g y)

/-- Independent constant efficiencies cancel from the normalised pair rate. -/
theorem measuredG2_scale {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (f g : ℝ → ℝ) (C : ℝ → ℝ → ℝ) :
    measuredG2 (fun x => u * f x) (fun x => v * g x) C = measuredG2 f g C := by
  unfold measuredG2
  simp_rw [mul_assoc u, mul_assoc v, integral_const_mul, mul_left_comm (f _) v]
  rw [integral_const_mul, ← mul_assoc, mul_mul_mul_comm u, mul_div_mul_left _ _ (by positivity)]

/-- Gaussian exchange term in the ideal normalised correlation. -/
def gaussianG2 (ε L x y : ℝ) : ℝ := 1 + ε * exp (-((x - y) ^ 2 / L ^ 2))

variable {L σ s : ℝ}

/-- The factor by which the measured excess or deficit is reduced at zero separation.
The argument σ denotes the rms resolution of each detector. -/
def contrast (L σ : ℝ) : ℝ := L / √(L ^ 2 + 4 * σ ^ 2)

/-- A finite positive resolution preserves some of the contrast and loses some. -/
theorem contrast_lt_one (hL : 0 < L) (hσ : 0 < σ) :
    0 < contrast L σ ∧ contrast L σ < 1 := by
  unfold contrast
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr
    ((Real.lt_sqrt hL.le).mpr (lt_add_of_pos_right _ (by positivity)))⟩

private lemma weighted_peak_integrable (hL : 0 < L) (hσ : 0 < σ) (x b : ℝ) :
    Integrable (fun y => gaussianResponse σ b y * exp (-((x - y) ^ 2 / L ^ 2))) := by
  apply Integrable.of_integral_ne_zero
  simp_rw [sub_sq_comm x]
  rw [gaussian_hbt_one (by positivity) hσ]
  positivity

private lemma average_inner (hL : 0 < L) (hσ : 0 < σ) (ε x b : ℝ) :
    (∫ y, gaussianResponse σ b y * gaussianG2 ε L x y) =
      1 + ε * ∫ y, gaussianResponse σ b y * exp (-((x - y) ^ 2 / L ^ 2)) := by
  simp_rw [gaussianG2, mul_add, mul_one, mul_left_comm (gaussianResponse σ b _) ε]
  rw [integral_add (integrable_gaussianResponse hσ b)
    ((weighted_peak_integrable hL hσ x b).const_mul ε), integral_gaussianResponse hσ,
    integral_const_mul]

/-- **Uniform density.** The positive scales u and v include the density and
the two efficiencies. -/
theorem measured_flat (hL : 0 < L) (hσ : 0 < σ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ε a b : ℝ) :
    measuredG2 (fun x => u * gaussianResponse σ a x) (fun y => v * gaussianResponse σ b y)
        (gaussianG2 ε L) =
      1 + ε * (contrast L σ * exp (-((a - b) ^ 2 / (L ^ 2 + 4 * σ ^ 2)))) := by
  let W (x : ℝ) := gaussianResponse σ a x * ∫ y,
    gaussianResponse σ b y * exp (-((x - y) ^ 2 / L ^ 2))
  have hw : Integrable W := by
    apply Integrable.of_integral_ne_zero
    unfold W
    rw [gaussian_hbt hL hσ]
    positivity
  rw [measuredG2_scale hu hv, measuredG2, integral_gaussianResponse hσ,
    integral_gaussianResponse hσ, one_mul, div_one]
  simp_rw [average_inner hL hσ, mul_add, mul_one, mul_left_comm (gaussianResponse σ a _) ε]
  rw [integral_add (integrable_gaussianResponse hσ a) (hw.const_mul ε),
    integral_gaussianResponse hσ, integral_const_mul]
  unfold W contrast
  rw [gaussian_hbt hL hσ]

/-- Integrating the excess above one over detector separation gives the same
signed area at every resolution. For antibunching this area is negative. -/
theorem measured_flat_area (hL : 0 < L) (hσ : 0 < σ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ε b : ℝ) :
    (∫ a, measuredG2 (fun x => u * gaussianResponse σ a x)
      (fun y => v * gaussianResponse σ b y) (gaussianG2 ε L) - 1) = ε * (√π * L) := by
  let d := L ^ 2 + 4 * σ ^ 2
  have hd : 0 < d := by unfold d; positivity
  have he (x : ℝ) : -(x ^ 2 / d) = -d⁻¹ * x ^ 2 := by ring
  simp_rw [measured_flat hL hσ hu hv, add_sub_cancel_left]
  change (∫ a, ε * (L / √d * exp (-((a - b) ^ 2 / d)))) = _
  simp_rw [he]
  rw [integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (fun a => exp (-d⁻¹ * a ^ 2)),
    integral_gaussian, div_inv_eq_mul, sqrt_mul pi_pos.le]
  field_simp

/-- A point detector is the limit from strictly positive resolutions. -/
theorem tendsto_measured_flat (hL : 0 < L) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (ε a b : ℝ) :
    Tendsto (fun σ => measuredG2 (fun x => u * gaussianResponse σ a x)
      (fun y => v * gaussianResponse σ b y) (gaussianG2 ε L)) (𝓝[>] 0)
      (𝓝 (gaussianG2 ε L a b)) := by
  let f (σ : ℝ) := 1 + ε * (contrast L σ * exp (-((a - b) ^ 2 / (L ^ 2 + 4 * σ ^ 2))))
  have hc : Continuous f := by
    unfold f contrast
    fun_prop (disch := intro x; positivity)
  have h0 : f 0 = gaussianG2 ε L a b := by simp [f, contrast, gaussianG2, sqrt_sq hL.le, hL.ne']
  rw [← h0]
  apply (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (measured_flat hL hσ hu hv ε a b).symm

/-! ## A cloud with a Gaussian density -/

/-- The mean position of an atom seen at a is a times this factor for a centred
Gaussian cloud of rms size s and detector resolution σ. -/
def positionFactor (s σ : ℝ) : ℝ := s ^ 2 / (s ^ 2 + σ ^ 2)

/-- Width of the position distribution conditional on one count. -/
def conditionalWidth (s σ : ℝ) : ℝ := √(positionFactor s σ * σ ^ 2)

/-- The conditional mean lies closer to the cloud centre for every nonzero readout. -/
theorem positionFactor_mem (hs : 0 < s) (hσ : 0 < σ) :
    positionFactor s σ ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold positionFactor
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))⟩

/-- The distribution of true positions has positive width. -/
theorem conditionalWidth_pos (hs : 0 < s) (hσ : 0 < σ) : 0 < conditionalWidth s σ := by
  unfold conditionalWidth positionFactor
  positivity

/-- Contribution from true position x to a count registered at a. The density is
normalised to one at the centre of the cloud. -/
def cloudWeight (s σ a x : ℝ) : ℝ :=
  exp (-(x ^ 2 / (2 * s ^ 2))) * gaussianResponse σ a x

/-- Count profile after averaging over the position error. -/
def cloudCount (s σ a : ℝ) : ℝ :=
  conditionalWidth s σ / σ * exp (-(a ^ 2 / (2 * (s ^ 2 + σ ^ 2))))

/-- A Gaussian cloud gives a positive count rate at every detector position. -/
theorem cloudCount_pos (hs : 0 < s) (hσ : 0 < σ) (a : ℝ) : 0 < cloudCount s σ a :=
  mul_pos (div_pos (conditionalWidth_pos hs hσ) hσ) (exp_pos _)

/-- Conditioning on a readout at a narrows the position distribution and moves
its centre towards the centre of the cloud. -/
theorem cloudWeight_eq (hs : 0 < s) (hσ : 0 < σ) (a x : ℝ) :
    cloudWeight s σ a x = cloudCount s σ a *
      gaussianResponse (conditionalWidth s σ) (positionFactor s σ * a) x := by
  let w := conditionalWidth s σ
  have hw : 0 < w := conditionalWidth_pos hs hσ
  have hw2 : w ^ 2 = positionFactor s σ * σ ^ 2 := by
    unfold w conditionalWidth
    rw [Real.sq_sqrt (by unfold positionFactor; positivity)]
  have hn : (√(π * (2 * σ ^ 2)))⁻¹ = w / σ * (√(π * (2 * w ^ 2)))⁻¹ := by
    rw [← mul_assoc, ← mul_assoc π, sqrt_mul (show 0 ≤ π * 2 by positivity),
      sqrt_mul (show 0 ≤ π * 2 by positivity), sqrt_sq hσ.le, sqrt_sq hw.le]
    field_simp
  have he : -(x ^ 2 / (2 * s ^ 2)) + -(2 * σ ^ 2)⁻¹ * (x - a) ^ 2 =
      -(a ^ 2 / (2 * (s ^ 2 + σ ^ 2))) +
      -(2 * w ^ 2)⁻¹ * (x - positionFactor s σ * a) ^ 2 := by
    rw [hw2]
    unfold positionFactor
    field_simp
    ring
  unfold cloudWeight cloudCount gaussianResponse
  rw [show conditionalWidth s σ = w from rfl]
  rw [mul_left_comm, ← exp_add, mul_mul_mul_comm, ← exp_add, hn, he]

/-- The singles in the denominator are positive, even in the wings. -/
theorem integral_cloudWeight (hs : 0 < s) (hσ : 0 < σ) (a : ℝ) :
    (∫ x, cloudWeight s σ a x) = cloudCount s σ a := by
  simp_rw [cloudWeight_eq hs hσ]
  rw [integral_const_mul, integral_gaussianResponse (conditionalWidth_pos hs hσ), mul_one]

/-- **Finite cloud.** Use the conditional width in the contrast, and the separation
of the two conditional means in the Gaussian. Both density factors are included
in the numerator and in the normalisation. -/
theorem measured_cloud (hL : 0 < L) (hs : 0 < s) (hσ : 0 < σ) (ε a b : ℝ) :
    let q := positionFactor s σ
    let w := conditionalWidth s σ
    measuredG2 (cloudWeight s σ a) (cloudWeight s σ b) (gaussianG2 ε L) =
      1 + ε * (contrast L w * exp (-((q * (a - b)) ^ 2 / (L ^ 2 + 4 * w ^ 2)))) := by
  have hw := conditionalWidth_pos hs hσ
  have hg (c : ℝ) : cloudWeight s σ c = fun x =>
      cloudCount s σ c * gaussianResponse (conditionalWidth s σ) (positionFactor s σ * c) x :=
    funext (cloudWeight_eq hs hσ c)
  dsimp only
  rw [hg a, hg b, measured_flat hL hw (cloudCount_pos hs hσ a) (cloudCount_pos hs hσ b),
    mul_sub]

/-! ## A released harmonic trap on a line -/

open PhyslibColdAtoms.TimeOfFlight PhyslibQuantumMechanics.ManyParticles
open PhyslibQuantumMechanics.Oscillator

variable {T : HarmonicTrap 1} {kT z : ℝ} (t : ℝ)

/-- Root mean square size of the cloud at detection for Boltzmann occupations. -/
def releasedSize (T : HarmonicTrap 1) (kT t : ℝ) : ℝ :=
  growth (T.ω 0) t * sourceSize T kT 0

/-- Mean count density at a true position x for an atom registered at a.
The sum is over every oscillator level. -/
def releasedWeight (T : HarmonicTrap 1) (kT z t σ a x : ℝ) : ℝ :=
  modeDensInf (levelFactor T kT z) (fun n r => released T n r t) (fun _ => x) *
    gaussianResponse σ a x

private lemma releasedWeight_eq (hT : 0 < kT) (hz : 0 < z) :
    ∃ u : ℝ, 0 < u ∧ ∀ a, releasedWeight T kT z t σ a =
      fun x => u * cloudWeight (releasedSize T kT t) σ a x := by
  have hg := growth_pos (T.ω 0) t
  have hs := sourceSize_pos (T := T) hT 0
  refine ⟨(growth (T.ω 0) t)⁻¹ * (z * mehlerD (trapLength T) (quantumFactor T kT) 0 0),
    mul_pos (inv_pos.mpr hg) (mul_pos hz (mehlerD_pos (trapLength_pos T)
      (abs_quantumFactor_lt_one hT) _ _)), ?_⟩
  intro a
  funext x
  rw [releasedWeight, modeDensInf, (hasSum_density_classical (T := T) t hT z (fun _ => x)).tsum_eq,
    sourceDensity hT, Fin.sum_univ_one, Fin.prod_univ_one, shrink, cloudWeight, releasedSize]
  rw [show (x / growth (T.ω 0) t) ^ 2 / (2 * sourceSize T kT 0 ^ 2) =
    x ^ 2 / (2 * (growth (T.ω 0) t * sourceSize T kT 0) ^ 2) by field_simp]
  ring

/-- Apply the exchange law to the coherence of the released gas. Both the
density weighting and the coherence length are determined by the trap, the
temperature and the time of flight. The overall occupation scale z cancels. -/
theorem measured_released (hT : 0 < kT) (hz : 0 < z) (hσ : 0 < σ) (ε a b : ℝ) :
    let L := hbtLength T kT t 0
    let s := releasedSize T kT t
    let q := positionFactor s σ
    let w := conditionalWidth s σ
    measuredG2 (releasedWeight T kT z t σ a) (releasedWeight T kT z t σ b)
      (fun x y => 1 + ε * ‖modeG1Inf (levelFactor T kT z) (fun n r => released T n r t)
        (fun _ => x) (fun _ => y)‖ ^ 2) =
      1 + ε * (contrast L w * exp (-((q * (a - b)) ^ 2 / (L ^ 2 + 4 * w ^ 2)))) := by
  obtain ⟨u, hu, hw⟩ := releasedWeight_eq (T := T) (σ := σ) t hT hz
  have hs : 0 < releasedSize T kT t := mul_pos (growth_pos _ _) (sourceSize_pos hT _)
  dsimp only
  rw [hw a, hw b, measuredG2_scale hu hu]
  simp_rw [norm_sq_g1_classical t hT hz, Fin.sum_univ_one]
  exact measured_cloud (hbtLength_pos t hT 0) hs hσ ε a b

end
end PhyslibColdAtoms.Correlations
