/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.SpectralScaling

/-!
# The cost of the spectral remainder estimate

## Overview

The spectral estimate for contact scattering gives a scalar upper
bound on the squared remainder cost. Its first term is proportional
to ε²(Q + log t)². Its second term contains the square of the sum
of √(t/Q) and t/L. Separating these two terms with the elementary
square inequality gives contributions proportional to ε²Q² and
ε²tQ³/L².

The constants M, C and D are fixed across boxes. In the application
M controls the squared phase weights at the incident energy per unit
volume and time, C controls the shifted phase sums and D bounds the
number of sites per (LQ)³.

## Key results

* `spectralCostBound_bounds` gives finite upper and lower estimates.
* `tendsto_spectralCostBound` gives two sufficient conditions for decay.
* `tendsto_spectralCostBound_zero_iff` proves necessity for this scalar
  upper bound when the reference coupling is nonzero.

## Hypotheses

Take positive M, C and D. The side L, observation time t and cut-off Q
tend to infinity. The scale ε is real and may change sign. No mesh
condition is needed for the scalar equivalence itself. The lower
estimate gives no lower bound on the error of the exact evolution.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Filter Real
open scoped Topology

/-- Upper bound on the squared remainder cost in the scaled rate,
with coupling εg and constants M, C and D independent of L, t and Q. -/
noncomputable def spectralCostBound (L t Q ε g M C D : ℝ) : ℝ :=
  ε ^ 2 * g ^ 4 * (72 * (C * (Q + log t)) ^ 2 * M +
    2 * (C * (√(t / Q) + t / L)) ^ 2 * D * Q ^ 3 / t)

/-- **Two-sided scalar estimate.** The lower estimate drops √(t/Q)
from the nonnegative sum in the square. The upper estimate uses
twice the sum of the squares. -/
theorem spectralCostBound_bounds {L t Q D : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hQ : 0 < Q) (hD : 0 ≤ D) (ε g M C : ℝ) :
    let a := 72 * g ^ 4 * C ^ 2 * M
    let b := 2 * g ^ 4 * C ^ 2 * D
    let x := (ε * (Q + log t)) ^ 2
    let y := ε ^ 2 * t * Q ^ 3 / L ^ 2
    a * x + b * y ≤ spectralCostBound L t Q ε g M C D ∧
      spectralCostBound L t Q ε g M C D ≤ a * x + 2 * b * ((ε * Q) ^ 2 + y) := by
  intro a b x y
  let k := b * ε ^ 2 * Q ^ 3 / t
  have hk : 0 ≤ k := by unfold k b; positivity
  have hs : k * (√(t / Q)) ^ 2 = b * (ε * Q) ^ 2 := by
    rw [sq_sqrt (by positivity)]
    unfold k
    field_simp
  have hl : k * (t / L) ^ 2 = b * y := by
    unfold k y
    field_simp
  have he : spectralCostBound L t Q ε g M C D = a * x + k * (√(t / Q) + t / L) ^ 2 := by
    unfold spectralCostBound a x k b
    ring
  rw [he]
  constructor
  · rw [← hl]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (sqrt_nonneg _)) 2) hk)
  · have hu := mul_le_mul_of_nonneg_left
      (show (√(t / Q) + t / L) ^ 2 ≤ 2 * ((√(t / Q)) ^ 2 + (t / L) ^ 2) from add_sq_le) hk
    linear_combination hu + 2 * hs + 2 * hl

variable {L t Q ε : ℕ → ℝ}

/-- **Decay of the spectral cost bound.** The combined condition on
Q and log t also bounds the term ε²Q² since t eventually exceeds one. -/
theorem tendsto_spectralCostBound (g : ℝ) {M C D : ℝ} (hM : 0 < M) (hC : 0 < C) (hD : 0 < D)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hweak : Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0))
    (hslope : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 / L n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => spectralCostBound (L n) (t n) (Q n) (ε n) g M C D) atTop (𝓝 0) := by
  let a := 72 * g ^ 4 * C ^ 2 * M
  let b := 2 * g ^ 4 * C ^ 2 * D
  have hq := ((spectral_scale_iff ht hQ).mp hweak).1
  have hu := ((hweak.pow 2).const_mul a).add (((hq.pow 2).add hslope).const_mul (2 * b))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hu
  have hp := (ht.eventually (eventually_gt_atTop 0)).and (hQ.eventually (eventually_gt_atTop 0))
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hp, hL.eventually (eventually_gt_atTop 0)] with n ⟨htn, hqn⟩ hln
    unfold spectralCostBound
    exact mul_nonneg (by positivity) (add_nonneg (by positivity) (le_of_lt (by positivity)))
  filter_upwards [hp, hL.eventually (eventually_gt_atTop 0)] with n ⟨htn, hqn⟩ hln
  exact (spectralCostBound_bounds hln htn hqn hD.le (ε n) g M C).2

/-- **Criterion for the spectral cost bound.** At nonzero reference
coupling both conditions are necessary for the scalar bound to vanish.
The physical rate could still converge under weaker assumptions. -/
theorem tendsto_spectralCostBound_zero_iff {g : ℝ} (hg : g ≠ 0) {M C D : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hD : 0 < D)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop) :
    Tendsto (fun n => spectralCostBound (L n) (t n) (Q n) (ε n) g M C D) atTop (𝓝 0) ↔
      Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0) ∧
      Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 / L n ^ 2) atTop (𝓝 0) := by
  refine ⟨fun h => ?_, fun hs => tendsto_spectralCostBound g hM hC hD hL ht hQ hs.1 hs.2⟩
  let a := 72 * g ^ 4 * C ^ 2 * M
  let b := 2 * g ^ 4 * C ^ 2 * D
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hp := (ht.eventually (eventually_gt_atTop 0)).and (hQ.eventually (eventually_gt_atTop 0))
  have hlo := hL.eventually (eventually_gt_atTop 0)
  have hx : Tendsto (fun n => (ε n * (Q n + log (t n))) ^ 2) atTop (𝓝 0) := by
    have hu := h.div_const a
    rw [zero_div] at hu
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hu
    filter_upwards [hp, hlo] with n ⟨htn, hqn⟩ hln
    rw [le_div_iff₀ ha, mul_comm]
    exact (le_add_of_nonneg_right (by positivity)).trans
      (spectralCostBound_bounds hln htn hqn hD.le (ε n) g M C).1
  constructor
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def, sqrt_sq_eq_abs, sqrt_zero] using hx.sqrt
  have hu := h.div_const b
  rw [zero_div] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hp] with n ⟨htn, hqn⟩
    positivity
  filter_upwards [hp, hlo] with n ⟨htn, hqn⟩ hln
  rw [le_div_iff₀ hb, mul_comm]
  exact (le_add_of_nonneg_left (by positivity)).trans
    (spectralCostBound_bounds hln htn hqn hD.le (ε n) g M C).1

end PhyslibColdAtoms.Mixtures.Contact
