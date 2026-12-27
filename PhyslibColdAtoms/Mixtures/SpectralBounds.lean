/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhyslibColdAtoms.Mixtures.ShiftedPhase
import PhyslibColdAtoms.Mixtures.SquaredPhase

/-!
# Phase sums on a fixed energy interval

## Overview

The radius of the shifted free energy shell stays bounded as long as
the energy shift does. This gives a uniform estimate proportional to
Q + log t for the sum of phase bounds per unit volume. For the part
of the spectrum outside the interval, the sum of squared phase bounds
at a fixed time is bounded per unit volume, uniformly over all finite
sets. In three dimensions the inverse fourth power of the length of a
transfer has a summable tail.

## Key results

* `exists_shiftedPhase_window_le` controls a finite box at times up to L.
* `eventually_shiftedPhase_window_le` bounds all shifts in a fixed interval.
* `eventually_phaseSquare_fixed_le` controls the term from the rest
  of the spectrum.

## Hypotheses

The reduced mass is positive, the incident wave numbers stay bounded
and the side L tends to infinity. The shifted sum uses t, Q → ∞,
t²/L → 0 and a bound on the number of sites divided by (LQ)³.
The squared sum uses a fixed time τ ≥ ℏ and needs no site count.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Constants Filter Real Scattering Scattering.RelativeStates
open PhyslibQuantumMechanics.Dynamics.Transitions
open scoped Topology

variable {μ R D τ : ℝ} {L t Q : ℕ → ℝ} {K : ℕ → Space3}

/-- **Bound for all shifts in a fixed interval.** The constant is
independent of the box, the time up to L and the cut-off Q. -/
theorem exists_shiftedPhase_window_le (hμ : 0 < μ) (R D : ℝ) {Y : ℝ} (_hY : 0 ≤ Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L t Q : ℝ} {K : Space3} {A : Finset (Fin 3 → ℤ)},
      0 < L → 2 * π / L ≤ 1 → 1 ≤ t → 1 ≤ Q → t / L ≤ 1 →
      ‖K‖ ≤ R → (A.card : ℝ) / (L * Q) ^ 3 ≤ D → ∀ y : ℝ, |y| ≤ Y →
      (∑ q ∈ A, phaseBound ℏ t (y - transferGap μ K (2 * π / L) q)) /
        L ^ 3 ≤ C * (Q + log t) := by
  have := ℏ_pos
  let B := 5 * |R| + 1 + √(8 * μ / ℏ ^ 2) * √Y
  obtain ⟨C, hc, hb⟩ := exists_spectral_envelope
    (a := 2 * |D| / ℏ + 16 * μ / ℏ ^ 2 * (52 / (2 * π) ^ 3 + |D|))
    (b := 16 * π * (2 * μ / ℏ ^ 2) / (2 * π) ^ 3) (c := 48 * π / ((2 * π) ^ 2 * ℏ))
    (d := B) (f := 0) (by positivity) (by positivity) (by positivity)
    (by unfold B; positivity) le_rfl
  refine ⟨C, hc, ?_⟩
  intro L t Q K A hl hh' ht' hq htl hk hd
  have hu := hb hl ht' hq htl 0
  simp only [zero_mul, add_zero, abs_zero, mul_zero] at hu
  have hlq : 0 ≤ log (t * Q ^ 2) :=
    log_nonneg (one_le_mul_of_one_le_of_one_le ht' (one_le_pow₀ hq))
  have ht₀ := zero_lt_one.trans_le ht'
  intro y hy
  refine (shiftedPhase_le hμ hl hh' ht' hq hk (hd.trans (le_abs_self D)) y).trans ?_
  refine le_trans ?_ hu
  unfold B
  gcongr

/-- **Growing boxes near the incident energy.** The constant may
depend on the chosen half-width Y, independently of the cut-off. -/
theorem eventually_shiftedPhase_window_le {S : ℕ → Finset (Fin 3 → ℤ)}
    (hμ : 0 < μ) (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop)
    (hQ : Tendsto Q atTop atTop) (hm : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hK : ∀ᶠ n in atTop, ‖K n‖ ≤ R)
    (hD : ∀ᶠ n in atTop, ((S n).card : ℝ) / (L n * Q n) ^ 3 ≤ D) {Y : ℝ} (hY : 0 ≤ Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, |y| ≤ Y →
      (∑ q ∈ S n, phaseBound ℏ (t n) (y - transferGap μ (K n) (2 * π / L n) q)) /
        L n ^ 3 ≤ C * (Q n + log (t n)) := by
  obtain ⟨C, hc, hu⟩ := exists_shiftedPhase_window_le hμ R D hY
  refine ⟨C, hc, ?_⟩
  have hh := (tendsto_const_nhds (x := 2 * π)).div_atTop hL
  filter_upwards [hL.eventually (eventually_gt_atTop 0), ht.eventually_ge_atTop 1,
    hQ.eventually_ge_atTop 1, hm.eventually_lt_const zero_lt_one,
    hh.eventually_lt_const zero_lt_one, hK, hD] with n hl ht' hq hm' hh' hk hd
  have htl : t n / L n ≤ 1 :=
    (div_le_div_of_nonneg_right (le_self_pow₀ ht' (by decide : (2 : ℕ) ≠ 0)) hl.le).trans hm'.le
  exact hu hl hh'.le ht' hq htl hk hd

/-- **Fixed time bound per unit volume.** Uniform over finite sets,
including sets with arbitrarily distant transfers. -/
theorem eventually_phaseSquare_fixed_le (hμ : 0 < μ) (hL : Tendsto L atTop atTop)
    (hτ : ℏ ≤ τ) (hK : ∀ᶠ n in atTop, ‖K n‖ ≤ R) :
    ∃ N : ℝ, 0 < N ∧ ∀ᶠ n in atTop, ∀ A : Finset (Fin 3 → ℤ),
      (∑ q ∈ A, phaseBound ℏ τ (transferGap μ (K n) (2 * π / L n) q) ^ 2) / L n ^ 3 ≤ N := by
  obtain ⟨M, hm, hu⟩ := exists_phaseSquare_uniform_le hμ R zero_lt_one
  have ht := ℏ_pos.trans_le hτ
  refine ⟨M * τ, by positivity, ?_⟩
  have hh := (tendsto_const_nhds (x := 2 * π)).div_atTop hL
  filter_upwards [hL.eventually_ge_atTop τ, hK, hh.eventually_lt_const zero_lt_one]
    with n hl hk hh'
  intro A
  have h := hu (ht.trans_le hl) hh'.le hτ (by simpa using hl) hk A
  rwa [← div_div, div_le_iff₀ ht] at h

end PhyslibColdAtoms.Mixtures.Contact
