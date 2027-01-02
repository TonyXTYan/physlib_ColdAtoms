/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.GapCount
import PhyslibColdAtoms.Mixtures.SpectralEnvelope
import PhyslibColdAtoms.Scattering.TransferShells
import PhyslibColdAtoms.Scattering.TransferTail
import PhyslibQuantumMechanics.Dynamics.PhaseCounting

/-!
# Summing phase bounds about a variable energy

## Overview

The energy in an outer time integral may be different from the free
incident energy. For a real shift y, sum the bounds on the integrated
phases with gaps y − Δ, where Δ ranges over free transfer gaps.

For transfers well beyond both the incident wave number and a constant
times √|y|, the free gap dominates the shift. The inverse squares of
the transfer lengths then bound the sum. In the remaining region an
energy interval contains at most a constant times its width plus a
lattice correction. Integrating the counts produces a logarithm of tQ².

For growing boxes the sum per unit volume is bounded by a constant
times Q + log t plus a term proportional to (√(t/Q) + t/L) |y|.
Both coefficients are uniform in the shift y.

## Key results

* `phaseBound_shifted_tail_le` covers the transfers with large positive gap.
* `shiftedPhase_le` gives a finite estimate for each energy shift.
* `eventually_shiftedPhase_le` gives a single constant valid for every shift.

## Hypotheses

The reduced mass is positive and the free energies are kinetic.
For the finite estimate the spacing is positive and at most one and
the observation time t and cut-off scale Q are at least one.
In the limit L, t and Q tend to infinity with t²/L tending to zero,
the incident wave number stays bounded and the number of sites divided
by (LQ)³ stays bounded. Individual sites may be arbitrarily distant.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering Scattering.RelativeStates
open PhyslibQuantumMechanics.Dynamics.Transitions
open scoped Topology

variable {μ R D : ℝ}

/-- **Inverse square bound at a shifted energy.** The lower bound
on the length of the transfer ensures that the free gap is at least
twice the magnitude of the shift. -/
theorem phaseBound_shifted_tail_le {K : Space3} (hμ : 0 < μ) (h t y : ℝ)
    {q : Fin 3 → ℤ} (hK : 4 * ‖K‖ ≤ ‖point h q‖) (hq : 0 < ‖point h q‖)
    (hy : √(8 * μ / ℏ ^ 2) * √|y| ≤ ‖point h q‖) :
    phaseBound ℏ t (y - transferGap μ K h q) ≤
      16 * μ / ℏ ^ 2 * (1 / ‖point h q‖ ^ 2) := by
  have := ℏ_pos
  have hsq := pow_le_pow_left₀ (by positivity) hy 2
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (abs_nonneg _)] at hsq
  have hy' : |y| ≤ ℏ ^ 2 * ‖point h q‖ ^ 2 / (8 * μ) := by
    field_simp at hsq ⊢
    linarith
  have hk : ℏ ^ 2 * ‖point h q‖ ^ 2 / (4 * μ) ≤ transferGap μ K h q :=
    kinetic_gap_lower hμ hK
  have hgap : ℏ ^ 2 * ‖point h q‖ ^ 2 / (8 * μ) ≤ transferGap μ K h q - y := by
    have hd : ℏ ^ 2 * ‖point h q‖ ^ 2 / (4 * μ) =
        2 * (ℏ ^ 2 * ‖point h q‖ ^ 2 / (8 * μ)) := by ring
    linarith [le_abs_self y]
  have hp : y - transferGap μ K h q < 0 :=
    sub_neg.mpr (sub_pos.mp (lt_of_lt_of_le (by positivity) hgap))
  refine (phaseBound_le_gap _ _ hp.ne).trans ?_
  rw [abs_of_neg hp, neg_sub]
  exact (div_le_div_of_nonneg_left zero_le_two (by positivity) hgap).trans_eq
    (by field_simp; ring)

section Finite

variable {L t Q B : ℝ} {K : Space3} {A : Finset (Fin 3 → ℤ)}

private lemma shifted_inner_le (hμ : 0 < μ) (hL : 0 < L) (ht : 1 ≤ t) (hQ : 1 ≤ Q)
    (hB : 2 * π / L ≤ B) (hK : ∀ q ∈ A, ‖K + point (2 * π / L) q‖ ≤ B)
    (hD : (A.card : ℝ) / (L * Q) ^ 3 ≤ D) (y : ℝ) :
    (∑ q ∈ A, phaseBound ℏ t (y - transferGap μ K (2 * π / L) q)) / L ^ 3 ≤
      2 * D / ℏ * Q + 16 * π * (2 * μ / ℏ ^ 2) / (2 * π) ^ 3 * B * log (t * Q ^ 2) +
        48 * π / ((2 * π) ^ 2 * ℏ) * B ^ 2 * (t / L) := by
  have := ℏ_pos
  have ht' := zero_lt_one.trans_le ht
  have hQ' := zero_lt_one.trans_le hQ
  have hh := div_pos two_pi_pos hL
  have hb := hh.trans_le hB
  let C := 8 * π * B * (2 * μ / ℏ ^ 2) / (2 * π / L) ^ 3
  let E := 24 * π * B ^ 2 / (2 * π / L) ^ 2
  have hU : ℏ / t ≤ (ℏ : ℝ) * Q ^ 2 :=
    (div_le_self ℏ_pos.le ht).trans (le_mul_of_one_le_right ℏ_pos.le (one_le_pow₀ hQ))
  have hs := sum_phaseBound_le_of_count A (fun q => y - transferGap μ K (2 * π / L) q)
    ℏ_pos ht' hU (by unfold C; positivity : 0 ≤ C) (by unfold E; positivity : 0 ≤ E)
    (fun _ hr => transferGap_count_le hμ hh hB ((div_pos ℏ_pos ht').le.trans hr.1) hK y)
  rw [show (ℏ : ℝ) * Q ^ 2 / (ℏ / t) = t * Q ^ 2 by field_simp] at hs
  refine (div_le_div_of_nonneg_right hs (pow_pos hL 3).le).trans ?_
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD zero_le_two) ℏ_pos.le)
    hQ'.le) le_rfl) le_rfl)
  unfold C E
  exact le_of_eq (by field_simp; ring)

private lemma shifted_outer_le (hμ : 0 < μ) (hL : 0 < L) (hh : 2 * π / L ≤ 1)
    (hQ : 1 ≤ Q) (hK : ‖K‖ ≤ R) (hD : (A.card : ℝ) / (L * Q) ^ 3 ≤ D)
    (t y : ℝ) (hA : ∀ q ∈ A, 4 * |R| + 1 + √(8 * μ / ℏ ^ 2) * √|y| < ‖point (2 * π / L) q‖) :
    (∑ q ∈ A, phaseBound ℏ t (y - transferGap μ K (2 * π / L) q)) / L ^ 3 ≤
      16 * μ / ℏ ^ 2 * (52 / (2 * π) ^ 3 + D) * Q := by
  have hQ' := zero_lt_one.trans_le hQ
  have hs : 2 * π / (L * Q) ≤ 1 := by
    rw [← div_div]
    exact (div_le_self (div_pos two_pi_pos hL).le hQ).trans hh
  have ht : (∑ q ∈ A, phaseBound ℏ t (y - transferGap μ K (2 * π / L) q)) ≤
      16 * μ / ℏ ^ 2 * ∑ q ∈ A, 1 / ‖point (2 * π / L) q‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hy : 0 ≤ √(8 * μ / ℏ ^ 2) * √|y| := by positivity
    have hr := hA q hq
    exact phaseBound_shifted_tail_le hμ _ _ _ (by linarith [le_abs_self R])
      (by linarith [abs_nonneg R]) (by linarith [abs_nonneg R])
  refine (div_le_div_of_nonneg_right ht (pow_pos hL 3).le).trans ?_
  rw [mul_div_assoc, mul_assoc _ _ Q, mul_comm _ Q]
  refine mul_le_mul_of_nonneg_left ((sum_inv_sq_volume_le hL hQ' hD).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (by linarith) (by positivity)) le_rfl) hQ'.le

/-- **Finite estimate for an arbitrary energy shift.** Sites within the
shifted energy region contribute a logarithmic term and a correction
for finite spacing. All remaining sites contribute a term linear in Q.
Individual sites may lie arbitrarily far beyond Q. -/
theorem shiftedPhase_le (hμ : 0 < μ) (hL : 0 < L) (hh : 2 * π / L ≤ 1)
    (ht : 1 ≤ t) (hQ : 1 ≤ Q) (hK : ‖K‖ ≤ R) (hD : (A.card : ℝ) / (L * Q) ^ 3 ≤ D)
    (y : ℝ) :
    let B := 5 * |R| + 1 + √(8 * μ / ℏ ^ 2) * √|y|
    (∑ q ∈ A, phaseBound ℏ t (y - transferGap μ K (2 * π / L) q)) / L ^ 3 ≤
      (2 * D / ℏ + 16 * μ / ℏ ^ 2 * (52 / (2 * π) ^ 3 + D)) * Q +
      16 * π * (2 * μ / ℏ ^ 2) / (2 * π) ^ 3 * B * log (t * Q ^ 2) +
      48 * π / ((2 * π) ^ 2 * ℏ) * B ^ 2 * (t / L) := by
  intro B
  let N := A.filter fun q => ‖point (2 * π / L) q‖ ≤ 4 * |R| + 1 + √(8 * μ / ℏ ^ 2) * √|y|
  have hN : N ⊆ A := Finset.filter_subset _ _
  have hc {S : Finset (Fin 3 → ℤ)} (hs : S ⊆ A) : (S.card : ℝ) / (L * Q) ^ 3 ≤ D :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs))
      (by have := zero_lt_one.trans_le hQ; positivity)).trans hD
  have hB : 2 * π / L ≤ B := by
    unfold B
    linarith only [hh, abs_nonneg R, show 0 ≤ √(8 * μ / ℏ ^ 2) * √|y| by positivity]
  have hn := shifted_inner_le (K := K) (A := N) hμ hL ht hQ hB (fun q hq =>
    (norm_add_le _ _).trans (by
      unfold B
      linarith only [hK, (Finset.mem_filter.mp hq).2, le_abs_self R])) (hc hN) y
  have hf := shifted_outer_le hμ hL hh hQ hK (hc (S := A \ N) Finset.sdiff_subset) t y (by
    intro q hq
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hq
    exact lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨ha, h⟩))
  rw [← Finset.sum_sdiff hN, add_div]
  exact (add_le_add hf hn).trans_eq (by ring)

end Finite

/-- **Uniform estimate in the shift y.** A fixed site count per (LQ)³
and bounded incident wave numbers suffice. The coefficient of the
constant term grows at most as Q + log t, independently of the largest
retained transfer. -/
theorem eventually_shiftedPhase_le {L t Q : ℕ → ℝ} {K : ℕ → Space3}
    {S : ℕ → Finset (Fin 3 → ℤ)}
    (hμ : 0 < μ) (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop)
    (hQ : Tendsto Q atTop atTop) (hm : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hK : ∀ᶠ n in atTop, ‖K n‖ ≤ R)
    (hD : ∀ᶠ n in atTop, ((S n).card : ℝ) / (L n * Q n) ^ 3 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ,
      (∑ q ∈ S n, phaseBound ℏ (t n) (y - transferGap μ (K n) (2 * π / L n) q)) /
        L n ^ 3 ≤ C * (Q n + log (t n)) + C * (√(t n / Q n) + t n / L n) * |y| := by
  have := ℏ_pos
  obtain ⟨C, hc, hb⟩ := exists_spectral_envelope
    (a := 2 * |D| / ℏ + 16 * μ / ℏ ^ 2 * (52 / (2 * π) ^ 3 + |D|))
    (b := 16 * π * (2 * μ / ℏ ^ 2) / (2 * π) ^ 3) (c := 48 * π / ((2 * π) ^ 2 * ℏ))
    (d := 5 * |R| + 1) (f := √(8 * μ / ℏ ^ 2))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  refine ⟨C, hc, ?_⟩
  have hh := (tendsto_const_nhds (x := 2 * π)).div_atTop hL
  filter_upwards [hL.eventually (eventually_gt_atTop 0), ht.eventually_ge_atTop 1,
    hQ.eventually_ge_atTop 1, hm.eventually_lt_const zero_lt_one,
    hh.eventually_lt_const zero_lt_one, hK, hD] with n hl ht' hq hm' hh' hk hd
  have htl : t n / L n ≤ 1 :=
    (div_le_div_of_nonneg_right (le_self_pow₀ ht' (by decide : (2 : ℕ) ≠ 0)) hl.le).trans hm'.le
  intro y
  exact (shiftedPhase_le hμ hl hh'.le ht' hq hk (hd.trans (le_abs_self D)) y).trans
    (hb hl ht' hq htl y)

end PhyslibColdAtoms.Mixtures.Contact
