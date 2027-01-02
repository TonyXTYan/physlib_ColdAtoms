/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.CoherentWeight
import PhyslibColdAtoms.Mixtures.TransferWindow
import PhyslibQuantumMechanics.Dynamics.PhaseAverage

/-!
# The contribution of large transfers to the coherent phase sum

## Overview

The real parts of the integrated return phases all have the same sign
at positive energy gaps. Outside a fixed cube through R the gaps are
positive. After averaging for long enough, the projection of each of
these phases onto the negative real axis is at least half the inverse
gap. The modes inside the cube may have either sign of gap, so their
separate phase weights bound the loss from cancellation.

Coverage through Q forces the inclusion of a cube through Q/4. Within
it the gaps are at most a constant times Q². The number of sites in this
cube per unit volume grows at least as Q³. After removing the fixed cube
the resulting lower bound grows at least linearly in Q.

## Key results

* `coherentWeight_volume_lower` compares the coherent weight and the
  possible loss inside the fixed cube with an explicit lower bound.
* `eventually_coherentWeight_volume_lower` gives a positive multiple of Q
  for growing boxes, times and cut-offs.

## Hypotheses

Assume positive reduced mass, box side L, time t and radii R and Q.
The fixed R is at least four times the incident relative wave number.
Cover all nonzero transfers through Q. For the finite estimate take
Q ≥ R, spacing 2π/L ≤ Q/4 and tħ²R²/(4μ) ≥ 2ħ. These inequalities hold
eventually as L, t and Q grow. The lower bound concerns a phase weight
plus the possible loss, and gives no lower bound on the actual state error.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering
open PhyslibQuantumMechanics.Dynamics.Transitions

section

variable {μ L t Q R : ℝ} {K : Space3} {S : Finset (Fin 3 → ℤ)}

/-- **Lower bound after projection.** Every retained mode outside the
cube through R has positive gap. Count only those inside the smaller
cube through Q/4, and allow all sites within the cube through R to
cancel part of their contribution. -/
theorem coherentWeight_volume_lower (hμ : 0 < μ) (hL : 0 < L) (ht : 0 < t)
    (hQ : 0 < Q) (hR : 0 < R) (hK : 4 * ‖K‖ ≤ R) (hRQ : R ≤ Q)
    (hh : 2 * π / L ≤ Q / 4) (htime : 2 * ℏ ≤ t * (ℏ ^ 2 * R ^ 2 / (4 * μ)))
    (hS : Covers (2 * π / L) Q S) :
    let A := insert (0 : Fin 3 → ℤ) S
    let h := 2 * π / L
    ((1 / (4 * π)) ^ 3 * Q ^ 3 - (R / π + 3 / L) ^ 3) / (2 * ((2 * ℏ ^ 2 / μ) * Q ^ 2)) ≤
      coherentWeight μ K h t A / L ^ 3 + phaseSum μ K h t (A ∩ cutoffCube h R) / L ^ 3 := by
  intro A h
  let N := cutoffCube h R
  let B := cutoffCube h (Q / 4) \ N
  let gap := transferGap μ K h
  let U := 2 * ℏ ^ 2 / μ * Q ^ 2
  have := ℏ_pos
  have hp : 0 < h := div_pos two_pi_pos hL
  have hb : B ⊆ A \ N :=
    Finset.sdiff_subset_sdiff (innerCube_subset_of_covers hp hh hS) (Finset.Subset.refl _)
  have hgap (q : Fin 3 → ℤ) (hq : q ∉ N) : ℏ ^ 2 * R ^ 2 / (4 * μ) ≤ gap q :=
    transferGap_outer_lower hμ hp hR hK hq
  have hg (q) (hq : q ∈ A \ N) : 0 < gap q :=
    lt_of_lt_of_le (by positivity) (hgap q (Finset.mem_sdiff.mp hq).2)
  have hs (q) (hq : q ∈ B) : 2 * ℏ ≤ t * gap q :=
    htime.trans (mul_le_mul_of_nonneg_left (hgap q (Finset.mem_sdiff.mp hq).2) ht.le)
  have hsum : (B.card : ℝ) / (2 * U) ≤
      coherentWeight μ K h t A + phaseSum μ K h t (A ∩ N) := by
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add, coherentWeight, mul_div_cancel₀ _ ht.ne']
    calc
      _ = ∑ _q ∈ B, t / (2 * U) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ q ∈ B, t / (2 * gap q) := by
        refine Finset.sum_le_sum fun q hq => div_le_div_of_nonneg_left ht.le
          (mul_pos zero_lt_two (hg q (hb hq))) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        exact transferGap_inner_upper hμ hp hh (by linarith [norm_nonneg K] : ‖K‖ ≤ Q)
          (Finset.mem_sdiff.mp hq).1
      _ ≤ _ := integral_norm_sum_phaseIntegral_ge gap ℏ_pos ht.le hb hg hs
  rw [← add_div]
  refine (div_le_div_of_nonneg_right (innerCube_sdiff_volume_lower hL hQ hR)
    (by positivity : 0 ≤ 2 * U)).trans ?_
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right hsum (by positivity)

end

/-- **Linear growth after allowing for the fixed cube.** The coherent
weight and the sum of the separate weights in the cube through R,
divided by volume, together exceed a fixed positive multiple of Q
for all sufficiently large boxes, times and cut-offs. -/
theorem eventually_coherentWeight_volume_lower {μ R : ℝ} {L t Q : ℕ → ℝ}
    {K : ℕ → Space3} {S : ℕ → Finset (Fin 3 → ℤ)} (hμ : 0 < μ) (hR : 0 < R)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hK : ∀ᶠ n in atTop, 4 * ‖K n‖ ≤ R) (hS : ∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
      let A := insert (0 : Fin 3 → ℤ) (S n)
      let h := 2 * π / L n
      b * Q n ≤ coherentWeight μ (K n) h (t n) A / L n ^ 3 +
        phaseSum μ (K n) h (t n) (A ∩ cutoffCube h R) / L n ^ 3 := by
  let d := (1 / (4 * π)) ^ 3
  let c := 2 * ℏ ^ 2 / μ
  have := ℏ_pos
  have hd : 0 < d := by unfold d; positivity
  have hc : 0 < c := by unfold c; positivity
  refine ⟨d / (4 * c), by positivity, ?_⟩
  have ht' := (ht.atTop_mul_const (show 0 < ℏ ^ 2 * R ^ 2 / (4 * μ) by positivity)).eventually
    (eventually_ge_atTop (2 * (ℏ : ℝ)))
  have hq' := (((tendsto_pow_atTop (n := 3) (by decide)).comp hQ).const_mul_atTop
    (half_pos hd)).eventually (eventually_ge_atTop ((R / π + 3) ^ 3))
  filter_upwards [hL.eventually (eventually_ge_atTop 1), ht.eventually (eventually_gt_atTop 0),
    hQ.eventually (eventually_ge_atTop R), hQ.eventually (eventually_ge_atTop (4 * (2 * π))),
    ht', hq', hK, hS] with n hl htn hr hm htime hlarge hk hs
  have hl' := zero_lt_one.trans_le hl
  have hqn := hR.trans_le hr
  have hh : 2 * π / L n ≤ Q n / 4 := (div_le_self two_pi_pos.le hl).trans (by linarith)
  have hsmall : (R / π + 3 / L n) ^ 3 ≤ d / 2 * Q n ^ 3 := by
    refine le_trans ?_ hlarge
    gcongr
    exact div_le_self (by norm_num) hl
  refine le_trans ?_ (coherentWeight_volume_lower hμ hl' htn hqn hR hk hr hh htime hs)
  change d / (4 * c) * Q n ≤ (d * Q n ^ 3 - (R / π + 3 / L n) ^ 3) / (2 * (c * Q n ^ 2))
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = d / 2 * Q n ^ 3 := by field_simp; norm_num
    _ ≤ _ := by linarith only [hsmall]

end PhyslibColdAtoms.Mixtures.Contact
