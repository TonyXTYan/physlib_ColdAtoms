/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.GapCount
import PhyslibColdAtoms.Mixtures.PhaseEstimate
import PhyslibQuantumMechanics.Dynamics.PhaseCounting

/-!
# The sum of squared phase bounds for a free pair

## Overview

The integrated phase for an energy gap Δ is bounded in norm by t/ħ
and, off resonance, by 2/|Δ|. Count the sites carrying large weights
by the volume of an energy shell. Integrating the counts shows that
the sum of the squared bounds per unit volume in a fixed region grows
at most linearly in time, apart from a term due to lattice spacing.

Far from the incident mode the energy gap grows at least quadratically
in the transfer length. The squared bound then decays at least as fast
as the inverse fourth power. In three dimensions this tail is summable
and its bound per unit volume is independent of time and of the cut-off.

## Key results

* `sum_inv_fourth_tail_le` bounds the exterior sum on the lattice.
* `phaseSquare_le` combines the two estimates for a finite set of transfers.
* `exists_phaseSquare_uniform_le` gives a uniform bound on finite boxes.
* `eventually_phaseSquare_le_of_linear` allows time up to a multiple of L.
* `eventually_phaseSquare_le` bounds the sum divided by volume and time.

## Hypotheses

Use a positive reduced mass and free kinetic energies. The finite estimate
takes a positive lattice spacing h, time t ≥ ħ and a radius Q at least
2h and at least four times the incident wave number. For growing boxes
assume bounded incident wave numbers, t and L tending to infinity and
t eventually bounded by a fixed positive multiple of L. This includes
t²/L tending to zero. No covering or count condition is needed on the
transfer set.
-/

namespace PhyslibColdAtoms.BoxSum

open MeasureTheory Real Scattering

/-- **Inverse fourth powers on the transfer lattice.** For a site of
length at least Q the points of its cell have length at least Q/2 and
at most 3/2 times the length of the site. -/
theorem sum_inv_fourth_tail_le {h Q : ℝ} {A : Finset (Fin 3 → ℤ)}
    (hh : 0 < h) (hQ : 2 * h ≤ Q) (hA : ∀ q ∈ A, Q ≤ ‖point h q‖) :
    h ^ 3 * (∑ q ∈ A, 1 / ‖point h q‖ ^ 4) ≤ 81 * π / (2 * Q) := by
  let u := fun q => if q ∈ A then 1 / ‖point h q‖ ^ 4 else 0
  have hu : HasSum u (∑ q ∈ A, 1 / ‖point h q‖ ^ 4) := by
    have hu' : HasSum u (∑ q ∈ A, u q) :=
      hasSum_sum_of_ne_finset_zero fun _ hq => ite_eq_right hq
    simpa [u] using hu'
  let D := {x : Space3 | Q / 2 ≤ ‖x‖}
  have hD : MeasurableSet D := measurableSet_le measurable_const measurable_norm
  have hR : 0 < Q / 2 := by linarith
  rw [← hu.tsum_eq, ← integral_sample hh hu.summable]
  refine (integral_mono (integrable_sample hh hu.summable)
    ((integrable_indicator_iff hD).mpr (integrable_inv_fourth_tail hR ((3 / 2) ^ 4))) ?_).trans_eq ?_
  · intro x
    unfold sample u
    split
    · rename_i hx
      have hy := hA _ hx
      have hd := norm_sub_nearest_le hh x
      have hlow : Q / 2 ≤ ‖x‖ := by
        linarith [norm_le_norm_add_norm_sub x (point h (nearest h x))]
      have hhigh : ‖x‖ ≤ 3 / 2 * ‖point h (nearest h x)‖ := by
        linarith [norm_le_norm_sub_add x (point h (nearest h x))]
      rw [Set.indicator_of_mem (show x ∈ D from hlow),
        div_le_div_iff₀ (pow_pos (by linarith) _) (pow_pos (hR.trans_le hlow) _), one_mul,
        ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hhigh _
    · exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · rw [integral_indicator hD, integral_inv_fourth_tail hR]
    ring

end PhyslibColdAtoms.BoxSum

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering
open PhyslibQuantumMechanics.Dynamics.Transitions
open scoped Topology

variable {μ h t Q : ℝ} {K : Space3} {A : Finset (Fin 3 → ℤ)}

private lemma phaseSquare_inner_le (hμ : 0 < μ) (hh : 0 < h) (ht : ℏ ≤ t)
    (hQ : 2 * h ≤ Q) (hK : 4 * ‖K‖ ≤ Q) (hA : ∀ q ∈ A, ‖point h q‖ ≤ Q) :
    h ^ 3 * (∑ q ∈ A, phaseBound ℏ t (transferGap μ K h q) ^ 2) ≤
      128 * π * (2 * Q) ^ 3 + 8 * (8 * π * (2 * Q) * (2 * μ / ℏ ^ 2)) * (t / ℏ) +
        4 * (24 * π * (2 * Q) ^ 2) * h * (t / ℏ) ^ 2 := by
  have := ℏ_pos
  have hp : 0 < Q := by linarith
  have hB : h ≤ 2 * Q := by linarith
  have hb (q) (hq : q ∈ A) : ‖K + point h q‖ ≤ 2 * Q :=
    (norm_add_le _ _).trans (by linarith [hA q hq])
  have hcard : h ^ 3 * (A.card : ℝ) ≤ 32 * π * (2 * Q) ^ 3 := by
    refine (energyShell_volume_le (y := 0) (r := (2 * Q) ^ 2) hh hB (sq_nonneg _) hb ?_).trans ?_
    · intro q hq
      rw [sub_zero, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb q hq) _
    · calc
        _ ≤ 8 * π * (2 * Q) * ((2 * Q) ^ 2 + 3 * (2 * Q) * (2 * Q)) := by gcongr
        _ = _ := by ring
  have ht' := ℏ_pos.trans_le ht
  let C := 8 * π * (2 * Q) * (2 * μ / ℏ ^ 2) / h ^ 3
  let D := 24 * π * (2 * Q) ^ 2 / h ^ 2
  have hc (r) (hr : r ∈ Set.Icc (ℏ / t) 1) :
      ((A.filter fun q => |transferGap μ K h q| ≤ r).card : ℝ) ≤ C * r + D := by
    simpa only [zero_sub, abs_neg] using transferGap_count_le hμ hh hB
      ((div_pos ℏ_pos ht').le.trans hr.1) hb 0
  have hs := sum_phaseBound_sq_le_of_count A (transferGap μ K h) ℏ_pos ht'
    ((div_le_one ht').mpr ht) (by unfold C; positivity : 0 ≤ C) (by unfold D; positivity : 0 ≤ D) hc
  refine (mul_le_mul_of_nonneg_left hs (pow_pos hh 3).le).trans ?_
  calc
    _ = 4 * (h ^ 3 * A.card) + 8 * (8 * π * (2 * Q) * (2 * μ / ℏ ^ 2)) * (t / ℏ) +
        4 * (24 * π * (2 * Q) ^ 2) * h * (t / ℏ) ^ 2 := by
      unfold C D
      field_simp
    _ ≤ _ := add_le_add (add_le_add (by linarith only [hcard]) le_rfl) le_rfl

private lemma phaseSquare_outer_le (hμ : 0 < μ) (hh : 0 < h) (ht : 0 ≤ t)
    (hQ : 2 * h ≤ Q) (hK : 4 * ‖K‖ ≤ Q) (hA : ∀ q ∈ A, Q ≤ ‖point h q‖) :
    h ^ 3 * (∑ q ∈ A, phaseBound ℏ t (transferGap μ K h q) ^ 2) ≤
      (8 * μ / ℏ ^ 2) ^ 2 * (81 * π / (2 * Q)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inv_fourth_tail_le hh hQ hA) (sq_nonneg _))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos hh 3).le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hp : 0 < ‖point h q‖ := (show 0 < Q by linarith).trans_le (hA q hq)
  have hb := phaseBound_tail_le hμ h (2 * t) (hK.trans (hA q hq)) hp
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hb
  refine (pow_le_pow_left₀ (phaseBound_nonneg ℏ_pos ht _) hb 2).trans_eq ?_
  rw [mul_pow, div_pow (1 : ℝ), one_pow, ← pow_mul]

/-- **Finite sum of squared phase bounds.** The radius Q separates
the bounded and exterior regions. The first two terms are independent
of time. The last term accounts for the finite lattice spacing. -/
theorem phaseSquare_le (hμ : 0 < μ) (hh : 0 < h) (ht : ℏ ≤ t)
    (hQ : 2 * h ≤ Q) (hK : 4 * ‖K‖ ≤ Q) (A : Finset (Fin 3 → ℤ)) :
    h ^ 3 * (∑ q ∈ A, phaseBound ℏ t (transferGap μ K h q) ^ 2) ≤
      128 * π * (2 * Q) ^ 3 + (8 * μ / ℏ ^ 2) ^ 2 * (81 * π / (2 * Q)) +
      (8 * (8 * π * (2 * Q) * (2 * μ / ℏ ^ 2)) / ℏ) * t +
      (4 * (24 * π * (2 * Q) ^ 2) / ℏ ^ 2) * h * t ^ 2 := by
  let N := A.filter fun q => ‖point h q‖ ≤ Q
  have hnear := phaseSquare_inner_le (A := N) hμ hh ht hQ hK
    (fun _ hq => (Finset.mem_filter.mp hq).2)
  have hfar := phaseSquare_outer_le (A := A \ N) hμ hh (ℏ_pos.le.trans ht) hQ hK (by
    intro q hq
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hq
    exact le_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨ha, h⟩))
  rw [← Finset.sum_sdiff (show N ⊆ A from Finset.filter_subset _ _), mul_add]
  exact (add_le_add hfar hnear).trans_eq (by ring)

private lemma scale_square {a b c D L t x : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hL : 0 < L) (ht : ℏ ≤ t) (htL : t ≤ D * L)
    (hx : (2 * π / L) ^ 3 * x ≤ a + b * t + c * (2 * π / L) * t ^ 2) :
    x / (L ^ 3 * t) ≤ (a / ℏ + b + c * (2 * π * D)) / (2 * π) ^ 3 := by
  have hp := ℏ_pos.trans_le ht
  have hbar := ℏ_pos
  have hscale : 2 * π / L * t ≤ 2 * π * D := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hL, mul_assoc (2 * π) D]
    exact mul_le_mul_of_nonneg_left htL two_pi_pos.le
  calc
    _ = (2 * π / L) ^ 3 * x / ((2 * π) ^ 3 * t) := by field_simp
    _ ≤ ((a / ℏ + b + c * (2 * π * D)) * t) / ((2 * π) ^ 3 * t) := by
      refine div_le_div_of_nonneg_right (hx.trans ?_) (by positivity)
      have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hc) hp.le
      have ha' : a ≤ a / ℏ * t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ℏ_pos]
        exact mul_le_mul_of_nonneg_left ht ha
      linarith only [hs, ha']
    _ = _ := by field_simp

/-- **Bound per unit volume and time.** When the spacing is at most
one, a single constant works for all times in [ℏ, DL], all incident
wave numbers up to R and all finite sets. -/
theorem exists_phaseSquare_uniform_le {μ D : ℝ} (hμ : 0 < μ) (R : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L t : ℝ} {K : Space3}, 0 < L → 2 * π / L ≤ 1 →
      ℏ ≤ t → t ≤ D * L → ‖K‖ ≤ R → ∀ A : Finset (Fin 3 → ℤ),
      (∑ q ∈ A, phaseBound ℏ t (transferGap μ K (2 * π / L) q) ^ 2) / (L ^ 3 * t) ≤ C := by
  let Q := 4 * |R| + 2
  have hQ : 0 < Q := by unfold Q; positivity
  have := ℏ_pos
  let a := 128 * π * (2 * Q) ^ 3 + (8 * μ / ℏ ^ 2) ^ 2 * (81 * π / (2 * Q))
  let b := 8 * (8 * π * (2 * Q) * (2 * μ / ℏ ^ 2)) / ℏ
  let c := 4 * (24 * π * (2 * Q) ^ 2) / ℏ ^ 2
  refine ⟨(a / ℏ + b + c * (2 * π * D)) / (2 * π) ^ 3, by unfold a b c; positivity, ?_⟩
  intro L t K hl hh ht hd hk A
  refine scale_square (by unfold a; positivity) (by unfold c; positivity) hl ht hd ?_
  exact phaseSquare_le hμ (div_pos two_pi_pos hl) ht (Q := Q)
    (by unfold Q; linarith [abs_nonneg R]) (by unfold Q; linarith [le_abs_self R]) A

/-- **Uniform bound for times at most linear in the side length.**
The sum divided by volume and time is eventually bounded independently
of the choice and size of the transfer set. -/
theorem eventually_phaseSquare_le_of_linear {μ R D : ℝ} {L t : ℕ → ℝ} {K : ℕ → Space3}
    (hμ : 0 < μ) (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop)
    (hD : 0 < D) (htL : ∀ᶠ n in atTop, t n ≤ D * L n)
    (hK : ∀ᶠ n in atTop, ‖K n‖ ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ A : Finset (Fin 3 → ℤ),
      (∑ q ∈ A, phaseBound ℏ (t n) (transferGap μ (K n) (2 * π / L n) q) ^ 2) /
        (L n ^ 3 * t n) ≤ C := by
  obtain ⟨C, hc, hu⟩ := exists_phaseSquare_uniform_le hμ R hD
  refine ⟨C, hc, ?_⟩
  have hh := (tendsto_const_nhds (x := 2 * π)).div_atTop hL
  filter_upwards [hL.eventually (eventually_gt_atTop 0), ht.eventually_ge_atTop (ℏ : ℝ),
    htL, hK, hh.eventually_lt_const zero_lt_one] with n hl hn hd hk hh'
  exact hu hl hh'.le hn hd hk

/-- **Uniform bound in the collision limit.** The mesh condition
t²/L → 0 ensures that t is eventually at most L. -/
theorem eventually_phaseSquare_le {μ R : ℝ} {L t : ℕ → ℝ} {K : ℕ → Space3}
    (hμ : 0 < μ) (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop)
    (hm : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hK : ∀ᶠ n in atTop, ‖K n‖ ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ A : Finset (Fin 3 → ℤ),
      (∑ q ∈ A, phaseBound ℏ (t n) (transferGap μ (K n) (2 * π / L n) q) ^ 2) /
        (L n ^ 3 * t n) ≤ C := by
  refine eventually_phaseSquare_le_of_linear hμ hL ht zero_lt_one ?_ hK
  filter_upwards [hL.eventually (eventually_gt_atTop 0), ht.eventually_ge_atTop 1,
    hm.eventually_lt_const zero_lt_one] with n hl hn hm'
  rw [one_mul]
  exact (le_self_pow₀ hn (by decide : (2 : ℕ) ≠ 0)).trans ((div_lt_one hl).mp hm').le

end PhyslibColdAtoms.Mixtures.Contact
