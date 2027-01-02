/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhyslibColdAtoms.Mixtures.SpectralBounds
import PhyslibColdAtoms.Mixtures.SpectralCost

/-!
# The exact collision coefficient from a bounded energy interval

## Overview

Projection onto the spectrum of the interacting Hamiltonian retains
oscillation in the outer time integral of the Dyson error. It is enough
to bound the shifted phase sum in a fixed interval about the incident
energy. There it is at most a constant times L³(Q + log t). Outside
the interval, the squared phase sum at a fixed shorter time costs only
a constant times L³.

Consequently the squared state error in units of the scaled rate is
bounded by a constant times ε²(Q + log t)² + 1/t. This tends to zero
whenever ε(Q + log t) tends to zero. The leading finite-box rate then
gives the coefficient 4πa²v for the exact evolution.

## Key results

* `eventually_pairErrorCost_le` gives two bounds with fixed constants.
* `tendsto_pairErrorCost` shows decay using only the estimate on a
  bounded interval of shifts.
* `tendsto_exactRate_spectral_of_count` gives the exact coefficient for
  general transfer sets, and `tendsto_exactRate_spectral` for cubes.

## Hypotheses

Take positive masses and a real contact coupling εg. The side L, time t
and cut-off Q tend to infinity with t²/L → 0. The relative speed tends
to v, which may be zero. The number of sites including zero divided by
(LQ)³ stays bounded. The scale ε is eventually nonzero and satisfies
ε(Q + log t) → 0. For the exact rate, cover every nonzero transfer
through Q and take g = 2πℏ²a/μ with reduced mass μ. These conditions
are sufficient. They give no necessity claim about the true error and
exclude fixed nonzero coupling.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering Scattering.RelativeStates
open scoped Topology

variable {m₁ m₂ v D : ℝ} {L t Q ε : ℕ → ℝ} {p i : ℕ → Fin 3 → ℤ}
  {S : ℕ → Finset (Fin 3 → ℤ)}

private lemma eventually_small (g C : ℝ)
    (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hweak : Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, |ε n * g| * (C * (Q n + log (t n))) ≤ 1 / 2 := by
  have h := hweak.abs.const_mul (|g| * C)
  rw [abs_zero, mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    ht.eventually_ge_atTop 1, hQ.eventually_ge_atTop 0] with n hn ht' hq
  refine le_trans (le_of_eq ?_) hn
  rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg hq (log_nonneg ht'))]
  ring

/-- **Two uniform error estimates.** Both bounds hold with the same
constants M and C. In the second, take τ = ℏ so the exact gap window
has half-width 2. The term from its complement is independent of Q. -/
theorem eventually_pairErrorCost_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (g : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hweak : Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0))
    (hcount : ∀ᶠ n in atTop,
      ((insert (0 : Fin 3 → ℤ) (S n)).card : ℝ) / (L n * Q n) ^ 3 ≤ D) :
    ∃ M N C : ℝ, 0 < M ∧ 0 < N ∧ 0 < C ∧ ∀ᶠ n in atTop,
      let E := pairErrorCost m₁ m₂ (L n) g (t n) (ε n) (p n) (i n) (S n)
      E ≤ spectralCostBound (L n) (t n) (Q n) (ε n) g M C D ∧
      E ≤ 36 * (ε n * (C * (Q n + log (t n)))) ^ 2 * g ^ 4 * M + 121 * g ^ 2 * N / t n := by
  let μ := reducedMass m₁ m₂
  let K := fun n => relativeVector m₁ m₂ (L n) (p n) (i n)
  let k := μ * v / ℏ
  have hμ : 0 < μ := reducedMass_pos h₁ h₂
  have hk : Tendsto (fun n => ‖K n‖) atTop (𝓝 k) := by
    simp only [K, norm_relativeVector h₁ h₂, relative, RelativeStates.incoming]
    exact (hv.const_mul μ).div_const _
  have hK : ∀ᶠ n in atTop, ‖K n‖ ≤ k + 1 := hk.eventually (ge_mem_nhds (lt_add_one k))
  obtain ⟨M, hm, hu⟩ := eventually_phaseSquare_le hμ hL ht hmesh hK
  obtain ⟨N, hn, hw⟩ := eventually_phaseSquare_fixed_le hμ hL le_rfl hK
  obtain ⟨B, hb, hx⟩ := eventually_shiftedPhase_le hμ hL ht hQ hmesh hK hcount
  obtain ⟨F, _, hy⟩ := eventually_shiftedPhase_window_le hμ hL ht hQ hmesh hK hcount
    (show (0 : ℝ) ≤ 2 * ℏ / ℏ by have := ℏ_pos; positivity)
  let C := max B F
  have hc : 0 < C := hb.trans_le (le_max_left _ _)
  refine ⟨M, N, C, hm, hn, hc, ?_⟩
  filter_upwards [hL.eventually (eventually_gt_atTop 0), ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (ℏ : ℝ), hQ.eventually (eventually_gt_atTop 0), hε,
    eventually_small g C ht hQ hweak, hcount, hu, hw, hx, hy]
    with n hl ht' htτ hq he hs hd hu' hw' hx' hy'
  have ht₀ := zero_lt_one.trans_le ht'
  have hlog := log_nonneg ht'
  have hBC : B ≤ C := le_max_left _ _
  have hFC : F ≤ C := le_max_right _ _
  constructor
  · refine pairErrorCost_le_spectral h₁ h₂ hl he ht₀ hq (p n) (i n) hc.le hs hd (hu' _) ?_
    intro y
    refine (hx' y).trans ?_
    gcongr
  · refine pairErrorCost_le_window h₁ h₂ hl he ℏ_pos htτ (p n) (i n) (S n) hs
      (hu' _) (hw' _) ?_
    intro y h
    exact (hy' y h).trans (mul_le_mul_of_nonneg_right hFC (by positivity))

/-- **Decay of the true squared state error in rate units.**
The transfers need not cover a ball for this estimate. -/
theorem tendsto_pairErrorCost (h₁ : 0 < m₁) (h₂ : 0 < m₂) (g : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hweak : Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0))
    (hcount : ∀ᶠ n in atTop,
      ((insert (0 : Fin 3 → ℤ) (S n)).card : ℝ) / (L n * Q n) ^ 3 ≤ D) :
    Tendsto (fun n => pairErrorCost m₁ m₂ (L n) g (t n) (ε n) (p n) (i n) (S n))
      atTop (𝓝 0) := by
  obtain ⟨M, N, C, _, _, _, hb⟩ :=
    eventually_pairErrorCost_le h₁ h₂ g hL ht hQ hmesh hv hε hweak hcount
  have h := (((((hweak.const_mul C).pow 2).const_mul 36).mul_const (g ^ 4)).mul_const M).add
    ((tendsto_const_nhds (x := 121 * g ^ 2 * N)).div_atTop ht)
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hL.eventually (eventually_gt_atTop 0), ht.eventually (eventually_gt_atTop 0)]
      with n hl hn
    unfold pairErrorCost
    positivity
  filter_upwards [hb] with n hn
  simpa only [mul_left_comm C (ε n)] using hn.2

/-- **Exact collision coefficient.** The cardinality condition permits
additional transfers at arbitrary distances. The incident site is
included exactly once, whether or not S contains zero. -/
theorem tendsto_exactRate_spectral_of_count (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hweak : Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0))
    (hS : ∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n))
    (hcount : ∀ᶠ n in atTop,
      ((insert (0 : Fin 3 → ℤ) (S n)).card : ℝ) / (L n * Q n) ^ 3 ≤ D) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n => L n ^ 3 *
      (exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) (S n) / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  intro g
  have hl := hL.eventually (eventually_gt_atTop 0)
  have hn := ht.eventually (eventually_gt_atTop 0)
  let δ := fun n => pairStateError m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) (S n) / ε n ^ 2
  refine tendsto_exactRate_of_state h₁ h₂ g L t ε p i S (hl.and (hn.and hε))
    (tendsto_finiteRate_joint h₁ h₂ a hL ht hQ hmesh hv hS) (δ := δ) ?_ ?_
  · filter_upwards [hε] with n he
    unfold δ
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 he)]
  refine (tendsto_pairErrorCost h₁ h₂ g hL ht hQ hmesh hv hε hweak hcount).congr' ?_
  filter_upwards [hε] with n he
  exact pairErrorCost_eq _ _ _ _ _ he _ _ _

/-- **Exact coefficient in the rounded cube.** Both time and cut-off
can be chosen independently, subject to the mesh and coupling conditions.
The scale ε may change sign along the sequence. -/
theorem tendsto_exactRate_spectral (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hweak : Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0)) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n =>
      let S := cutoffCube (2 * π / L n) (Q n)
      L n ^ 3 * (exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  obtain ⟨hs, hd⟩ := eventually_cube_bounds hL hQ
  exact tendsto_exactRate_spectral_of_count h₁ h₂ a hL ht hQ hmesh hv hε hweak hs hd

end PhyslibColdAtoms.Mixtures.Contact
