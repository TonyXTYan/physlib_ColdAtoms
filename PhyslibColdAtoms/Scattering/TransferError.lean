/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TransferCells
import PhyslibColdAtoms.Scattering.TransferTail

/-!
# Errors from a finite set of momentum transfers and a finite box

## Overview

Two approximations enter a transfer sum. Keeping only finitely many lattice
points loses the tail beyond a physical cut-off Q. Replacing the full lattice
by a continuum changes the values within each cell and restores the omitted
incident mode. A second radius R separates the region where a local Lipschitz
estimate is useful from the region where decay suffices. It can be chosen
independently of Q.

## Key results

* `covers_cutoffCube` constructs a finite set containing all required modes.
* `cutoff_error_le` bounds the omitted sum by a constant divided by Q.
* `lattice_error_le` bounds the error between the full sum and the integral.

## Hypotheses

The summand may depend on direction. Its values at nonzero sites are summable
and its magnitude is bounded by C/‖x‖⁴ in the specified exterior region.
The lattice estimate also assumes integrability and a Lipschitz bound out to
R + h. The spacing h is positive and at most half the relevant radius.
-/

namespace PhyslibColdAtoms.BoxSum

open MeasureTheory Real Scattering Set

noncomputable section

variable {h Q R D C : ℝ} {S : Finset (Fin 3 → ℤ)} {F : Space3 → ℝ}

/-- A cut-off Q requires every nonzero transfer of length at most Q.
Extra sites are allowed, and membership of the zero site is immaterial. -/
def Covers (h Q : ℝ) (S : Finset (Fin 3 → ℤ)) : Prop :=
  ∀ n : Fin 3 → ℤ, n ≠ 0 → ‖point h n‖ ≤ Q → n ∈ S

/-- A finite cube of transfer labels with half-width ⌈Q/h⌉ in each direction. -/
def cutoffCube (h Q : ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(⌈Q / h⌉₊ : ℤ)) (⌈Q / h⌉₊ : ℤ)

/-- The cube at spacing h includes the whole ball of radius Q. -/
theorem covers_cutoffCube (hh : 0 < h) (Q : ℝ) : Covers h Q (cutoffCube h Q) := by
  intro n _ hn
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hi := (PiLp.norm_apply_le (point h n) i).trans hn
  change ‖h * (n i : ℝ)‖ ≤ Q at hi
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hh, ← le_div_iff₀' hh] at hi
  exact_mod_cast abs_le.mp (hi.trans (Nat.le_ceil _))

private lemma shifted_tail {x y : Space3} {b : ℝ} (hC : 0 ≤ C)
    (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hxy : ‖x‖ ≤ b * ‖y‖)
    (hb : ‖F y‖ ≤ C / ‖y‖ ^ 4) :
    ‖F y‖ ≤ b ^ 4 * C / ‖x‖ ^ 4 := by
  refine hb.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
  have hp := pow_le_pow_left₀ hx.le hxy 4
  rw [mul_pow] at hp
  exact (mul_le_mul_of_nonneg_left hp hC).trans_eq (by ring)

/-- **Error from truncation.** A missing site lies beyond Q. Its cell lies
outside Q/2 and every point in it is at most 3/2 times as far from the origin
as the site. Integrating this comparison gives the factor 8π(3/2)⁴. -/
theorem cutoff_error_le (hh : 0 < h) (hQ : 2 * h ≤ Q) (hC : 0 ≤ C)
    (hS : Covers h Q S) (hs : Summable (transfer F h))
    (hb : ∀ x, Q ≤ ‖x‖ → ‖F x‖ ≤ C / ‖x‖ ^ 4) :
    |h ^ 3 * (∑ n ∈ S, transfer F h n) - h ^ 3 * ∑' n, transfer F h n| ≤
      81 * π * C / (2 * Q) := by
  let u := (S : Set (Fin 3 → ℤ))ᶜ.indicator (transfer F h)
  have hu : Summable u := hs.indicator _
  have he (x : Space3) (hx : sample u h x ≠ 0) :
      Q < ‖point h (nearest h x)‖ ∧ sample u h x = F (point h (nearest h x)) := by
    have hn : nearest h x ∉ S := by
      intro hn
      exact hx (indicator_of_notMem (notMem_compl_iff.mpr hn) _)
    have hv : sample u h x = transfer F h (nearest h x) := indicator_of_mem hn _
    have hz : nearest h x ≠ 0 := by
      intro hz
      exact hx (by rw [hv, hz]; simp [transfer])
    exact ⟨lt_of_not_ge (fun hl => hn (hS _ hz hl)), by rw [hv, transfer, ite_eq_right hz]⟩
  have hq : 0 < Q / 2 := by linarith
  have hz (x : Space3) (hx : x ∉ {x : Space3 | Q / 2 ≤ ‖x‖}) :
      ‖sample u h x‖ = 0 := by
    rw [norm_eq_zero]
    by_contra hn
    have hx' : ‖x‖ < Q / 2 := lt_of_not_ge hx
    linarith only [(he x hn).1, norm_le_norm_add_norm_sub x (point h (nearest h x)),
      norm_sub_nearest_le hh x, hx', hQ]
  have htail (x : Space3) (hx : Q / 2 ≤ ‖x‖) :
      ‖sample u h x‖ ≤ (3 / 2 : ℝ) ^ 4 * C / ‖x‖ ^ 4 := by
    by_cases hn : sample u h x = 0
    · rw [hn, norm_zero]
      positivity
    obtain ⟨hp, hv⟩ := he x hn
    rw [hv]
    apply shifted_tail hC (hq.trans_le hx) (by linarith) _ (hb _ hp.le)
    linarith only [norm_le_norm_sub_add x (point h (nearest h x)),
      norm_sub_nearest_le hh x, hQ, hp]
  have heq := hs.sum_add_tsum_compl (s := S)
  rw [tsum_subtype] at heq
  rw [abs_sub_comm, ← mul_sub, ← heq, add_sub_cancel_left,
    ← integral_sample hh hu, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact (integral_tail_le hq (integrable_sample hh hu) htail).trans_eq (by ring)

/-- **Error from the reciprocal lattice.** The terms are the variation inside
the ball, the missing zero transfer and the combined exterior tails.
The bound holds for signed summands, without any rotational symmetry. -/
theorem lattice_error_le (hh : 0 < h) (hR : 2 * h ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : Integrable F) (hs : Summable (transfer F h))
    (hb : ∀ x, R - h ≤ ‖x‖ → ‖F x‖ ≤ C / ‖x‖ ^ 4)
    (hLip : ∀ x y : Space3, ‖x‖ ≤ R + h → ‖y‖ ≤ R + h →
      ‖F x - F y‖ ≤ D * ‖x - y‖) :
    |h ^ 3 * (∑' n, transfer F h n) - ∫ x, F x| ≤
      4 * π / 3 * R ^ 3 * (D * h) + h ^ 3 * ‖F 0‖ + 68 * π * C / R := by
  have hr : 0 < R := by linarith
  have hi := integrable_sample hh hs
  have hd : Integrable (fun x => sample (transfer F h) h x - F x) := hi.sub hF
  have htail (x : Space3) (hx : R ≤ ‖x‖) :
      ‖sample (transfer F h) h x - F x‖ ≤ 17 * C / ‖x‖ ^ 4 := by
    let y := point h (nearest h x)
    have hy : ‖x‖ ≤ h + ‖y‖ :=
      (norm_le_norm_sub_add x y).trans (add_le_add_left (norm_sub_nearest_le hh x) _)
    have hp : R - h ≤ ‖y‖ := by linarith
    have hs' : ‖sample (transfer F h) h x‖ ≤ ‖F y‖ := by
      unfold sample transfer
      split
      · rw [norm_zero]; exact norm_nonneg _
      · exact le_rfl
    refine (norm_sub_le _ _).trans ((add_le_add
      (hs'.trans (shifted_tail (b := 2) hC (hr.trans_le hx)
        (by linarith) (by linarith) (hb _ hp))) (hb x (by linarith))).trans_eq ?_)
    ring
  rw [← integral_sample hh hs, ← integral_sub hi hF, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_add_compl (measurableSet_ball (x := (0 : Space3)) (ε := R)) hd.norm,
    show (Metric.ball (0 : Space3) R)ᶜ = {x | R ≤ ‖x‖} by
      ext x; simp [Metric.mem_ball]]
  exact add_le_add (interior_error_le hh hr hD hF hs hLip)
    ((integral_tail_le hr hd htail).trans_eq (by ring))

end

end PhyslibColdAtoms.BoxSum
