/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LocalAcceptance
import PhyslibColdAtoms.Scattering.WholePairTable

/-!
# How often may the two local momentum filters disagree?

## Overview

Let `p` be the probability that both atoms pass their local filters and
`q` the probability that exactly one passes. Each atom outside scores `+1`.
On a one-sided trial only one setting can affect the score. Its second
setting cancels out of CHSH. With 85% efficiency a one-sided trial costs
at most `3.4` relative to the value two obtained if neither atom passes.

## Key results

* `WindowTrial.bellS_eq` gives the exact cost of the one-sided trials.
* `WindowTrial.violation` retains a violation when `q ≤ 27p/1700` and the
  both-admitted score is greater than `2.054`.
* `WindowTrial.violation_of_mean_drift` gives a sufficient condition in
  terms of a density bound and the mean error in total momentum.

## Hypotheses

The four admission probabilities are independent of the settings. The
negative-port probability for an atom admitted alone depends only on its
local setting. Detection is independent of the port. The correlation when
both pass already includes losses. With a spread in total momentum its
CHSH margin is a separate hypothesis. The geometric bound controls only
the frequency of disagreements.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics.Bell

/-- Probabilities before detection, the conditional correlation when both
pass, and the conditional probabilities of the negative port when only
one passes. All misses score `+1`. -/
structure WindowTrial where
  /-- Probability of joint admission. -/
  both : ℝ
  /-- Probability that only Alice's atom passes. -/
  alice : ℝ
  /-- Probability that only Bob's atom passes. -/
  bob : ℝ
  both_pos : 0 < both
  alice_nonneg : 0 ≤ alice
  bob_nonneg : 0 ≤ bob
  total_le : both + alice + bob ≤ 1
  /-- Correlation on the jointly admitted pairs, including detector loss. -/
  joint : ℝ → ℝ → ℝ
  joint_range : ∀ a b, joint a b ∈ Set.Icc (-1 : ℝ) 1
  /-- Alice's negative-port probability before detection when Bob is outside. -/
  left : ℝ → ℝ
  /-- Bob's negative-port probability before detection when Alice is outside. -/
  right : ℝ → ℝ
  left_range : ∀ a, left a ∈ Set.Icc (0 : ℝ) 1
  right_range : ∀ b, right b ∈ Set.Icc (0 : ℝ) 1

namespace WindowTrial

variable (W : WindowTrial)

/-- On a one-sided trial the only way to score `-1` is to detect the
admitted atom in its negative port. Both outside gives `+1`. -/
noncomputable def correlation (a b : ℝ) : ℝ :=
  W.both * W.joint a b +
    W.alice * (1 - 2 * (17 / 20) * W.left a) +
    W.bob * (1 - 2 * (17 / 20) * W.right b) +
    (1 - W.both - W.alice - W.bob)

/-- Only the first setting on each side matters for the one-sided cost. -/
theorem bellS_eq (a₀ a₁ b₀ b₁ : ℝ) :
    bellS W.correlation a₀ a₁ b₀ b₁ =
      2 + W.both * (bellS W.joint a₀ a₁ b₀ b₁ - 2) -
        3.4 * (W.alice * W.left a₀ + W.bob * W.right b₀) := by
  simp only [correlation, bellS]
  ring

/-- Worst case over the ports of the singly admitted atoms. -/
theorem bellS_lower (a₀ a₁ b₀ b₁ : ℝ) :
    2 + W.both * (bellS W.joint a₀ a₁ b₀ b₁ - 2) - 3.4 * (W.alice + W.bob) ≤
      bellS W.correlation a₀ a₁ b₀ b₁ := by
  rw [W.bellS_eq]
  gcongr
  · exact mul_le_of_le_one_right W.alice_nonneg (W.left_range a₀).2
  · exact mul_le_of_le_one_right W.bob_nonneg (W.right_range b₀).2

/-- A sufficient tolerance measured relative to the rate of joint admission. -/
theorem violation {a₀ a₁ b₀ b₁ : ℝ} (hs : 2.054 < bellS W.joint a₀ a₁ b₀ b₁)
    (hq : W.alice + W.bob ≤ 27 * W.both / 1700) :
    2 < bellS W.correlation a₀ a₁ b₀ b₁ := by
  refine lt_of_lt_of_le ?_ (W.bellS_lower a₀ a₁ b₀ b₁)
  linarith only [hq, mul_lt_mul_of_pos_left hs W.both_pos]

/-- If the one-sided rate comes from local windows, a uniform bound `B`
on the relative momentum densities turns mean total-momentum error into
a sufficient tolerance. For probability densities, `ν` is the total
momentum law and `ρ P` is the conditional density at `P`. -/
theorem violation_of_mean_drift (M : TwoMasses) (P₀ : Space3)
    {ν : Measure Space3} {ρ : Space3 → Space3 → ℝ} {B : ℝ}
    (hm : Measurable (Function.uncurry ρ)) (hi : ∀ᵐ P ∂ν, Integrable (ρ P))
    (hb : ∀ᵐ P ∂ν, ∀ᵐ k, 0 ≤ ρ P k ∧ ρ P k ≤ B)
    (hB : 0 ≤ B) (hd : Integrable (fun P => ‖P - P₀‖) ν)
    (hq : W.alice + W.bob = ∫ P, ∫ k in M.oneSided P₀ P, ρ P k ∂volume ∂ν)
    (hsmall : B * (Real.pi / 48) * (∫ P, ‖P - P₀‖ ∂ν) ≤ 27 * W.both / 1700)
    {a₀ a₁ b₀ b₁ : ℝ} (hs : 2.054 < bellS W.joint a₀ a₁ b₀ b₁) :
    2 < bellS W.correlation a₀ a₁ b₀ b₁ :=
  W.violation hs (hq.le.trans ((M.mean_oneSided_mass_le P₀ hm hi hb hB hd).trans hsmall))

end WindowTrial

end PhyslibColdAtoms.Scattering
