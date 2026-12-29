/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Circuit

/-!
# The two-site parity fringe

## Overview

For two spinor condensates, write A and B for the phases accumulated
by the entire clouds. The local outputs are the parities of the numbers
in one spin port, with even assigned to false. The relative phase of
the source contributes an offset φ. A signed contrast V allows either
relative sign of the coherent branches.

## Key results

* `phaseTable_marginals` gives a fair bit at each station.
* `phaseTable_score_le` bounds all eight CHSH expressions.
* `phaseTable_tuned` evaluates the four pairs of quadrature settings
  after compensating the offset.

The controls `alice` and `bob` convert the target phases to single-atom
angles when each nonzero local population is known before the pulse.
-/

namespace PhyslibColdAtoms.CondensateBell

open PhyslibQuantumMechanics Real

noncomputable section

/-- Parity probabilities in terms of the accumulated phases. -/
def phaseTable (V φ : ℝ) (A B : Bool → ℝ) : Fine.Table := fun x y a b =>
  (1 + Circuit.sign a * Circuit.sign b * (V * cos (A x + B y + φ))) / 4

theorem phaseTable_marginals (V φ : ℝ) (A B : Bool → ℝ) (x y c : Bool) :
    (∑ b, phaseTable V φ A B x y c b) = 1 / 2 ∧
    (∑ a, phaseTable V φ A B x y a c) = 1 / 2 := by
  cases c <;> constructor <;> norm_num [phaseTable, Circuit.sign, Fintype.sum_bool] <;> ring

theorem phaseTable_noSignalling (V φ : ℝ) (A B : Bool → ℝ) :
    Fine.NoSignalling (phaseTable V φ A B) := by
  constructor
  · intro x y z a
    rw [(phaseTable_marginals V φ A B x y a).1, (phaseTable_marginals V φ A B x z a).1]
  · intro x z y b
    rw [(phaseTable_marginals V φ A B x y b).2, (phaseTable_marginals V φ A B z y b).2]

theorem phaseTable_valid {V : ℝ} (hV : |V| ≤ 1) (φ : ℝ) (A B : Bool → ℝ) :
    Fine.Valid (phaseTable V φ A B) := by
  constructor
  · intro x y a b
    have h : |V * cos (A x + B y + φ)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hV (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)
    obtain ⟨hl, hu⟩ := abs_le.mp h
    cases a <;> cases b <;> norm_num [phaseTable, Circuit.sign] <;> linarith
  · intro x y
    rw [Fintype.sum_bool, (phaseTable_marginals V φ A B x y true).1,
      (phaseTable_marginals V φ A B x y false).1]
    norm_num

theorem phaseTable_corr (V φ : ℝ) (A B : Bool → ℝ) (x y : Bool) :
    Fine.corr (phaseTable V φ A B) x y = V * cos (A x + B y + φ) := by
  norm_num [Fine.corr, phaseTable, Circuit.sign]
  ring

/-- Each choice of the negative term and either overall sign. -/
theorem phaseTable_score_le (V φ : ℝ) (A B : Bool → ℝ) (x y : Bool) :
    |Fine.score (phaseTable V φ A B) x y| ≤ 2 * √2 * |V| := by
  have h : Fine.score (phaseTable V φ A B) x y =
      Bell.bellS (fun a b => -cos (a + b - -φ)) (A x) (A (!x)) (B y) (B (!y)) * -V := by
    simp only [Fine.score, phaseTable_corr, Bell.bellS, sub_neg_eq_add]
    ring
  rw [h, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right (Bell.abs_bellS_cos_le ..) (abs_nonneg _)

/-- Reversing Bob's angle converts the cosine of the sum to a cosine
of the difference. A common shift on Bob's arm cancels the source phase. -/
theorem phaseTable_tuned (V φ : ℝ) :
    phaseTable V φ Circuit.alice (fun y => -Circuit.bob y - φ) =
      Fine.isotropic (V * (√2 / 2)) := by
  funext x y a b
  rw [phaseTable, show Circuit.alice x + (-Circuit.bob y - φ) + φ =
    Circuit.alice x - Circuit.bob y by ring, cos_sub]
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [Circuit.alice, Circuit.bob, Circuit.sign, Fine.isotropic, CHSH.win,
      cos_pi_div_four, sin_pi_div_four] <;> ring

/-- Single-atom equatorial azimuth at Alice's site. -/
def alice (N : ℕ) (x : Bool) : ℝ := Circuit.alice x / N

/-- Bob compensates the source phase before dividing by his population. -/
def bob (M : ℕ) (φ : ℝ) (y : Bool) : ℝ := (-Circuit.bob y - φ) / M

theorem alice_phase {N : ℕ} (hN : 0 < N) (x : Bool) :
    N * alice N x = Circuit.alice x := by
  unfold alice
  exact mul_div_cancel₀ _ (by positivity)

theorem bob_phase {M : ℕ} (hM : 0 < M) (φ : ℝ) (y : Bool) :
    M * bob M φ y = -Circuit.bob y - φ := by
  unfold bob
  exact mul_div_cancel₀ _ (by positivity)

end
end PhyslibColdAtoms.CondensateBell
