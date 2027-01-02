/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CircuitEvidence
import PhyslibQuantumOptics.Sources.PhotonBudget

/-!
# Sharp reciprocal bound at the photon win floor

Given only an 81% win floor, the 1,137 trials certified at stake 1/6
cannot be reduced by another constant stake in [0,1). This compares
the sufficient inequalities. A stronger floor or a different statistic
can give a different budget.
-/

namespace PhyslibBellTests.PhotonMinimum

open PhyslibQuantumMechanics.Circuit PhyslibQuantumOptics

/-- Uniform rational lower bound on the expected reciprocal factor. -/
theorem lower {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1) :
    0.994742 ≤ moment 0.81 b := by
  have h₀ : 0 < 4 + b := by linarith [hb.1]
  have h₁ : 0 < 4 - b * 3 := by linarith [hb.2]
  unfold moment
  field_simp
  linarith only [sq_nonneg (0.37302825 * b - 0.062629)]

/-- No smaller count satisfies the criterion at the boundary probability. -/
theorem minimum {n : ℕ} {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (h : 20 * moment 0.81 b ^ n ≤ 1/20) : 1137 ≤ n := by
  by_contra! hn
  have hr : (0.9191 : ℝ) ≤ 0.994742 ^ 16 := by norm_num
  have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 0.994742)
    (by norm_num) (show n ≤ 16 * 71 by omega)
  rw [pow_mul] at hp
  have bound := ((pow_le_pow_left₀ (by norm_num) hr 71).trans hp).trans
    (pow_le_pow_left₀ (by norm_num) (lower hb) n)
  exact not_lt_of_ge ((mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 20)).trans h)
    (by norm_num)

/-- A fixed stake can certify a five per cent miss bound at threshold
20 and win probability 0.81 exactly from this count onwards. -/
theorem budget_iff (n : ℕ) :
    (∃ b ∈ Set.Ico (0 : ℝ) 1, 20 * moment 0.81 b ^ n ≤ 1/20) ↔ 1137 ≤ n := by
  constructor
  · rintro ⟨b,hb,h⟩
    exact minimum hb h
  · intro h
    refine ⟨1/6, by norm_num, ?_⟩
    rw [show moment 0.81 (1/6) = 4352/4375 by norm_num [moment]]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by norm_num) (by norm_num) h) (by norm_num : (0 : ℝ) ≤ 20)).trans PhotonCHSH.budget

end PhyslibBellTests.PhotonMinimum
