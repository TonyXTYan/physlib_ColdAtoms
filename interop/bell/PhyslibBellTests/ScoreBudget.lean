/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CircuitEvidence
import PhyslibQuantumMechanics.Nonlocality.FineBoxes

/-!
# A live-trial budget from a signed score of 2.2

Under uniform settings, a population CHSH score at least 2.2 gives a
win probability at least 31/40. Use the advantage above 3/4, a
constant stake of 17/250 and a rejection threshold of 20.

* `budget` proves the sufficient reciprocal-moment inequality at
  6,939 live trials.
* `minimum` rules out fewer trials for this particular criterion
  at the boundary, uniformly over constant stakes in [0,1).
* `boundary` gives a valid no-signalling table at the boundary.

This is a statement about the sufficient bound. The actual miss
probability and the power of other statistics can be different.
-/

namespace PhyslibBellTests.ScoreBudget

open PhyslibQuantumMechanics CHSH Circuit

noncomputable section

/-- Exact one-step coefficient at the boundary probability. -/
theorem exact_moment : moment (31/40) (17/250) = 964300 / 965133 := by
  norm_num [moment]

/-- A rational minorant for every allowed stake, by completing the square. -/
theorem lower {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1) :
    0.9991369 ≤ moment (31/40) b := by
  have h₁ : 0 < 1 + b / 4 := by linarith [hb.1]
  have h₂ : 0 < 1 - 3 * b / 4 := by linarith [hb.2]
  have h₃ : 0 < 4 + b := by linarith
  have h₄ : 0 < 4 - b * 3 := by linarith
  unfold moment
  field_simp
  nlinarith only [sq_nonneg (29974107 * b - 2034524)]

-- Use 6939 = (16² + 1) × 27. Round outwards at each step so the
-- largest power expanded by the kernel has exponent 27.
private def Interval (n : ℕ) (l u : ℝ) : Prop :=
  l ≤ (0.9991369 : ℝ)^n ∧ (0.999136907 : ℝ)^n ≤ u

private theorem block {n : ℕ} {l u : ℝ} (h : Interval n l u) (k : ℕ)
    (a b : ℝ) (hp : 0 ≤ l) (ha : a ≤ l ^ k) (hb : u ^ k ≤ b) :
    Interval (n * k) a b := by
  unfold Interval
  rw [pow_mul, pow_mul]
  exact ⟨ha.trans (pow_le_pow_left₀ hp h.1 k),
    (pow_le_pow_left₀ (by positivity) h.2 k).trans hb⟩

private theorem advance {n : ℕ} (h : Interval n 0.80167739112 0.80167882913) :
    Interval (n + 1) 0.80098546336 0.80098690575 := by
  unfold Interval
  rw [pow_succ, pow_succ]
  exact ⟨le_trans (by norm_num) (mul_le_mul_of_nonneg_right h.1 (by norm_num)),
    le_trans (mul_le_mul_of_nonneg_right h.2 (by norm_num)) (by norm_num)⟩

private theorem bound : Interval 6939 0.00249956899 0.00249969053 := by
  have h₁ : Interval 1 0.9991369 0.999136907 := by norm_num [Interval]
  have h₁₆ := block h₁ 16 0.98627943394 0.98627954451 (by norm_num) (by norm_num) (by norm_num)
  have h₂ := block h₁₆ 16 0.80167739112 0.80167882913 (by norm_num) (by norm_num) (by norm_num)
  have h₃ := advance h₂
  exact block h₃ 27 _ _ (by norm_num) (by norm_num) (by norm_num)

/-- Upper bound for the chosen fraction at the smallest guaranteed win rate. -/
theorem upper : 20 * (moment (31/40) (17/250)) ^ 6939 ≤ 1/20 := by
  rw [exact_moment]
  have h := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 964300 / 965133)
    (by norm_num : (964300:ℝ)/965133 ≤ 0.999136907) 6939).trans bound.2
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 20)).trans (by norm_num)

private theorem too_short {m n : ℕ} {r : ℝ} (hr : 0.9991369 ≤ r) (hn : n ≤ m)
    (hm : 0.00249956899 ≤ (0.9991369 : ℝ)^(m+1)) : 1/20 < 20 * r^n := by
  rw [pow_succ] at hm
  have h₀ : 0 ≤ (0.9991369 : ℝ) := by norm_num
  have h := (pow_le_pow_of_le_one h₀ (by norm_num) hn).trans
    (pow_le_pow_left₀ h₀ hr n)
  linarith only [hm,h]

/-- No smaller fixed count is certified at p = 31/40 by any such stake. -/
theorem minimum {n : ℕ} {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (h : 20 * (moment (31/40) b)^n ≤ 1/20) : 6939 ≤ n := by
  by_contra! hn
  exact not_lt_of_ge h (too_short (lower hb) (m := 6938) (by omega) bound.1)

/-- The score boundary is attained even with both marginals fair. -/
theorem boundary :
    Fine.Valid (Fine.isotropic (11/20)) ∧ Fine.NoSignalling (Fine.isotropic (11/20)) ∧
    Fine.score (Fine.isotropic (11/20)) false false = 2.2 ∧
    Settings.uniform.game (Fine.isotropic (11/20)) = 31/40 := by
  have hv : Fine.Valid (Fine.isotropic (11/20)) := (Fine.isotropic_valid_iff _).2 (by norm_num)
  exact ⟨hv, Fine.isotropic_noSignalling _, by norm_num [Fine.score_isotropic],
    by norm_num [Settings.uniform_game hv, Fine.score_isotropic]⟩

/-- The table may have biased marginals. Only the settings must be uniform. -/
theorem budget {P : Fine.Table} (hv : Fine.Valid P) (hs : 2.2 ≤ Fine.score P false false) :
    20 * (moment (Settings.uniform.game P) (17/250)) ^ 6939 ≤ 1/20 := by
  have hu := (abs_le.mp (Fine.score_le_four hv false false)).2
  have hm : 0 ≤ moment (Settings.uniform.game P) (17/250) ∧
      moment (Settings.uniform.game P) (17/250) ≤ moment (31/40) (17/250) := by
    rw [Settings.uniform_game hv]
    norm_num [moment]
    constructor <;> linarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.1 hm.2 6939)
    (by norm_num : (0:ℝ) ≤ 20)).trans upper

end
end PhyslibBellTests.ScoreBudget
