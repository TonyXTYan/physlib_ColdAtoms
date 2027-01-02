/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Measurement.CondensateBinning

/-!
# Optimal CHSH score over all binary count binnings

## Overview

Each local binary channel on parity has an offset and a gain whose
absolute values sum to at most one. In each column of a CHSH expression,
Bob's channel can therefore do at most as well as a constant sign or
a signed copy of the parity. With a constant in either column the score
is at most two. With parity in both columns it obeys the original
four absolute CHSH bounds.

## Key results

* `binned_score_le` bounds every CHSH orientation for arbitrary local
  stochastic functions of setting and count.
* `binned_max` gives the exact maximum, attained by constant bits or
  parity at the calibrated angles.
* `all_binnings_local_iff` gives the threshold for locality of every
  table available from two equatorial settings per site.

The two spin counts at a site sum to its fixed population. The response
may use either count and must assign one bit to every trial.
-/

namespace PhyslibColdAtoms.CondensateBell

open PhyslibQuantumMechanics Real

noncomputable section

private lemma abs_pair {a b L : ℝ} (hp : |a + b| ≤ L) (hm : |a - b| ≤ L) :
    |a| + |b| ≤ L := by
  rw [abs_le] at hp hm
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> linarith

private lemma mean_bound (D : Fine.Response Bool) (x r : Bool) : |mean D x r| ≤ 1 := by
  have h := D.total x r
  rw [Fintype.sum_bool] at h
  rw [mean, abs_le]
  constructor <;> linarith [D.nonneg x false r, D.nonneg x true r]

/-- The offset and gain share a unit bound even for a biased channel. -/
theorem offset_gain_le (D : Fine.Response Bool) (x : Bool) :
    |offset D x| + |gain D x| ≤ 1 := by
  apply abs_pair
  · rw [show offset D x + gain D x = mean D x false by unfold offset gain; ring]
    exact mean_bound ..
  · rw [show offset D x - gain D x = mean D x true by unfold offset gain; ring]
    exact mean_bound ..

private lemma column_bound {a b : ℝ} (h : |a| + |b| ≤ 1) (u v : ℝ) :
    |a * u + b * v| ≤ max |u| |v| := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  calc
    _ ≤ |a| * max |u| |v| + |b| * max |u| |v| := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left ..) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right ..) (abs_nonneg _))
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_of_le_one_left (le_max_of_le_left (abs_nonneg _)) h

private lemma weighted {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (u v : ℝ) :
    |a * u + b * v| ≤ |u| + |v| := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
    (mul_le_of_le_one_left (abs_nonneg _) hb)

private lemma gains_bound {u v w z a b L : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h₀ : |u + v + w - z| ≤ L) (h₁ : |v + u + z - w| ≤ L)
    (h₂ : |w + z + u - v| ≤ L) (h₃ : |z + w + v - u| ≤ L) :
    |a * u + b * w| + |a * v - b * z| ≤ L := by
  apply abs_pair
  · rw [show a * u + b * w + (a * v - b * z) = a * (u + v) + b * (w - z) by ring]
    apply (weighted ha hb _ _).trans
    apply abs_pair
    · rwa [show u + v + (w - z) = u + v + w - z by ring]
    · rwa [show u + v - (w - z) = v + u + z - w by ring]
  · rw [show a * u + b * w - (a * v - b * z) = a * (u - v) + b * (w + z) by ring]
    apply (weighted ha hb _ _).trans
    apply abs_pair
    · rwa [show u - v + (w + z) = w + z + u - v by ring]
    · rwa [show u - v - (w + z) = -(z + w + v - u) by ring, abs_neg]

private lemma mixed_bound {a b c d u v : ℝ} (ha : |a| + |b| ≤ 1) (hc : |c| + |d| ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |a| + |c| + (|b * u| + |d * v|) ≤ 2 := by
  rw [abs_mul, abs_mul]
  linarith only [ha, hc, mul_le_of_le_one_right (abs_nonneg b) hu,
    mul_le_of_le_one_right (abs_nonneg d) hv]

private lemma channel_bound {u v w z a b c d e f g h L : ℝ}
    (ha : |a| + |b| ≤ 1) (hc : |c| + |d| ≤ 1) (he : |e| + |f| ≤ 1) (hg : |g| + |h| ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) (hz : |z| ≤ 1)
    (h₀ : |u + v + w - z| ≤ L) (h₁ : |v + u + z - w| ≤ L)
    (h₂ : |w + z + u - v| ≤ L) (h₃ : |z + w + v - u| ≤ L) :
    |(a * e + b * f * u) + (a * g + b * h * v) +
      (c * e + d * f * w) - (c * g + d * h * z)| ≤ max 2 L := by
  rw [show (a * e + b * f * u) + (a * g + b * h * v) +
    (c * e + d * f * w) - (c * g + d * h * z) =
    (e * (a + c) + f * (b * u + d * w)) + (g * (a - c) + h * (b * v - d * z)) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (column_bound he _ _) (column_bound hg _ _)).trans
  rw [max_add, add_max, add_max]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · apply le_max_of_le_left
    have ha' := abs_le.mp (show |a| ≤ 1 by linarith only [ha, abs_nonneg b])
    have hc' := abs_le.mp (show |c| ≤ 1 by linarith only [hc, abs_nonneg d])
    apply abs_pair <;> rw [abs_le] <;> constructor <;> linarith
  · apply le_max_of_le_left
    exact (add_le_add (abs_add_le _ _) (abs_sub _ _)).trans (mixed_bound ha hc hv hz)
  · apply le_max_of_le_left
    rw [add_comm]
    exact (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans (mixed_bound ha hc hu hw)
  · apply le_max_of_le_right
    exact gains_bound (by linarith only [ha, abs_nonneg a]) (by linarith only [hc, abs_nonneg c])
      h₀ h₁ h₂ h₃

variable {N M : ℕ} {V : ℝ}

theorem binned_score_le (hN : 0 < N) (hM : 0 < M) (hV : |V| ≤ 1) (φ : ℝ)
    (α β : Bool → ℝ) (A B : Fine.Response ℕ) (x y : Bool) :
    |Fine.score (binned N M V φ α β A B) x y| ≤ max 2 (2 * √2 * |V|) := by
  have he (r s : Bool) : |Fine.corr (table N M V φ α β) r s| ≤ 1 := by
    rw [corr hN hM, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hV
  have hs := score_le hN hM V φ α β
  simp only [Fine.score, binned_corr hN hM]
  refine channel_bound (offset_gain_le ..) (offset_gain_le ..)
    (offset_gain_le ..) (offset_gain_le ..) (he ..) (he ..) (he ..) (he ..)
    (hs x y) ?_ ?_ ?_
  · simpa only [Fine.score, Bool.not_not] using hs x (!y)
  · simpa only [Fine.score, Bool.not_not] using hs (!x) y
  · simpa only [Fine.score, Bool.not_not] using hs (!x) (!y)

/-- The sharper of two attainable scores. Below threshold, giving the same
answer for every count attains two. Above threshold, parity is optimal. -/
theorem binned_max (hN : 0 < N) (hM : 0 < M) (hV : |V| ≤ 1) (φ : ℝ) :
    IsGreatest {s : ℝ | ∃ α β A B, s = |Fine.score (binned N M V φ α β A B) false false|}
      (max 2 (2 * √2 * |V|)) := by
  constructor
  · rcases le_total 2 (2 * √2 * |V|) with h | h
    · refine ⟨alice N, bob M φ, parityBin, parityBin, ?_⟩
      rw [max_eq_right h, parity_score hN hM, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * √2)]
    · refine ⟨0, 0, constantBin, constantBin, ?_⟩
      rw [max_eq_left h, constant_score N hM]
      norm_num
  · rintro s ⟨α, β, A, B, rfl⟩
    exact binned_score_le hN hM hV φ α β A B false false

/-- Each pair of settings and each local binary response admits a local
model up to the same threshold as the parity experiment. -/
theorem all_binnings_local_iff (hN : 0 < N) (hM : 0 < M) (hV : |V| ≤ 1) (φ : ℝ) :
    (∀ α β A B, binned N M V φ α β A B ∈ Fine.localPolytope) ↔ √2 * |V| ≤ 1 := by
  constructor
  · intro h
    apply (all_local_iff hN hM hV φ).mp
    intro α β
    rw [← binned_parity]
    exact h α β _ _
  · intro h α β A B
    refine Fine.mem_localPolytope_iff.mpr
      ⟨binned_valid N hM hV φ α β A B, binned_noSignalling hN hM V φ α β A B, fun x y => ?_⟩
    exact (binned_score_le hN hM hV φ α β A B x y).trans
      (max_le le_rfl (by linarith only [h]))

end
end PhyslibColdAtoms.CondensateBell
