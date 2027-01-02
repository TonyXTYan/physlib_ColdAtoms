/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Measurement.PopulationCloud

/-!
# Two populations with incompatible optimal angles

## Overview

With equal probability each station receives n atoms or each receives
5n atoms. Both sectors have ideal coherence and zero phase offset.
The same four single-atom angles therefore give accumulated phases
differing by a factor of five.

## Key results

* `cancellation` shows that the optimal angles for n give completely
  uniform noise after averaging over the two sectors.
* `fixed_lt` proves a stronger obstruction. No four fixed angles attain
  the quantum bound, for any orientation of the inequality.
* `adapted_ideal` recovers the full ideal table using local counts.
* `two_and_ten` specialises the comparison to two and ten atoms per site.

The cancellation concerns one specific choice of angles. A smaller
violation at other fixed angles is compatible with the strict bound.
-/

namespace PhyslibColdAtoms.PopulationBell

open PhyslibQuantumMechanics Fine Real CondensateBell

noncomputable section

/-- Equal mixture of the two population pairs (n,n) and (5n,5n). -/
def pair (n : ℕ) : Source Bool where
  left i := if i then 5 * n else n
  right i := if i then 5 * n else n
  weight _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num

/-- A common choice of two angles on each side, irrespective of the count. -/
def fixed (n : ℕ) (A B : Bool → ℝ) : Table :=
  (pair n).blind ((pair n).clouds (fun _ => 1) 0) A B

private def harmonic (A B : Bool → ℝ) (i : Bool) : Table :=
  if i then phaseTable 1 0 (fun x => 5 * A x) (fun y => 5 * B y)
  else phaseTable 1 0 A B

variable {n : ℕ}

private theorem fixed_eq (hn : 0 < n) (A B : Bool → ℝ) :
    fixed n A B = (pair n).mix (harmonic (fun x => n * A x) (fun y => n * B y)) := by
  unfold fixed Source.blind
  apply congrArg (pair n).mix
  funext i
  have hp : 0 < 5 * n := by omega
  cases i <;> simp [Source.clouds, cloud, pair, hn.ne', table_eq hn hn, table_eq hp hp,
    harmonic, mul_assoc]

-- At saturation one of the four correlations already fixes the obstruction.
private theorem saturated {a b c d t : ℝ} (ht : t ^ 2 = 2)
    (hs : cos (a + c) + cos (a + d) + cos (b + c) - cos (b + d) = 2 * t) :
    cos (a + c) = t / 2 := by
  set u := a + (c + d) / 2
  set v := b + (c + d) / 2
  set z := (c - d) / 2
  have hac : a + c = u + z := by unfold u z; ring
  rw [hac, show a + d = u - z by unfold u z; ring,
    show b + c = v + z by unfold v z; ring, show b + d = v - z by unfold v z; ring,
    cos_add u z, cos_sub u z, cos_add v z, cos_sub v z] at hs
  have he : (cos u - t * cos z) ^ 2 + (sin v + t * sin z) ^ 2 +
      sin u ^ 2 + cos v ^ 2 = 0 := by
    linear_combination cos_sq_add_sin_sq u + cos_sq_add_sin_sq v +
      t ^ 2 * cos_sq_add_sin_sq z - ht - t * hs
  have hu : sin u = 0 := by
    nlinarith only [he, sq_nonneg (cos u - t * cos z), sq_nonneg (sin v + t * sin z),
      sq_nonneg (cos v), sq_nonneg (sin u)]
  have hc : cos u - t * cos z = 0 := by
    nlinarith only [he, sq_nonneg (cos u - t * cos z), sq_nonneg (sin v + t * sin z),
      sq_nonneg (cos v), sq_nonneg (sin u)]
  rw [hac, cos_add, hu, zero_mul, sub_zero]
  have h : cos u ^ 2 = 1 := by simpa [hu] using cos_sq_add_sin_sq u
  linear_combination t / 2 * h - t / 2 * cos u * hc - cos u * cos z / 2 * ht

private theorem cos_five {u : ℝ} (h : cos u ^ 2 = 1 / 2) : cos (5 * u) = -cos u := by
  have hz : cos (2 * u) = 0 := by rw [cos_two_mul, h]; norm_num
  rw [show 5 * u = 2 * (2 * u) + u by ring, cos_add, cos_two_mul, sin_two_mul, hz]
  ring

private theorem no_common_max {A B : Bool → ℝ} {x y : Bool} {t : ℝ} (ht : t ^ 2 = 2)
    (h : score (phaseTable 1 0 A B) x y = 2 * t)
    (k : score (phaseTable 1 0 (fun j => 5 * A j) (fun j => 5 * B j)) x y = 2 * t) :
    False := by
  simp only [score, phaseTable_corr, one_mul, add_zero] at h k
  have hf := saturated ht h
  have hg := saturated ht k
  rw [← mul_add, cos_five (by rw [hf]; nlinarith only [ht]), hf] at hg
  nlinarith

/-- A fourfold increase in accumulated phase adds an odd multiple
of π at these nominal settings. Opposite fringes cancel cell by cell. -/
theorem cancellation (hn : 0 < n) :
    fixed n (alice n) (bob n 0) = isotropic 0 := by
  rw [fixed_eq hn]
  simp_rw [alice_phase hn, bob_phase hn, sub_zero]
  have hc (x y : Bool) : cos (Circuit.alice x + -Circuit.bob y) ^ 2 = 1 / 2 := by
    cases x <;> cases y <;> norm_num [Circuit.alice, Circuit.bob, cos_add, sin_pi_div_four,
      cos_pi_div_four, div_pow]
  funext x y a b
  simp only [Source.mix_apply, Fintype.sum_bool, pair, harmonic, Bool.false_eq_true,
    ↓reduceIte, phaseTable, add_zero, one_mul, ← mul_add, cos_five (hc x y), isotropic]
  split <;> ring

/-- The two sectors cannot both maximise the same signed expression.
This rules out exact saturation even if the fixed angles are retuned. -/
theorem fixed_lt (hn : 0 < n) (A B : Bool → ℝ) (x y : Bool) :
    |score (fixed n A B) x y| < 2 * √2 := by
  rw [fixed_eq hn]
  let T := harmonic (fun x => n * A x) (fun y => n * B y)
  have hb (i) (_ : 0 < (pair n).weight i) : |score (T i) x y| ≤ 2 * √2 := by
    cases i <;> simpa only [T, harmonic, Bool.false_eq_true, ↓reduceIte, abs_one, mul_one]
      using phaseTable_score_le 1 0 _ _ x y
  refine lt_of_le_of_ne ((pair n).score_le_const hb) fun he => ?_
  have hm := (pair n).score_eq_iff (m := fun _ => 2 * √2) hb
  rw [← Finset.sum_mul, (pair n).total, one_mul] at hm
  have hp (i) : 0 < (pair n).weight i := by norm_num [pair]
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  rcases hm.mp he with h | h
  · exact no_common_max hs (h false (hp _)) (h true (hp _))
  · have ht : (-√2) ^ 2 = 2 := by rw [neg_sq, hs]
    exact no_common_max ht (by rw [mul_neg]; exact h false (hp _))
      (by rw [mul_neg]; exact h true (hp _))

/-- No heralding or rejection is required to recover the ideal table. -/
theorem adapted_ideal (hn : 0 < n) :
    (pair n).tuned (fun _ => 1) 0 = Circuit.ideal := by
  apply Source.tuned_ideal
  intro i _
  cases i <;> simp [pair, hn]

theorem comparison (hn : 0 < n) :
    fixed n (alice n) (bob n 0) ∈ localPolytope ∧
    (∀ A B x y, |score (fixed n A B) x y| < 2 * √2) ∧
    score ((pair n).tuned (fun _ => 1) 0) false false = 2 * √2 := by
  refine ⟨?_, fixed_lt hn, ?_⟩
  · rw [cancellation hn, isotropic_local_iff]
    norm_num
  · rw [adapted_ideal hn, Circuit.ideal_score]

theorem two_and_ten :
    fixed 2 (alice 2) (bob 2 0) ∈ localPolytope ∧
    (∀ A B x y, |score (fixed 2 A B) x y| < 2 * √2) ∧
    score ((pair 2).tuned (fun _ => 1) 0) false false = 2 * √2 :=
  comparison (n := 2) (by decide)

end
end PhyslibColdAtoms.PopulationBell
