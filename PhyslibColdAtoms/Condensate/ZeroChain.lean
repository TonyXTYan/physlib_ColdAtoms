/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ZeroInterval

/-!
# Following a zero through a finite chain of intervals

## Overview

Each path uses a local clock from zero to one. Its positions must already
be in common coordinates. If consecutive paths agree at their shared
endpoints, concatenate them on a global clock advancing by one per interval.
The values outside this time range are arbitrary.

For a chain of simple zeros of one field, the correction matrix, centre
and radius may change at every join. Uniqueness applies among paths
remaining inside the certified squares. It requires actual agreement at
the joins, which can be checked separately by a position bound.

## Key results

* `unit_cover` supplies a local time and interval for every global time.
* `chain_continuous` assembles continuous paths without a speed hypothesis.
* `Trajectory.chain` preserves the field equation, orientation and uniqueness.
-/

noncomputable section

namespace PhyslibColdAtoms.ZeroMotion
open Set Metric

variable {n : ℕ} {z : ℕ → ℝ → Plane}

/-- Include both the initial time and the final endpoint. -/
theorem unit_cover {t : ℝ} (hn : 0 < n) (ht : t ∈ Icc (0:ℝ) n) :
    ∃ i < n, ∃ u ∈ Icc (0:ℝ) 1, t = (i : ℝ) + u := by
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero => exact ⟨0, by omega, t, by simpa using ht, by simp⟩
    | succ n ih =>
      by_cases h : t ≤ (n.succ : ℝ)
      · obtain ⟨i,hi,u,hu,e⟩ := ih ⟨ht.1,h⟩
        exact ⟨i,by omega,u,hu,e⟩
      · refine ⟨n.succ, by omega, t - (n.succ : ℝ), ⟨sub_nonneg.mpr (le_of_not_ge h), ?_⟩,
          by ring⟩
        rw [sub_le_iff_le_add, add_comm, ← Nat.cast_succ]
        exact ht.2

/-- Joining at a common point is sufficient for continuity. At a shared
integer time the assembled path agrees with both closed intervals. -/
theorem chain_continuous (hn : 0 < n)
    (cont : ∀ i < n, ContinuousOn (z i) (Icc 0 1))
    (meet : ∀ i, i+1 < n → z i 1 = z (i+1) 0) :
    ∃ p : ℝ → Plane, ContinuousOn p (Icc 0 (n : ℝ)) ∧
      ∀ i < n, ∀ u ∈ Icc (0:ℝ) 1, p ((i : ℝ)+u) = z i u := by
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero =>
      refine ⟨z 0, by simpa using cont 0 (by omega), ?_⟩
      intro i hi u _
      have : i = 0 := by omega
      simp [this]
    | succ n ih =>
      obtain ⟨p,hp,agree⟩ := ih (fun i hi => cont i (by omega)) (fun i hi => meet i (by omega))
      let k : ℝ := n.succ
      let f := fun t => if t ≤ k then p t else z n.succ (t-k)
      have left : EqOn f p (Icc 0 k) := fun _ ht => ite_eq_left ht.2
      have right : EqOn f (z n.succ ∘ fun t => t-k) (Icc k (k+1)) := by
        intro t ht
        by_cases h : t ≤ k
        · rw [le_antisymm h ht.1]
          have e := (agree n (by omega) 1 (right_mem_Icc.mpr zero_le_one)).trans
            (meet n (by omega))
          simpa [f,k] using e
        · exact ite_eq_right h
      refine ⟨f, ?_, ?_⟩
      · have hc := (cont n.succ (by omega)).comp
          (show ContinuousOn (fun t : ℝ => t-k) (Icc k (k+1)) by fun_prop)
          (fun t ht => ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩)
        rw [Nat.cast_succ, ← Icc_union_Icc_eq_Icc (show 0 ≤ k by unfold k; positivity)
          (show k ≤ k+1 by linarith)]
        exact (hp.congr left).union_of_isClosed (hc.congr right) isClosed_Icc isClosed_Icc
      · intro i hi u hu
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
        · have m : (i:ℝ) + 1 ≤ k := by unfold k; exact_mod_cast h
          exact (left ⟨add_nonneg (by positivity) hu.1, by linarith [hu.2]⟩).trans (agree i h u hu)
        · subst i
          have inside : k + u ∈ Icc k (k+1) :=
            ⟨le_add_of_nonneg_right hu.1, add_le_add_right hu.2 k⟩
          simpa [Function.comp_def,k] using right inside

/-- Join a nonempty finite list of certified paths. The spatial
derivative keeps the sign selected on the first interval. Uniqueness
requires only that the other zeros lie in the same local squares. -/
theorem Trajectory.chain {F : ℝ → Plane → Plane} {c : ℕ → ℝ → Plane}
    {B : ℕ → Plane →L[ℝ] Plane} {r : ℕ → ℝ} (hn : 0 < n)
    (paths : ∀ i < n, Trajectory (fun u => F ((i:ℝ)+u)) (c i) (B i) (r i) (Icc 0 1) (z i))
    (meet : ∀ i, i+1 < n → z i 1 = z (i+1) 0) :
    ∃ p : ℝ → Plane, ContinuousOn p (Icc 0 (n : ℝ)) ∧
      (∀ i < n, ∀ u ∈ Icc (0:ℝ) 1, p ((i:ℝ)+u) = z i u) ∧
      (∀ t ∈ Icc (0:ℝ) n, F t (p t) = 0 ∧
        0 < jacobian (B 0) * jacobian (fderiv ℝ (F t) (p t))) ∧
      ∀ w : ℝ → Plane, (∀ t ∈ Icc (0:ℝ) n, F t (w t) = 0) →
        (∀ i < n, ∀ u ∈ Icc (0:ℝ) 1, w ((i:ℝ)+u) ∈ closedBall (c i u) (r i)) →
        EqOn w p (Icc (0:ℝ) n) := by
  obtain ⟨p,hp,agree⟩ := chain_continuous hn (fun i hi => (paths i hi).continuous) meet
  have sign (i : ℕ) (hi : i < n) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      0 < jacobian (B 0) * jacobian (fderiv ℝ (F ((i:ℝ)+u)) (z i u)) := by
    induction i generalizing u with
    | zero => exact (paths 0 hi).orientation u hu
    | succ i ih =>
      have prev := ih (by omega) 1 (right_mem_Icc.mpr zero_le_one)
      rw [meet i hi] at prev
      have next := (paths i.succ hi).same_sign hu (left_mem_Icc.mpr zero_le_one)
      simp only [Nat.cast_succ, add_zero] at next ⊢
      have h := mul_pos prev next
      rw [mul_mul_mul_comm] at h
      exact pos_of_mul_pos_left h (mul_self_nonneg _)
  refine ⟨p,hp,agree,?_,?_⟩
  · intro t ht
    obtain ⟨i,hi,u,hu,rfl⟩ := unit_cover hn ht
    rw [agree i hi u hu]
    exact ⟨(paths i hi).zero u hu, sign i hi u hu⟩
  · intro w zero inside t ht
    obtain ⟨i,hi,u,hu,rfl⟩ := unit_cover hn ht
    rw [agree i hi u hu]
    exact (paths i hi).unique u hu _ (inside i hi u hu) (zero _ ht)

/-- A translating zero realises all the chain hypotheses, with a
different interval origin on each local clock. -/
theorem translating_chain (n : ℕ) :
    let F := fun (t : ℝ) (x : Plane) => x - (t,0)
    let z := fun (i : ℕ) (u : ℝ) => ((i:ℝ)+u, (0:ℝ))
    (∀ i < n, Trajectory (fun u => F ((i:ℝ)+u)) (z i) (ContinuousLinearMap.id ℝ Plane)
      1 (Icc 0 1) (z i)) ∧ (∀ i, i+1 < n → z i 1 = z (i+1) 0) := by
  intro F z
  refine ⟨?_, by simp [z]⟩
  intro i _
  refine ⟨by unfold z; fun_prop, fun _ _ => mem_closedBall_self zero_le_one,
    fun _ _ => sub_self _, fun _ _ _ _ h => sub_eq_zero.mp h, ?_⟩
  intro u _
  have der : HasFDerivAt (F ((i:ℝ)+u)) (ContinuousLinearMap.id ℝ Plane) (z i u) :=
    (hasFDerivAt_id _).sub_const _
  rw [der.fderiv]
  simp [jacobian]

end PhyslibColdAtoms.ZeroMotion
