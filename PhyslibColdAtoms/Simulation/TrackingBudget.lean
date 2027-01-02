/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Simulation.NoisyTracking
import PhyslibColdAtoms.Simulation.PopulationSchedule

/-!
# Choosing the number of observations for a track

## Overview

A collection of moving squares supplies one estimate per particle. Each
picture can list the estimates in a different order. If same-sign rivals
are sufficiently far apart at the start of each gap, both matching rules
recover the correct endpoint. Between these endpoints use a straight line.
The position error is at most the localisation bound plus half the speed
bound times the length of the gap, in the maximum norm.

For fixed correction count and horizon, two strict inequalities determine
the number of uniform intervals needed for this certificate. Failure of
the test alone says nothing about whether tracking actually fails.

## Key results

* `recover` gives recovery on any schedule meeting the tests at each gap.
* `chord_error` controls all intermediate times, including the endpoints.
* `count_iff` characterises the least uniform count passing both tests.
* `possible_iff` determines whether any finite counts pass the tests.
-/

noncomputable section
namespace PhyslibColdAtoms.Simulation.TrackingBudget

open Set ZeroMotion FieldSampling NoisyTracking PopulationSchedule PopulationRecovery

variable {p : Parameters} {f : Field} {g : Grid} {I : Set ℝ}
  {T ι : Type*} (a : ι → Patch p f g I) (k : ℕ) (time : T → I) (slot : T → Equiv.Perm ι)

/-- A picture uses only corrected estimates and the orientation of each
correction matrix. The permutation maps identities to local indices. -/
def picture (t : T) : Frame ι Plane Prop where
  pos i := (a ((slot t).symm i)).locate k (time t)
  label i := 0 < jacobian (a ((slot t).symm i)).B

/-- Displacement and localisation follow from the field hypotheses. -/
def series : Series T ι Plane Prop p.speed (p.error k) where
  time t := time t
  frame := picture a k time slot
  truth t i := (a ((slot t).symm i)).path (time t)
  slot := slot
  speed := p.speed_nonneg
  label := by intros; simp [picture]
  error := by
    intro s i
    rw [dist_comm]
    exact (a ((slot s).symm i)).locate_error (time s).property k
  motion := by
    intro s t h i
    have b := (a i).motion _ (time s).property _ (time t).property
    rw [dist_comm (time s : ℝ), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)] at b
    simpa only [Equiv.symm_apply_apply] using b

/-- A lower bound on observed same-sign spacing at the start of a gap.
Only the identity being followed needs the test. -/
def Spaced (i : ι) (ρ : ℝ) (s : T) : Prop :=
  let obs := picture a k time slot s
  ∀ j, j ≠ slot s i → obs.label j = obs.label (slot s i) →
    ρ ≤ dist (obs.pos (slot s i)) (obs.pos j)

/-- Both reciprocal nearest neighbours and the unique candidate rule
recover the same endpoint, even for schedules chosen from past readings. -/
theorem recover {s : T} {ts : List T} (i : ι) {ρ d : ℝ}
    (margin : 2 * (p.speed*d + 2*p.error k) < ρ)
    (schedule : (s :: ts).IsChain fun u v =>
      (time u : ℝ) ≤ time v ∧ (time v : ℝ) - time u ≤ d ∧ Spaced a k time slot i ρ u)
    (sole : Bool) (j : ι) :
    Track (series a k time slot) sole s (slot s i) ts j ↔ j = slot (ts.getLastD s) i := by
  apply track_iff (a := series a k time slot) (p := i)
  apply schedule.imp
  intro u v h
  refine ⟨h.1, Or.inl ?_⟩
  intro l hl eq
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ margin) (h.2.2 l hl eq)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h.2.1 p.speed_nonneg) le_rfl) (by norm_num)

/-- Linear interpolation between the two returned positions. -/
def chord (x y : Plane) (u : ℝ) := (1-u) • x + u • y

/-- Once the two entries have been matched, no field readings are needed
inside the gap. The bound uses only a speed estimate for the true path. -/
theorem chord_error (b : Patch p f g I) {s t u : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (order : s ≤ t) (hu : u ∈ Icc (0:ℝ) 1) (inside : (1-u)*s + u*t ∈ I) :
    dist (chord (b.locate k s) (b.locate k t) u) (b.path ((1-u)*s + u*t)) ≤
      p.error k + p.speed * (t-s) / 2 := by
  let w := (1-u)*s + u*t
  have h0 := sub_nonneg.mpr hu.2
  have ds : dist s w = u * (t-s) := by
    rw [dist_comm, Real.dist_eq, show w-s = u*(t-s) by unfold w; ring,
      abs_of_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr order))]
  have dt : dist t w = (1-u) * (t-s) := by
    rw [Real.dist_eq, show t-w = (1-u)*(t-s) by unfold w; ring,
      abs_of_nonneg (mul_nonneg h0 (sub_nonneg.mpr order))]
  have aux (r : ℝ) (hr : r ∈ I) :
      dist (b.locate k r) (b.path w) ≤ p.error k + p.speed * dist r w :=
    (dist_triangle _ (b.path r) _).trans
      (add_le_add (b.locate_error hr k) (b.motion r hr w inside))
  have h := dist_add_add_le ((1-u) • b.locate k s) (u • b.locate k t)
    ((1-u) • b.path w) (u • b.path w)
  rw [← add_smul, sub_add_cancel, one_smul, dist_smul₀, dist_smul₀, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg hu.1] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left (aux s hs) h0)
    (mul_le_mul_of_nonneg_left (aux t ht) hu.1)).trans ?_)
  rw [ds, dt]
  linarith only [mul_nonneg (mul_nonneg p.speed_nonneg (sub_nonneg.mpr order))
    (sq_nonneg (2*u-1))]

/-- Strict spacing and position tests for `n` uniform intervals of
total duration `H`. There are `n+1` pictures including the first. -/
def Pass (p : Parameters) (k : ℕ) (H ρ tol : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ 2*(p.speed*(H/n) + 2*p.error k) < ρ ∧ p.error k + p.speed*(H/n)/2 < tol

/-- Round up strictly, including when the larger ratio is an integer. -/
def count (p : Parameters) (k : ℕ) (H ρ tol : ℝ) : ℕ :=
  ⌊max (2*p.speed*H/(ρ-4*p.error k)) (p.speed*H/(2*(tol-p.error k)))⌋₊ + 1

variable {H ρ tol : ℝ} {n : ℕ}

theorem count_iff (hH : 0 ≤ H) :
    Pass p k H ρ tol n ↔
      4*p.error k < ρ ∧ p.error k < tol ∧ count p k H ρ tol ≤ n := by
  have hv := p.speed_nonneg
  have enough (hp : 0 < n) (hs : 4*p.error k < ρ) (ht : p.error k < tol) :
      count p k H ρ tol ≤ n ↔
      2*(p.speed*(H/n) + 2*p.error k) < ρ ∧ p.error k + p.speed*(H/n)/2 < tol := by
    have hn : 0 < (n:ℝ) := by exact_mod_cast hp
    have ds := sub_pos.mpr hs
    have dt : 0 < 2*(tol-p.error k) := mul_pos (by norm_num) (sub_pos.mpr ht)
    rw [count, Nat.succ_le_iff, Nat.floor_lt (le_max_of_le_left
      (div_nonneg (by positivity) ds.le)), max_lt_iff, div_lt_iff₀ ds, div_lt_iff₀ dt,
      ← mul_div_assoc p.speed H]
    have a := (div_lt_iff₀ hn (b := p.speed*H) (a := (ρ-4*p.error k)/2))
    have b := (div_lt_iff₀ hn (b := p.speed*H) (a := 2*(tol-p.error k)))
    apply and_congr
    · constructor
      · intro h
        linarith only [a.mpr (by linarith only [h])]
      · intro h
        linarith only [a.mp (by linarith only [h])]
    · constructor
      · intro h
        linarith only [b.mpr (by linarith only [h])]
      · intro h
        linarith only [b.mp (by linarith only [h])]
  constructor
  · rintro ⟨hn, a, b⟩
    have h := mul_nonneg hv (div_nonneg hH (Nat.cast_nonneg (α := ℝ) n))
    have hs : 4*p.error k < ρ := by linarith
    have ht : p.error k < tol := by linarith
    exact ⟨hs, ht, (enough hn hs ht).mpr ⟨a,b⟩⟩
  · rintro ⟨hs, ht, h⟩
    have hn := lt_of_lt_of_le (show 0 < count p k H ρ tol from Nat.succ_pos _) h
    exact ⟨hn, (enough hn hs ht).mp h⟩

/-- Characterise existence of finite correction and frame counts for the
certificate. The accuracy floor can rule out every such pair. -/
theorem possible_iff (hH : 0 ≤ H) :
    (∃ k n, Pass p k H ρ tol n) ↔ 4*p.uncertainty < ρ ∧ p.uncertainty < tol := by
  constructor
  · rintro ⟨j, m, h⟩
    obtain ⟨hs, ht, _⟩ := (count_iff j hH).mp h
    exact ⟨by linarith only [hs, p.lower j], (p.lower j).trans_lt ht⟩
  · rintro ⟨hs, ht⟩
    obtain ⟨j, hj⟩ := (p.attainable (min (ρ/4) tol)).mpr (lt_min (by linarith) ht)
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hj
    exact ⟨j, count p j H ρ tol, (count_iff j hH).mpr ⟨by linarith, h2, le_rfl⟩⟩

end PhyslibColdAtoms.Simulation.TrackingBudget
