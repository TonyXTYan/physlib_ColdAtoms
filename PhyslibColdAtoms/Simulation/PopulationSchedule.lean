/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Simulation.PopulationRecovery
import Mathlib.Data.List.Chain

/-!
# When does adding observations preserve a track?

## Overview

A detector sees each particle once per picture but can list them in any
order. Suppose the particles keep their labels, move by at most the speed
bound `v` times the elapsed time, and are localised to within `ε`.
A sampling interval of length `d` then needs a search radius
`r = v * d + 2 * ε`. At each observation we may choose the next interval
using the measured distances to other particles of the same label.
Distances greater than `2 * r` suffice to recover that step.

An extra observation can spoil a match. To protect **every** subdivision
of the interval, it suffices that the observed distances at the start
exceed `2 * (v * d + 3 * ε)`. The extra `2 * ε` in the required distance
allows for the two errors in that initial distance. The true separation
can then decrease at twice the speed bound and still protect every step.
Only the particle being followed needs this separation from its rivals.

## Key results

* `track_iff` identifies the endpoint on a schedule with a spacing check
  at the start of each gap.
* `subdivision_iff` uses one stronger check for the entire interval.
* `same_endpoint` compares schedules with different intermediate times
  and different matching rules.
* `tie_after_insertion` shows what can go wrong at equality.
-/

noncomputable section

namespace PhyslibColdAtoms.Simulation.PopulationSchedule

open PopulationRecovery

/-- Pictures indexed by `T`. The unknown permutation `slot t` takes the
persistent identity to its entry in picture `t`. The true positions use
the same local indices as the measured frame. -/
structure Series (T ι X S : Type*) [PseudoMetricSpace X] (v ε : ℝ) where
  time : T → ℝ
  frame : T → Frame ι X S
  truth : T → ι → X
  slot : T → Equiv.Perm ι
  speed : 0 ≤ v
  label : ∀ s t p, (frame s).label (slot s p) = (frame t).label (slot t p)
  error : ∀ s i, dist (truth s i) ((frame s).pos i) ≤ ε
  motion : ∀ s t, time s ≤ time t → ∀ p,
    dist (truth s (slot s p)) (truth t (slot t p)) ≤ v * (time t - time s)

variable {T ι X S : Type*} [PseudoMetricSpace X] {v ε : ℝ}
  (a : Series T ι X S v ε) (p : ι)

/-- Each gap has its own search radius. -/
def reach (s t : T) : ℝ := v * (a.time t - a.time s) + 2 * ε

/-- A step can use either the measured or the true initial spacing. -/
def Safe (s t : T) : Prop :=
  a.time s ≤ a.time t ∧
  (SeparatedAt (a.frame s).pos (a.frame s).label (reach a s t) (a.slot s p) ∨
   SeparatedAt (a.truth s) (a.frame s).label (reach a s t) (a.slot s p))

/-- Follow the sole candidate in both directions if `sole` is true and
the reciprocal nearest neighbour otherwise. A missing step breaks the track.
Only the measured frames, search radii and local indices enter the rule. -/
def Track (sole : Bool) (s : T) (i : ι) : List T → ι → Prop
  | [], j => j = i
  | t :: ts, j => ∃ k,
    (if sole then Isolated else Mutual) (a.frame s) (a.frame t) (reach a s t) i k ∧
      Track sole t k ts j

variable {a p} {s t u : T} {ts : List T}

/-- The two spacing tests imply recovery in the actual frame indices. -/
theorem step (h : Safe a p s t) :
    RecoversAt (a.frame s) (a.frame t) (reach a s t) (a.slot s p) (a.slot t p) := by
  let e := (a.slot s).symm.trans (a.slot t)
  have hs (i) : (a.frame s).label i = (a.frame t).label (e i) := by
    simpa [e] using a.label s t ((a.slot s).symm i)
  have hm (i) : dist (a.truth s i) (a.truth t (e i)) ≤ v * (a.time t - a.time s) := by
    simpa [e] using a.motion s t h.1 ((a.slot s).symm i)
  rw [show a.slot t p = e (a.slot s p) by simp [e]]
  rcases h.2 with obs | real
  · apply recovery_of_observed e hs _ obs
    intro i
    unfold reach
    linarith only [a.error s i, a.error t (e i), hm i, dist_triangle4_left
      (a.truth s i) (a.truth t (e i)) ((a.frame s).pos i) ((a.frame t).pos (e i))]
  · exact recovery_of_motion e (a.truth s) (a.truth t ∘ e) v (a.time t - a.time s) ε
      hs (a.error s) (fun i => a.error t (e i)) hm real

/-- Each gap can be chosen separately. When the start of every step passes
its own spacing check, precisely one endpoint can be reached by either rule. -/
theorem track_iff (safe : (s :: ts).IsChain (Safe a p)) (sole : Bool) (j : ι) :
    Track a sole s (a.slot s p) ts j ↔ j = a.slot (ts.getLastD s) p := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨first, rest⟩ := List.isChain_cons_cons.mp safe
    have one (k) :
        (if sole then Isolated else Mutual) (a.frame s) (a.frame t)
          (reach a s t) (a.slot s p) k ↔ k = a.slot t p := by
      cases sole
      · exact (step first k).2.2
      · exact (step first k).2.1
    simp only [Track, one, exists_eq_left, List.getLastD_cons]
    exact ih rest

/-- Removing the two localisation errors in the first picture leaves
enough true separation for the whole interval. -/
theorem initial_spacing
    (h : SeparatedAt (a.frame s).pos (a.frame s).label (reach a s t + ε) (a.slot s p)) :
    SeparatedAt (a.truth s) (a.frame s).label (reach a s t) (a.slot s p) := by
  intro k hk hl
  linarith only [h k hk hl, a.error s (a.slot s p), a.error s k, dist_triangle4_left
    (a.truth s (a.slot s p)) (a.truth s k) ((a.frame s).pos (a.slot s p)) ((a.frame s).pos k)]

/-- Two particles can close the distance by at most twice the speed bound
times the elapsed time. Their margin thus covers the remaining interval. -/
theorem advance (hsu : a.time s ≤ a.time u)
    (h : SeparatedAt (a.truth s) (a.frame s).label (reach a s t) (a.slot s p)) :
    SeparatedAt (a.truth u) (a.frame u).label (reach a u t) (a.slot u p) := by
  intro k hk hl
  obtain ⟨q, rfl⟩ := (a.slot u).surjective k
  have different := (a.slot s).injective.ne ((a.slot u).injective.ne_iff.mp hk)
  have label := (a.label s u q).trans (hl.trans (a.label s u p).symm)
  have far := h _ different label
  unfold reach at far ⊢
  linarith only [far, a.motion s u hsu p, a.motion s u hsu q, dist_triangle4_right
    (a.truth s (a.slot s p)) (a.truth s (a.slot s q))
    (a.truth u (a.slot u p)) (a.truth u (a.slot u q))]

private theorem safe_subdivision (ordered : (s :: ts).IsChain (fun x y => a.time x ≤ a.time y))
    (h : SeparatedAt (a.truth s) (a.frame s).label (reach a s (ts.getLastD s)) (a.slot s p)) :
    (s :: ts).IsChain (Safe a p) := by
  induction ts generalizing s with
  | nil => exact .singleton _
  | cons u ts ih =>
    obtain ⟨hsu, rest⟩ := List.isChain_cons_cons.mp ordered
    rw [List.getLastD_cons] at h
    have hut : a.time u ≤ a.time (ts.getLastD u) := by
      rw [← List.getLast_eq_getLastD (List.cons_ne_nil u ts)]
      exact rest.induction (fun t => a.time u ≤ a.time t) _
        (fun ⦃_ _⦄ hx hy => hy.trans hx) (fun _ => le_rfl) _ (List.getLast_mem _)
    refine List.isChain_cons_cons.mpr ⟨⟨hsu, .inr ?_⟩, ih rest (advance hsu h)⟩
    intro k hk hl
    have far := h _ hk hl
    unfold reach at far ⊢
    linarith only [far, mul_le_mul_of_nonneg_left hut a.speed]

/-- Check just the measured spacing at the start, with an extra `2 * ε`
in the spacing margin. Any ordered subdivision recovers the same identity. -/
theorem subdivision_iff (ordered : (s :: ts).IsChain (fun x y => a.time x ≤ a.time y))
    (h : SeparatedAt (a.frame s).pos (a.frame s).label
      (reach a s (ts.getLastD s) + ε) (a.slot s p)) (sole : Bool) (j : ι) :
    Track a sole s (a.slot s p) ts j ↔ j = a.slot (ts.getLastD s) p :=
  track_iff (safe_subdivision ordered (initial_spacing h)) sole j

/-- With a common last picture, intermediate times and matching rules
can both differ. Neither schedule needs to be a sublist of the other. -/
theorem same_endpoint {us : List T}
    (first : (s :: ts).IsChain (fun x y => a.time x ≤ a.time y))
    (second : (s :: us).IsChain (fun x y => a.time x ≤ a.time y))
    (last : ts.getLastD s = us.getLastD s)
    (h : SeparatedAt (a.frame s).pos (a.frame s).label
      (reach a s (ts.getLastD s) + ε) (a.slot s p)) (r₁ r₂ : Bool) (j : ι) :
    Track a r₁ s (a.slot s p) ts j ↔ Track a r₂ s (a.slot s p) us j := by
  rw [subdivision_iff first h, last]
  rw [last] at h
  exact (subdivision_iff second h _ _).symm

/-- Two stationary particles at `1` and `d - 1`. At the first observation
the errors move them apart, then towards one another. At the last observation
both are measured one unit to the left. -/
def stationary (d : ℝ) : Series (Fin 3) Bool ℝ Unit 0 1 where
  time t := t.val
  frame t := ⟨fun i =>
    if i then (if t = 0 then d else d - 2) else (if t = 1 then 2 else 0), fun _ => ()⟩
  truth _ i := if i then d - 1 else 1
  slot _ := Equiv.refl _
  speed := le_rfl
  label _ _ _ := rfl
  error := by
    intro t i
    cases i <;> simp only [Real.dist_eq, Bool.false_eq_true, ite_false, ite_true] <;>
      split <;> norm_num [abs_le]
  motion := by
    intro s t h p
    simp

/-- Both rules recover the first particle with or without the middle
picture when the initial measured spacing is greater than six. -/
theorem stationary_track {d : ℝ} (hd : 6 < d) (sole : Bool) :
    Track (stationary d) sole 0 false [1, 2] false ∧
    Track (stationary d) sole 0 false [2] false := by
  have far : SeparatedAt ((stationary d).frame 0).pos ((stationary d).frame 0).label
      (reach (stationary d) 0 2 + 1) false := by
    intro k hk _
    cases k
    · exact (hk rfl).elim
    · norm_num [stationary, reach, Real.dist_eq, abs_of_pos (show 0 < d by linarith)]
      exact hd
  constructor
  · exact (subdivision_iff (a := stationary d) (p := false) (s := 0) (ts := [1, 2])
      (by norm_num [List.isChain_cons_cons, stationary]) far sole false).2 rfl
  · exact (subdivision_iff (a := stationary d) (p := false) (s := 0) (ts := [2])
      (by norm_num [List.isChain_cons_cons, stationary]) far sole false).2 rfl

/-- At exactly six times the error, a direct match succeeds. Adding the
middle picture places the first detection at `2`, equidistant from both
final detections at `0` and `4`. Neither rule reaches any endpoint. -/
theorem tie_after_insertion (sole : Bool) :
    let b := stationary 6
    dist ((b.frame 0).pos false) ((b.frame 0).pos true) = 2 * (reach b 0 2 + 1) ∧
    Track b sole 0 false [2] false ∧ ∀ j, ¬ Track b sole 0 false [1, 2] j := by
  intro b
  have safe (t : Fin 3) : Safe b false 0 t := by
    refine ⟨by simp [b, stationary], .inl ?_⟩
    intro k hk _
    cases k
    · exact (hk rfl).elim
    · norm_num [b, stationary, reach, Real.dist_eq]
  refine ⟨by norm_num [b, stationary, reach, Real.dist_eq], ?_, ?_⟩
  · exact (track_iff (s := 0) (ts := [2])
      (List.isChain_cons_cons.mpr ⟨safe 2, .singleton _⟩) sole false).2 rfl
  · rintro j ⟨k, first, l, second, _⟩
    have h : k = false := by
      cases sole
      · exact (step (safe 1) k).2.2.mp first
      · exact (step (safe 1) k).2.1.mp first
    subst k
    cases sole
    · have tie := second.2.1 (!l) (by simp) rfl
      cases l <;> norm_num [b, stationary, Real.dist_eq] at tie
    · have other := second.2.1 (!l) (by cases l <;>
        norm_num [b, stationary, reach, Candidate, Real.dist_eq])
      simp at other

end PhyslibColdAtoms.Simulation.PopulationSchedule
