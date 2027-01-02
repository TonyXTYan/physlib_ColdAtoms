/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.Example

/-!
# A common gate under bounded timing errors

The relativistic station budget allows clock offsets of up to five
units, a switch taking at most twenty and a readout of at most forty.
For a guaranteed common gate we also specify minimum durations of fifteen
and thirty-five. Allow two additional units of error on each tag itself.

The widest safe recorded interval relative to a herald is then [277,293].
The physical tag must be after switching and no later than final readout,
even at the worst calibration. Every tag produced between 279 and 291
is accepted. No distributional assumptions about the offsets are needed.

These bounds use a single laboratory time unit with c = 1. All numerical
tolerances are illustrative and require experimental justification.
-/

namespace PhyslibBellTests.Calibration

open PhysLibRelativity.SR.Bell PhyslibQuantumOptics.BellTiming
open PhyslibQuantumMechanics.CHSH MeasureTheory

noncomputable section

/-- In addition to the upper bounds in `Timing`, leave a guaranteed
integration period after the switch. -/
def Covered (a : Timing) : Prop := 15 ≤ a.switching ∧ 35 ≤ a.readout

/-- Worst case for opening a gate. -/
def latestSwitch : Timing := ⟨3, 10, 5, 20, 40, by norm_num, by norm_num⟩

/-- Worst case for closing a gate. -/
def earliestClose : Timing := ⟨-3, 0, -5, 15, 35, by norm_num, by norm_num⟩

/-- True times compatible with a recorded stamp must lie in the closed
integration interval, for every allowed calibration of a station at x. -/
def Safe (n : ℕ) (x u : ℝ) : Prop :=
  ∀ a : Timing, Covered a → ∀ t : ℝ, |t - u| ≤ 2 →
    time (a.choice n x) + a.switching ≤ t ∧ t ≤ time (a.outcome n x)

/-- A single periodic gate, fixed before the settings at either station. -/
def gate := Gates.periodic 285 1000 8 (by norm_num) (by norm_num)

/-- The gate includes exactly the stamps safe against all allowed errors.
For necessity use the latest switch with an early physical tag and the
earliest deadline with a late physical tag. -/
theorem safe_iff (n : ℕ) (x u : ℝ) : Safe n x u ↔ |u - gate.centre n| ≤ gate.width := by
  simp only [gate, Gates.periodic, Safe, Timing.choice, Timing.outcome, time_onAxis]
  constructor
  · intro h
    have ha := (h latestSwitch (by norm_num [Covered, latestSwitch]) (u - 2)
      (by rw [abs_le]; constructor <;> linarith)).1
    have hb := (h earliestClose (by norm_num [Covered, earliestClose]) (u + 2)
      (by rw [abs_le]; constructor <;> linarith)).2
    simp only [latestSwitch, earliestClose] at ha hb
    rw [abs_le]
    constructor <;> linarith
  · intro hu a h t ht
    obtain ⟨_, _, ho, hw, _⟩ := a.bounds
    rw [abs_le] at hu ht ho
    constructor <;> linarith [h.1, h.2, hw.2]

/-- Tags from the inner twelve units are accepted despite any time error
up to two. The wider gate also retains both of its endpoints. -/
theorem accepted {n : ℕ} {t u : ℝ} (ht : |t - gate.centre n| ≤ 6) (hu : |t - u| ≤ 2) :
    gate.click n [u] = true := by
  rw [Gates.click_iff]
  refine ⟨u, by simp, ?_⟩
  rw [abs_sub_comm] at hu
  exact (abs_sub_le u t _).trans ((add_le_add hu ht).trans (by norm_num [gate, Gates.periodic]))

/-- Each accepted stamp lies in the correct response interval of this arm. -/
theorem fits (n : ℕ) (x : ℝ) (a : Timing) (ha : Covered a) :
    Fits gate n (a.choice n x) (a.outcome n x) := by
  obtain ⟨_, _, ho, hw, _⟩ := a.bounds
  rw [abs_le] at ho
  simp only [Fits, gate, Gates.periodic, Timing.choice, Timing.outcome, time_onAxis]
  constructor <;> linarith [ha.1, ha.2]

/-- Either arm may vary its timing independently from trial to trial
while using the very same fixed gate. -/
def layout (a b : ℕ → Timing) (ha : ∀ n, Covered (a n)) (hb : ∀ n, Covered (b n)) :
    Layout where
  schedule := schedule a b
  left := gate
  right := gate
  fitsA n := fits n (-200) (a n) (ha n)
  fitsB n := fits n 200 (b n) (hb n)

/-- A concrete schedule combines opposite timing extremes on the two arms. -/
def extremes : Layout :=
  layout (fun _ => latestSwitch) (fun _ => earliestClose)
    (by intro; norm_num [Covered, latestSwitch]) (by intro; norm_num [Covered, earliestClose])

/-- The shared-memory model remains admissible under these extreme delays. -/
theorem extremes_null :
    (Experiment.mk (encode extremes memoryRun) signal signal_known).Null memoryLaw (1/4) := by
  intro n hp
  exact causal_encode extremes (Herald.local_restrict (signal_known n) hp
    (memoryRun.measurable n) (memoryTrial_local n))

end
end PhyslibBellTests.Calibration
