/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysLibRelativity.SR.BellLocality
import PhyslibQuantumOptics.Sources.BellTiming
import PhyslibQuantumMechanics.Nonlocality.CHSHAnytime

/-!
# Time tags and records for a heralded Bell test

Each slot has a common label n. The herald in a successful slot reaches
both stations before the choices. Each station closes its own gate by
the time the output is fixed. Tags from the designated output are
combined by OR, without consulting the other station. A recognised
herald produces a complete record even when both lists are empty.

The schedule uses one laboratory clock with c = 1. Connecting local
time tags to that clock, identifying the true origin of a click and
ensuring that a list contains all relevant tags require calibration.
-/

namespace PhyslibBellTests

open PhysLibRelativity.SR.Bell PhyslibQuantumOptics.BellTiming
open PhyslibQuantumMechanics.CHSH MeasureTheory

noncomputable section

/-- The closed gate lies between setting generation and the final local readout. -/
def Fits (g : Gates) (i : ℕ) (start stop : Event) : Prop :=
  time start ≤ g.centre i - g.width ∧ g.centre i + g.width ≤ time stop

/-- The two gates are fixed in advance on a separated, ordered schedule. -/
structure Layout where
  /-- A slot on each possible herald emission, including idle slots. -/
  schedule : Schedule
  /-- Local gates on Alice's designated channel. -/
  left : Gates
  /-- Local gates on Bob's designated channel. -/
  right : Gates
  /-- Alice's gate fits the physical response interval. -/
  fitsA : ∀ n, Fits left n (schedule.trial n).chooseA (schedule.trial n).outA
  /-- Bob's gate fits the physical response interval. -/
  fitsB : ∀ n, Fits right n (schedule.trial n).chooseB (schedule.trial n).outB

/-- The two settings and local lists of time tags at the designated outputs. -/
structure Raw where
  /-- Both settings, with Alice's first. -/
  settings : Bool × Bool
  /-- All candidate tags from Alice's designated detector. -/
  left : List ℝ
  /-- All candidate tags from Bob's designated detector. -/
  right : List ℝ

/-- In the nominal example the stations choose at 250, integrate from
270 to 300, and seal their records by 300, relative to each herald. -/
def nominal : Layout where
  schedule := demo
  left := Gates.periodic 285 1000 15 (by norm_num) (by norm_num)
  right := Gates.periodic 285 1000 15 (by norm_num) (by norm_num)
  fitsA n := by simp [Fits, Gates.periodic]; constructor <;> linarith
  fitsB n := by simp [Fits, Gates.periodic]; constructor <;> linarith

namespace Layout

variable (L : Layout)

/-- The source time identifies the slot uniquely and precedes both choices. -/
theorem label (i j : ℕ)
    (he : time (L.schedule.trial i).herald = time (L.schedule.trial j).herald) :
    i = j ∧ time (L.schedule.trial i).herald < time (L.schedule.trial i).chooseA ∧
    time (L.schedule.trial i).herald < time (L.schedule.trial i).chooseB :=
  ⟨L.schedule.herald_injective he, (L.schedule.ready i).herald_lt_chooseA,
    (L.schedule.ready i).herald_lt_chooseB⟩

/-- A tag accepted by either station belongs to this slot's laboratory window. -/
theorem in_window (n : ℕ) {t : ℝ}
    (ht : |t - L.left.centre n| ≤ L.left.width ∨ |t - L.right.centre n| ≤ L.right.width) :
    t ∈ L.schedule.window n := by
  rcases ht with h | h
  · obtain ⟨hl, hu⟩ := abs_le.mp h
    obtain ⟨ha, hb⟩ := L.fitsA n
    exact ⟨(L.schedule.ready n).herald_lt_chooseA.le.trans
      (ha.trans (by linarith)), le_max_of_le_left (le_trans (by linarith) hb)⟩
  · obtain ⟨hl, hu⟩ := abs_le.mp h
    obtain ⟨ha, hb⟩ := L.fitsB n
    exact ⟨(L.schedule.ready n).herald_lt_chooseB.le.trans
      (ha.trans (by linarith)), le_max_of_le_right (le_trans (by linarith) hb)⟩

/-- Even at different stations a time cannot be assigned to two distinct slots. -/
theorem unambiguous {i j : ℕ} {t : ℝ}
    (hi : |t - L.left.centre i| ≤ L.left.width ∨ |t - L.right.centre i| ≤ L.right.width)
    (hj : |t - L.left.centre j| ≤ L.left.width ∨ |t - L.right.centre j| ≤ L.right.width) :
    i = j :=
  L.schedule.window_unique (L.in_window i hi) (L.in_window j hj)

/-- Fixed local threshold readout. No coincidence predicate enters this map. -/
def read (n : ℕ) (d : Raw) : Record :=
  (d.settings, L.left.click n d.left, L.right.click n d.right)

/-- Two misses are a recorded pair of false bits at the actual settings. -/
@[simp] theorem misses (n : ℕ) (s : Bool × Bool) :
    L.read n ⟨s, [], []⟩ = (s, false, false) := rfl

/-- Concatenating tag lists combines bits by OR at each station independently. -/
theorem combine (n : ℕ) (s : Bool × Bool) (a b a' b' : List ℝ) :
    L.read n ⟨s, a ++ a', b ++ b'⟩ =
      (s, L.left.click n a || L.left.click n a', L.right.click n b || L.right.click n b') := by
  simp only [read, Gates.click_append]

end Layout

/-- A concrete realisation of a designated click uses two tags at the
nominal arrival. This tests the multiple-click rule as well as misses. -/
def tags (g : Gates) (n : ℕ) (bit : Bool) : List ℝ :=
  if bit then [g.centre n, g.centre n] else []

/-- The two-tag representation recovers either binary output exactly. -/
@[simp] theorem click_tags (g : Gates) (n : ℕ) (bit : Bool) :
    g.click n (tags g n bit) = bit := by
  cases bit
  · rfl
  · rw [g.click_iff]
    exact ⟨g.centre n, by simp [tags], by simpa using g.nonneg⟩

/-- The same tags cannot be counted on a neighbouring trial. -/
theorem tags_other (g : Gates) {i j : ℕ} (h : i ≠ j) (bit : Bool) :
    g.click j (tags g i bit) = false := by
  by_contra! e
  obtain ⟨t, ht, hj⟩ := (g.click_iff j _).mp (Bool.eq_true_of_not_eq_false e)
  have hi : t = g.centre i := by cases bit <;> simp_all [tags]
  exact h (g.unique (by simpa [hi] using g.nonneg) hj)

/-- A signal stream on a layout. Only the registered record must be known
by the end of the slot. No measurability of unobserved fine timing is used. -/
structure Capture {Ω : Type*} [m : MeasurableSpace Ω] (L : Layout) (F : Filtration ℕ m) where
  /-- On idle slots this can be a dummy value. -/
  raw : ℕ → Ω → Raw
  /-- The four scored bits are available before the next slot. -/
  known : ∀ n, Measurable[F (n+1)] (L.read n ∘ raw n)

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m} {L : Layout}

/-- Form the sequence of complete records. Idle slots will have stake zero. -/
def Capture.run (c : Capture L F) : Run F := ⟨fun i => L.read i ∘ c.raw i, c.known⟩

/-- Encode an existing stream in a concrete timing model. This construction
supplies a witness for the timing assumptions, without inferring them from data. -/
def encode (L : Layout) (R : Run F) : Capture L F where
  raw n ω := ⟨(R.read n ω).1, tags L.left n (R.read n ω).2.1, tags L.right n (R.read n ω).2.2⟩
  known n := by simpa [Function.comp_def, Layout.read] using R.known n

/-- All scores and prefix products are preserved by this encoding. -/
@[simp] theorem run_encode (L : Layout) (R : Run F) : (encode L R).run = R := by
  cases R
  simp [encode, Capture.run, Layout.read, Function.comp_def]

end
end PhyslibBellTests
