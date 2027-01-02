/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.Causality
import PhyslibBellTests.Herald

/-!
# An event-ready Bell test in calendar time

The observer knows whether slot i starts a trial before seeing its settings.
The complete record is kept for every such trial, including every miss.
Each displayed product depends only on the registered entries and the
predictable stakes. A stopped or repeatedly inspected test has the same
false-alarm bound.

The conditional assumptions are made separately under the law of each
positive-probability herald. Idle slots require neither a setting draw nor
a potential response. A choice between several tests after observation
requires an additional allocation of the error budget.
-/

namespace PhyslibBellTests

open MeasureTheory PhyslibQuantumMechanics PhyslibQuantumMechanics.CHSH PhysLibRelativity.SR.Bell

noncomputable section

/-- A stream of labelled candidate slots and a herald decision observable
at the start of each slot, before the settings are generated. -/
structure Experiment {Ω : Type*} [m : MeasurableSpace Ω] (L : Layout) (F : Filtration ℕ m) where
  /-- Complete local data, with arbitrary placeholders allowed on idle slots. -/
  capture : Capture L F
  /-- The event that the common herald starts a trial in the given slot. -/
  live : ℕ → Set Ω
  /-- Each decision to run is predictable in the observed history. -/
  known : ∀ i, MeasurableSet[F i] (live i)

namespace Experiment

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m} {L : Layout}
    (E : Experiment L F) {μ : Measure Ω} {c ℓ : ℝ}

open scoped Classical in
/-- The public entry contains a unique slot identifier and four bits.
Only the absence of the herald suppresses the entry. -/
def entry (i : ℕ) (ω : Ω) : Option (ℕ × Record) :=
  if ω ∈ E.live i then some (i, E.capture.run.read i ω) else none

/-- Every signalled trial is registered with its actual setting pair
and both gated outcomes, including false bits for empty tag lists. -/
theorem register {i : ℕ} {ω : Ω} (h : ω ∈ E.live i) :
    E.entry i ω = some (i, L.read i (E.capture.raw i ω)) ∧
    time (L.schedule.trial i).herald < time (L.schedule.trial i).chooseA ∧
    time (L.schedule.trial i).herald < time (L.schedule.trial i).chooseB :=
  ⟨by simp [entry, h, Capture.run], (L.label i i rfl).2⟩

/-- The register cannot drop a double miss or accept an idle placeholder. -/
@[simp] theorem empty_iff (i : ℕ) (ω : Ω) : E.entry i ω = none ↔ ω ∉ E.live i := by
  by_cases h : ω ∈ E.live i <;> simp [entry, h]

/-- Each nonempty entry bears its own identifier. -/
theorem unique {i j : ℕ} {ω : Ω} {z : Record} (h : E.entry i ω = some (j, z)) :
    i = j ∧ E.capture.run.read i ω = z := by
  by_cases hi : ω ∈ E.live i <;> simp [entry, hi] at h
  exact h

/-- The observer can read the labelled entry by the end of the slot. -/
theorem entry_known (i : ℕ) : Measurable[F (i+1), ⊤] (E.entry i) := by
  classical
  let _ : MeasurableSpace (Option (ℕ × Record)) := ⊤
  let f : Record → Option (ℕ × Record) := fun z => some (i, z)
  exact ((measurable_of_finite f).comp (E.capture.run.known i)).piecewise
    (F.mono (Nat.le_succ i) _ (E.known i)) measurable_const

/-- In each slot of positive herald probability impose the causal
response and conditional setting hypotheses under the heralded law. -/
def Null (μ : Measure Ω) (ℓ : ℝ) : Prop :=
  ∀ i, μ (E.live i) ≠ 0 →
    E.capture.CausalAt (ProbabilityTheory.cond μ (E.live i)) ℓ i

/-- Evidence in the first n calendar slots, starting from one. -/
def evidence (b : Strategy F) (X : Record → ℝ) : ℕ → Ω → ℝ :=
  E.capture.run.evidence (Herald.masked b E.live E.known) X

/-- The observer needs only the entries and the stakes. Idle slots have
multiplier one. Every recorded trial uses one factor, even with no clicks. -/
theorem evidence_entries (b : Strategy F) (X : Record → ℝ) (n : ℕ) (ω : Ω) :
    E.evidence b X n ω = ∏ i ∈ Finset.range n,
      ((E.entry i ω).elim 1 (fun z => 1 + (b i).value ω * X z.2)) := by
  unfold evidence Run.evidence capital
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : ω ∈ E.live i
  · rw [Herald.factor_active _ _ _ _ _ hi]
    simp [entry, hi, Run.factors, Stake.factor]
  · rw [Herald.factor_idle _ _ _ _ _ hi]
    simp [entry, hi]

variable [IsProbabilityMeasure μ]

/-- **Joint false-alarm theorem.** With arbitrary memory and a conditional
setting floor on live slots, the probability of ever reaching c is at most
1/c. The stakes can use the complete past and the current herald. -/
theorem anytime (b : Strategy F) (hℓ : ℓ ∈ Set.Icc (0 : ℝ) (1/4))
    (h : E.Null μ ℓ) (hc : 0 < c) :
    μ.real {ω | ∃ n, c ≤ E.evidence b (advantage ℓ) n ω} ≤ 1/c :=
  Herald.anytime E.capture.run b E.live E.known hℓ (fun i hi => (h i hi).localAt) hc

/-- For conditionally uniform settings the gain over constant answers
gives the same all-times guarantee. This is the ColdAtoms score. -/
theorem anytime_change (b : Strategy F) (h : E.Null μ (1/4)) (hc : 0 < c) :
    μ.real {ω | ∃ n, c ≤ E.evidence b change n ω} ≤ 1/c :=
  Herald.anytime_change E.capture.run b E.live E.known (fun i hi => (h i hi).localAt) hc

/-- Every slot of this concrete timing model starts a trial. -/
def every (L : Layout) (R : Run F) : Experiment L F :=
  ⟨encode L R, fun _ => Set.univ, fun _ => MeasurableSet.univ⟩

/-- If all slots fire, the original test is recovered on every path. -/
@[simp] theorem every_evidence (L : Layout) (R : Run F) (b : Strategy F) (X : Record → ℝ) :
    (every L R).evidence b X = R.evidence b X := by
  simp only [evidence, every, run_encode, Herald.evidence_univ]

end Experiment
end
end PhyslibBellTests
