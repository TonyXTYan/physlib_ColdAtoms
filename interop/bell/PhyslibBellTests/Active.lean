/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.Trial
import PhyslibBellTests.Count

/-!
# Transferring a power guarantee to counted heralds

The alternative supplies a sequence of inputs with the calibrated joint
law and the actual registered readout on every live slot. To make a claim
by K successful heralds, require that these heralds eventually arrive.
The times between them can depend on the inputs.

The argument uses the complete stream law. Checking only the distribution
of one randomly selected herald would be insufficient.
-/

namespace PhyslibBellTests.Experiment

open MeasureTheory PhyslibQuantumMechanics.CHSH Filter

noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m} {L : Layout}
    (E : Experiment L F) {α : Type*} [MeasurableSpace α]

/-- The alternative supplies K live records almost surely, read from a
sequence of independent draws with a specified common law. No claim on
the number of calendar slots needed for K heralds follows from this model. -/
structure Repeats (μ : Measure Ω) (g : α → Record) (ν : Measure α) [IsProbabilityMeasure ν]
    (K : ℕ) where
  /-- Inputs in herald order. An unobserved tail may complete a finite run. -/
  stream : Ω → ℕ → α
  /-- The stream is a random variable on the experiment space. -/
  measurable : Measurable stream
  /-- Joint law of the input sequence, including any unobserved tail. -/
  law : μ.map stream = Measure.infinitePi (fun _ : ℕ => ν)
  /-- Each herald consumes exactly the next input and preserves both outputs. -/
  read : ∀ᵐ ω ∂μ, ∀ i, ω ∈ E.live i →
    E.capture.run.read i ω = g (stream ω (Herald.count E.live i ω))
  /-- At least K signals arrive with probability one. -/
  reaches : ∀ᵐ ω ∂μ, ∃ n, K ≤ Herald.count E.live n ω

/-- No rejection through the Kth live record. The initial value and
all idle slots up to the next live record are included. -/
def miss (b : Strategy F) (X : Record → ℝ) (c : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∀ i, Herald.count E.live i ω ≤ K → E.evidence b X i ω < c}

/-- For a constant stake the probability of no crossing depends on the
law of the live records alone. Idle placeholders never enter the test. -/
theorem miss_eq {μ : Measure Ω} {ν : Measure α} [IsProbabilityMeasure ν]
    {g : α → Record} (hg : Measurable g) {K : ℕ} (rep : E.Repeats μ g ν K)
    (X : Record → ℝ) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    μ.real (E.miss (constantStake F b hb) X c K) =
      (Measure.infinitePi (fun _ : ℕ => ν)).real {w | ∀ k ≤ K,
        (readStream hg).evidence (constantStake (past α) b hb) X k w < c} := by
  have h := Herald.miss_eq E.capture.run E.live E.known hg X hb rep.stream
    rep.measurable K rep.read rep.reaches (c := c)
  rw [rep.law] at h
  exact h

end
end PhyslibBellTests.Experiment
