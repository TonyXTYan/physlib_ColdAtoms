/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.Applications

/-!
# False alarms of both monitors in a local experiment

Use the nominal gates. After the initial trial, Bob's last setting decides
the next herald. Bob repeats the shared memory bit. Alice adds her setting to it
modulo two. A live trial with settings (true, false) decreases both
products. A run of (true, true) keeps the heralds coming, increases both
products and can trigger both tests on the same path.

* `crossingExperiment_null` verifies locality, timing and the setting floor.
* `crossing_lowers` gives a lower bound on the probability of an initial fall.
* `optical_early` rules out crossing 20 before slot count 314 on any path.
* `crossing_positive` exhibits a positive probability of both products
  crossing the threshold, despite the local construction.
* `crossing_bounds` gives the individual five per cent guarantees.

These are two prespecified tests. Choosing whichever crosses first requires
a separate error allocation, as in `both_monitors`.
-/

namespace PhyslibBellTests

open PhyslibQuantumMechanics PhyslibQuantumMechanics.CHSH MeasureTheory
open PhyslibColdAtoms.Scattering.StripDesign

noncomputable section

private def respond (z : Record) : Record := (z.1, z.1.1 ^^ z.2.1, z.2.2)

private def crossingRun : Run (past (Bool × Bool)) where
  read n := respond ∘ memoryTrial n
  known n := (measurable_of_finite respond).comp (memoryTrial_known n)

/-- Alice uses her own setting and the shared bit. Bob uses only the
shared bit. The herald rule and gates are those of the memory example. -/
def crossingExperiment : Experiment nominal (past (Bool × Bool)) :=
  ⟨encode nominal crossingRun, signal, signal_known⟩

/-- This scheme is local with a conditionally uniform setting pair,
including after conditioning on the herald in each live slot. -/
theorem crossingExperiment_null : crossingExperiment.Null memoryLaw (1/4) := by
  intro n hp
  apply causal_encode
  apply Herald.local_restrict (signal_known n) hp (crossingRun.measurable n)
  refine ⟨_, fun x ω => x ^^ memoryBit n ω, fun _ => memoryBit n, le_rfl, (past _).le n,
    fun x => (measurable_of_finite (fun a => x ^^ a)).comp (memoryBit_known n),
    fun _ => memoryBit_known n, ae_of_all _ fun _ => rfl, ?_⟩
  exact (memoryTrial_local n).cond_selected

/-- When Alice's setting is true, the sign of both scores depends on
Bob's setting. Neither score depends on the shared memory bit. -/
theorem crossing_scores {ω : ℕ → Bool × Bool} {i : ℕ} {y : Bool} (h : ω i = (true, y)) :
    let z := crossingExperiment.capture.run.read i ω
    advantage (1/4) z = (if y then 1/4 else -3/4) ∧
    change z = (if y then 1 else -1) := by
  simp only [crossingExperiment, run_encode, crossingRun, Function.comp_apply, respond,
    memoryTrial, h, advantage, change, score, win]
  cases memoryBit i ω <;> cases y <;> norm_num

/-- The first n setting pairs are (true, y). -/
def settingPrefix (y : Bool) (n : ℕ) : Set (ℕ → Bool × Bool) :=
  {ω | ∀ i < n, ω i = (true, y)}

/-- Exact probability of either specified initial string of settings. -/
theorem prefix_rate (y : Bool) (n : ℕ) : memoryLaw.real (settingPrefix y n) = (1/4)^n := by
  have he : settingPrefix y n =
      (Finset.range n : Set ℕ).pi (fun _ => {(true, y)}) := by
    ext ω
    simp [settingPrefix, Set.mem_pi]
  rw [he, Measure.real, memoryLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    Finset.prod_const, Finset.card_range, ENNReal.toReal_pow]
  congr 1
  norm_num [fairPair, Fintype.card_prod]

private theorem prefix_product {n : ℕ} {ω : ℕ → Bool × Bool}
    (hl : ∀ i < n, ω ∈ signal i) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    {X : Record → ℝ} {x : ℝ} (hx : ∀ i < n, X (crossingExperiment.capture.run.read i ω) = x) :
    crossingExperiment.evidence (constantStake _ b hb) X n ω = (1 + b*x)^n := by
  rw [Experiment.evidence_entries]
  refine (Finset.prod_congr rfl (g := fun _ => 1 + b*x) ?_).trans ?_
  · intro i hi
    have h : ω ∈ crossingExperiment.live i := hl i (Finset.mem_range.mp hi)
    simp [Experiment.entry, h, constantStake, Stake.fixed, hx i (Finset.mem_range.mp hi)]
  · rw [Finset.prod_const, Finset.card_range]

/-- At the first slot a (true, false) pair drops both products below
one. This branch alone has probability one quarter. -/
theorem crossing_lowers :
    1/4 ≤ memoryLaw.real {ω |
      crossingExperiment.evidence (opticalBet _) (advantage (1/4)) 1 ω < 1 ∧
      crossingExperiment.evidence (braggBet _) change 1 ω < 1} := by
  refine le_trans (show (1 : ℝ)/4 ≤ memoryLaw.real (settingPrefix false 1) by
    rw [prefix_rate, pow_one]) (measureReal_mono ?_)
  intro ω hω
  have hl (i : ℕ) (hi : i < 1) : ω ∈ signal i := by
    rw [show i = 0 by omega]
    exact Set.mem_univ _
  constructor
  · rw [opticalBet, prefix_product hl _ (x := -3/4) (fun i hi => (crossing_scores (hω i hi)).1)]
    norm_num
  · rw [braggBet, prefix_product hl _ (x := -1) (fun i hi => (crossing_scores (hω i hi)).2)]
    norm_num [monitorBet]

/-- Along a run of (true, true), every pair starts a trial and both
products grow at fixed rates, despite the changing local responses. -/
theorem crossing_growth {n : ℕ} {ω : ℕ → Bool × Bool} (hω : ω ∈ settingPrefix true n) :
    (∀ i < n, ω ∈ crossingExperiment.live i) ∧
    crossingExperiment.evidence (opticalBet _) (advantage (1/4)) n ω = (1 + 1/104)^n ∧
    crossingExperiment.evidence (braggBet _) change n ω = (1 + monitorBet)^n := by
  have hl (i : ℕ) (hi : i < n) : ω ∈ signal i := by
    cases i with
    | zero => exact Set.mem_univ _
    | succ j => simp [signal, hω j (by omega)]
  refine ⟨hl, ?_, ?_⟩
  · rw [opticalBet, prefix_product hl _ (x := 1/4) (fun i hi => (crossing_scores (hω i hi)).1)]
    norm_num
  · rw [braggBet, prefix_product hl _ (x := 1) (fun i hi => (crossing_scores (hω i hi)).2),
      mul_one]

set_option exponentiation.threshold 500 in
private theorem after {n : ℕ} (hn : 314 ≤ n) : 20 ≤ (1 + 1/104 : ℝ)^n := by
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) hn)
  norm_num

set_option exponentiation.threshold 500 in
private theorem before {n : ℕ} (hn : n ≤ 313) : (1 + 1/104 : ℝ)^n < 20 := by
  refine lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) hn) ?_
  norm_num

/-- No choice of settings or responses can reach twenty with the optical
stake in fewer than 314 slots. Each live factor is at most 105/104. -/
theorem optical_early {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m} {L : Layout}
    (E : Experiment L F) {n : ℕ} (hn : n < 314) (ω : Ω) :
    E.evidence (opticalBet F) (advantage (1/4)) n ω < 20 := by
  classical
  rw [Experiment.evidence, Herald.evidence_product]
  have hf := E.capture.run.bounded (opticalBet F) (advantage_abs (ℓ := 1/4) (by norm_num))
  refine lt_of_le_of_lt (Finset.prod_le_prod₀ (g := fun _ => 1 + 1/104)
    (fun i _ => hf.nonneg i ω) ?_) ?_
  · intro i _
    simp only [Run.factors, Stake.factor, opticalBet, constantStake, Stake.fixed,
      Function.comp_apply, advantage]
    linarith [(score_mem (E.capture.run.read i ω)).2]
  · rw [Finset.prod_const]
    refine before ?_
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; omega)

/-- The initial string of (true, true) pairs gives a quantitative lower
bound on the probability of both products being above threshold. -/
theorem crossing_lower_bound (n : ℕ) (hn : 314 ≤ n) :
    (1/4 : ℝ)^n ≤ memoryLaw.real {ω |
      20 ≤ crossingExperiment.evidence (opticalBet _) (advantage (1/4)) n ω ∧
      20 ≤ crossingExperiment.evidence (braggBet _) change n ω} := by
  refine (prefix_rate true n).ge.trans (measureReal_mono ?_)
  intro ω hω
  obtain ⟨_, ha, hb⟩ := crossing_growth hω
  constructor
  · rw [ha]
    exact after hn
  · rw [hb]
    exact (after hn).trans (pow_le_pow_left₀ (by norm_num) (by norm_num [monitorBet]) _)

/-- At the earliest possible optical crossing, the Bragg rule can also
be above threshold. Both false alarms thus have positive probability. -/
theorem crossing_positive :
    0 < memoryLaw.real {ω |
      20 ≤ crossingExperiment.evidence (opticalBet _) (advantage (1/4)) 314 ω ∧
      20 ≤ crossingExperiment.evidence (braggBet _) change 314 ω} :=
  lt_of_lt_of_le (pow_pos (by norm_num) _) (crossing_lower_bound 314 le_rfl)

/-- The two individual crossing probabilities are strictly positive
and each is bounded by five per cent under this same local law. -/
theorem crossing_bounds :
    memoryLaw.real {ω | ∃ n, 20 ≤
      crossingExperiment.evidence (opticalBet _) (advantage (1/4)) n ω} ∈ Set.Ioc 0 (1/20) ∧
    memoryLaw.real {ω | ∃ n, 20 ≤
      crossingExperiment.evidence (braggBet _) change n ω} ∈ Set.Ioc 0 (1/20) := by
  have h := crossing_positive
  exact ⟨⟨h.trans_le (measureReal_mono fun ω hω => ⟨314, hω.1⟩),
    crossingExperiment.anytime _ (by norm_num) crossingExperiment_null (by norm_num)⟩,
    ⟨h.trans_le (measureReal_mono fun ω hω => ⟨314, hω.2⟩),
    crossingExperiment.anytime_change _ crossingExperiment_null (by norm_num)⟩⟩

end
end PhyslibBellTests
