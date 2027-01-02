/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.Trial

/-!
# A random herald with two stations using shared memory

The stations draw a fresh uniform setting pair at every slot, including
idle ones. Slot zero always runs. Thereafter Bob's previous bit determines
the next herald, while Alice's previous bit determines both outputs. The
stations use the nominal gates, representing each true output by two tags
and each false output by an empty list.

* `signal_known` places the herald in the history before the new choices.
* `signal_split` gives probability one half to each decision after slot
  zero even given all earlier heralds. Both possible responses occur on live slots.
* `signal_causal` verifies the causal hypotheses under the law conditional
  on each herald. The conditional win ceiling of three quarters is attained.
* `memory_false_alarm` gives the five per cent crossing bound for this
  experiment under any predictable choice of stakes.

The construction assumes shared access to both past bits. No present
setting enters the herald decision. The source of fresh choices used
here is one concrete way to satisfy the conditional setting assumption.
-/

namespace PhyslibBellTests

open PhyslibQuantumMechanics.CHSH MeasureTheory Filter

noncomputable section

/-- Independent pairs of fair settings, one pair per calendar slot. -/
abbrev memoryLaw := Measure.infinitePi (fun _ : ℕ => fairPair)

/-- Both stations repeat Alice's previous setting, starting with false. -/
def memoryRun : Run (past (Bool × Bool)) := ⟨memoryTrial, memoryTrial_known⟩

/-- The initial herald is certain. Subsequent heralds use Bob's previous bit. -/
def signal : ℕ → Set (ℕ → Bool × Bool)
  | 0 => Set.univ
  | n+1 => {ω | (ω n).2 = true}

/-- Each decision is known before either new setting arrives. -/
theorem signal_known (n : ℕ) : MeasurableSet[past (Bool × Bool) n] (signal n) := by
  cases n with
  | zero => exact MeasurableSet.univ
  | succ n =>
    exact measurableSet_eq_fun (past_measurable (α := Bool × Bool) (Nat.lt_succ_self n)).snd
      measurable_const

private theorem pair_rate (n : ℕ) (a : Bool) :
    memoryLaw.real {ω | ω n = (a, true)} = 1 / 4 := by
  change memoryLaw.real ((fun ω => ω n) ⁻¹' {(a, true)}) = _
  rw [Measure.real, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _),
    memoryLaw, Measure.infinitePi_map_eval]
  norm_num [fairPair, Fintype.card_prod]

/-- Before the pair in slot n arrives, the next herald still has probability
one half, even given the entire history of earlier settings. -/
theorem signal_fresh (n : ℕ) :
    memoryLaw[(signal (n+1)).indicator (fun _ => (1 : ℝ)) | past (Bool × Bool) n] =ᵐ[memoryLaw]
      fun _ => 1 / 2 := by
  let f (s : Bool × Bool) : ℝ := if s.2 then 1 else 0
  have hf : (∫ s, f s ∂fairPair) = 1 / 2 := by
    rw [integral_fintype Integrable.of_finite]
    norm_num [Fintype.sum_prod_type, f, fairPair, Measure.real, Fintype.card_prod]
  have he : (signal (n+1)).indicator (fun _ => (1 : ℝ)) = fun ω => f (ω n) := by
    funext ω
    cases h : (ω n).2 <;> simp [signal, f, Set.indicator, h]
  rw [he]
  exact (fresh_mean fairPair n (measurable_of_finite f)).trans (ae_of_all _ fun _ => hf)

/-- Every earlier history event, including earlier herald decisions, splits
equally between live and idle branches the next time. -/
theorem signal_split (n : ℕ) {s : Set (ℕ → Bool × Bool)}
    (hs : MeasurableSet[past (Bool × Bool) n] s) :
    memoryLaw.real (s ∩ signal (n+1)) = memoryLaw.real s / 2 := by
  have hm : MeasurableSet (signal (n+1)) := (past _).le _ _ (signal_known _)
  have hi : Integrable ((signal (n+1)).indicator (fun _ => (1 : ℝ))) memoryLaw :=
    (integrable_const _).indicator hm
  have he := setIntegral_condExp ((past _).le n) hi hs
  rw [integral_congr_ae (ae_restrict_of_ae (signal_fresh n)), setIntegral_indicator hm,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one] at he
  rw [← he]
  ring

/-- After the first slot, the herald fires with probability one half. -/
theorem signal_rate (n : ℕ) : memoryLaw.real (signal (n+1)) = 1 / 2 := by
  simpa using signal_split n MeasurableSet.univ

/-- The complementary idle event is equally likely after slot zero. -/
theorem idle_rate (n : ℕ) : memoryLaw.real (signal (n+1))ᶜ = 1 / 2 := by
  rw [probReal_compl_eq_one_sub ((past _).le _ _ (signal_known _)), signal_rate]
  norm_num

/-- Every slot has positive probability of starting a trial. -/
theorem signal_ne_zero (n : ℕ) : memoryLaw (signal n) ≠ 0 := by
  cases n with
  | zero => simp [signal]
  | succ n =>
    apply (measureReal_ne_zero_iff).mp
    rw [signal_rate]
    norm_num

/-- Both stations firing and both missing each have joint probability
one quarter with a live slot, before conditioning on that herald. -/
theorem signal_response (n : ℕ) (a : Bool) :
    memoryLaw.real {ω | ω ∈ signal (n+1) ∧
      ((encode nominal memoryRun).run.read (n+1) ω).2 = (a, a)} = 1 / 4 := by
  rw [run_encode]
  have he : {ω | ω ∈ signal (n+1) ∧ (memoryRun.read (n+1) ω).2 = (a, a)} =
      {ω | ω n = (a, true)} := by
    ext ω
    simp [signal, memoryRun, memoryTrial, memoryBit, Prod.ext_iff, and_comm]
  rw [he, pair_rate]

/-- Conditional on the herald, these actual tag lists and fresh settings
satisfy the causal model and the full setting floor at each slot. -/
theorem signal_causal (n : ℕ) (hp : memoryLaw (signal n) ≠ 0) :
    (encode nominal memoryRun).CausalAt (ProbabilityTheory.cond memoryLaw (signal n)) (1/4) n :=
  causal_encode _ (Herald.local_restrict (signal_known n) hp
    (memoryRun.measurable n) (memoryTrial_local n))

/-- The bound is sharp given the past even under the conditional law
of the slots on which the herald fires. -/
theorem signal_sharp (n : ℕ) :
    let ν := ProbabilityTheory.cond memoryLaw (signal n)
    ν[score ∘ (encode nominal memoryRun).run.read n | past (Bool × Bool) n] =ᵐ[ν]
      fun _ => 3 / 4 := by
  intro ν
  rw [run_encode]
  exact (Herald.cond_on_signal ((past _).le n) (signal_known n) (signal_ne_zero n)
    (score_integrable (memoryRun.measurable n))).symm.trans
      ((memoryTrial_sharp n).filter_mono ProbabilityTheory.cond_absolutelyContinuous.ae_le)

/-- A complete experiment on the nominal timetable with random heralds,
empty tag lists on misses and a pair of tags per designated click. -/
def memoryExperiment : Experiment nominal (past (Bool × Bool)) :=
  ⟨encode nominal memoryRun, signal, signal_known⟩

/-- The heralded causal hypotheses hold in this explicit experiment. -/
theorem memoryExperiment_null : memoryExperiment.Null memoryLaw (1/4) :=
  signal_causal

/-- Even with repeated inspection and stakes chosen from the full past,
the chance of ever reaching capital twenty is at most five per cent. -/
theorem memory_false_alarm (b : Strategy (past (Bool × Bool))) :
    memoryLaw.real {ω | ∃ n, 20 ≤ memoryExperiment.evidence b (advantage (1/4)) n ω} ≤ 1/20 :=
  memoryExperiment.anytime b (by norm_num) memoryExperiment_null (by norm_num)

end
end PhyslibBellTests
