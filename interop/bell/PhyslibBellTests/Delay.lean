/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.Active

/-!
# A random delay between accepted trials

Divide the nominal schedule into pairs of consecutive slots. Before each
pair, toss a fresh fair coin to choose the first or second slot for the
herald. That slot receives the next independent source draw. The other
contains a fixed placeholder, excluded from the register.

* `one_of_two` and `live_rate` give the timing rule and its probabilities.
* `count_pairs` gives K live records in the first 2K calendar slots.
* `calendar_miss` equates the no-crossing events on these two clocks.
* `repeats` realises the product law for any probability measure on inputs
  and any measurable readout, including records with two misses.

The filtration reveals coins before their pairs and records after their
slots. These delay and independence assumptions describe this example
alone. The general power transfer only needs the joint law of the active
stream, the readout and eventual arrival of enough heralds.
-/

namespace PhyslibBellTests.Delay

open MeasureTheory PhyslibQuantumMechanics.CHSH

noncomputable section

/-- The delay coin chooses between the two slots with equal probability. -/
def coin : Measure Bool := Measure.uniformOfFinset Finset.univ

/-- The two alternatives have total probability one. -/
instance coin_probability : IsProbabilityMeasure coin where
  measure_univ := by
    norm_num [coin, Measure.uniformOfFinset_apply]
    exact ENNReal.div_self (by norm_num) (by norm_num)

variable {α : Type*} [MeasurableSpace α] {g : α → Record}

/-- Independent streams of timing coins and source draws. -/
abbrev law (ν : Measure α) [IsProbabilityMeasure ν] :=
  (Measure.infinitePi (fun _ : ℕ => coin)).prod (Measure.infinitePi (fun _ : ℕ => ν))

/-- A false coin chooses the first slot, a true coin the second. -/
def live (i : ℕ) : Set ((ℕ → Bool) × (ℕ → α)) :=
  {ω | ω.1 (i/2) = decide (i%2 = 1)}

/-- Every slot has probability one half of carrying the herald. -/
theorem live_rate (ν : Measure α) [IsProbabilityMeasure ν] (i : ℕ) :
    (law ν).real (live i) = 1/2 := by
  change (law ν).real (Prod.fst ⁻¹' ((fun w => w (i/2)) ⁻¹' {decide (i%2 = 1)})) = _
  rw [Measure.real, ← Measure.map_apply measurable_fst
    ((measurable_pi_apply _) (measurableSet_singleton _)), law, Measure.map_fst_prod,
    measure_univ, one_smul, ← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
    Measure.infinitePi_map_eval]
  norm_num [coin, show i%2 = 1 ∨ i%2 = 0 by omega]

section
omit [MeasurableSpace α]

/-- Exactly one slot in every consecutive pair is live, on every path. -/
theorem one_of_two (k : ℕ) (ω : (ℕ → Bool) × (ℕ → α)) :
    ω ∈ live (2*k + 1) ↔ ω ∉ live (2*k) := by
  have hd : (2*k+1)/2 = k := by omega
  have hm : (2*k+1)%2 = 1 := by omega
  simp [live, hd, hm]

/-- There are as many idle slots as live ones in each complete set of pairs. -/
theorem count_pairs (k : ℕ) (ω : (ℕ → Bool) × (ℕ → α)) :
    Herald.count live (2*k) ω = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show 2*k + 2 = 2*k + 1 + 1 by omega]
    by_cases h : ω ∈ live (2*k)
    · have hh := mt (one_of_two k ω).mp (not_not.mpr h)
      rw [Herald.count_idle _ hh, Herald.count_active _ h, ih]
    · rw [Herald.count_active _ ((one_of_two k ω).mpr h), Herald.count_idle _ h, ih]

private theorem live_index {i : ℕ} {ω : (ℕ → Bool) × (ℕ → α)} (h : ω ∈ live i) :
    Herald.count live i ω = i/2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [count_pairs]
    omega
  · rw [Herald.count_idle _ ((one_of_two k ω).mp h), count_pairs]
    omega

end

private def read (g : α → Record) (i : ℕ) (ω : (ℕ → Bool) × (ℕ → α)) : Record :=
  if ω.1 (i/2) = decide (i%2 = 1) then g (ω.2 (i/2)) else ((false,false),false,false)

private theorem read_measurable (hg : Measurable g) (i : ℕ) : Measurable (read g i) :=
  Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst)
    measurable_const) (hg.comp ((measurable_pi_apply _).comp measurable_snd)) measurable_const

/-- Coins through the current pair and records strictly before the current slot. -/
def history (hg : Measurable g) :
    Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → Bool) × (ℕ → α))) where
  seq n := (⨆ i ≤ n, MeasurableSpace.comap (fun ω => ω.1 (i/2)) inferInstance) ⊔
    (⨆ i < n, MeasurableSpace.comap (read g i) inferInstance)
  mono' _ _ h := sup_le_sup
    (iSup₂_le fun i hi => le_iSup₂_of_le i (hi.trans h) le_rfl)
    (iSup₂_le fun i hi => le_iSup₂_of_le i (hi.trans_le h) le_rfl)
  le' _ := sup_le
    (iSup₂_le fun i _ => ((measurable_pi_apply (i/2)).comp measurable_fst).comap_le)
    (iSup₂_le fun i _ => (read_measurable hg i).comap_le)

/-- The physical experiment on the nominal layout, using the registered
record in the chosen slot and a fixed dummy in the other. -/
def experiment (hg : Measurable g) : Experiment nominal (history hg) where
  capture := encode nominal ⟨read g, fun i => (comap_measurable _).mono
    (le_sup_of_le_right (le_iSup₂_of_le i (Nat.lt_succ_self i) le_rfl)) le_rfl⟩
  live := live
  known i := measurableSet_eq_fun ((comap_measurable _).mono
    (le_sup_of_le_left (le_iSup₂_of_le i le_rfl le_rfl)) le_rfl) measurable_const

private theorem read_active (hg : Measurable g) (ω : (ℕ → Bool) × (ℕ → α)) (i : ℕ)
    (h : ω ∈ live i) :
    (experiment hg).capture.run.read i ω = g (ω.2 (Herald.count live i ω)) := by
  simp only [experiment, run_encode, live_index h]
  exact ite_eq_left h

/-- Every live slot reads exactly the next independent input. The count
K has been reached by time 2K, with no exceptional paths. -/
def repeats (ν : Measure α) [IsProbabilityMeasure ν] (hg : Measurable g) (K : ℕ) :
    (experiment hg).Repeats (law ν) g ν K where
  stream := Prod.snd
  measurable := measurable_snd
  law := Measure.snd_prod
  read := ae_of_all _ (read_active hg)
  reaches := ae_of_all _ fun ω => ⟨2*K, (count_pairs K ω).ge⟩

/-- With a fixed stake, no crossing through the first 2K calendar slots
is exactly no crossing through K live records in this schedule. -/
theorem calendar_miss (hg : Measurable g) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (X : Record → ℝ) (c : ℝ) (K : ℕ) :
    {ω | ∀ n ≤ 2*K, (experiment hg).evidence (constantStake (history hg) b hb) X n ω < c} =
      (experiment hg).miss (constantStake (history hg) b hb) X c K := by
  ext ω
  have hm : Monotone (fun i => Herald.count live i ω) := by
    refine monotone_nat_of_le_succ fun i => ?_
    rw [Herald.count]
    exact Nat.le_add_right _ _
  have he (i : ℕ) :
      (experiment hg).evidence (constantStake (history hg) b hb) X i ω =
        (readStream hg).evidence (constantStake (past α) b hb) X (Herald.count live i ω) ω.2 :=
    Herald.evidence_count (experiment hg).capture.run live (experiment hg).known hg X hb
      (read_active hg ω) i
  constructor
  · intro h i hi
    obtain ⟨j, hj, hji⟩ := Herald.count_hit live (hi.trans (count_pairs K ω).ge)
    have h₁ := h j hj
    rw [he j, hji] at h₁
    rw [he i]
    exact h₁
  · intro h i hi
    exact h i ((hm hi).trans (count_pairs K ω).le)

end
end PhyslibBellTests.Delay
