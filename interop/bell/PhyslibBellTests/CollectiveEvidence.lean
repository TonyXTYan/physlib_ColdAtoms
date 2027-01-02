/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.HardwareDrift
import PhyslibQuantumMechanics.Nonlocality.DickeWitness

/-!
# Evidence from a uniformly sampled pair of ten spins

Each preparation gives one ordered pair of distinct particles. Choose
both settings independently and uniformly and keep both outcomes.
The conditional record law is an assumption on every trial, given the
past. It can vary with the history.

* `false_alarm` bounds the chance of ever crossing 20 if the aggregated
  moments are particle-local.
* `power` bounds the chance of no crossing by a sufficient trial count
  when the conditional Tura score is at most −1/5.
* `iid_power` specialises this to repeated independent preparations.

The null concerns the ten particles, even though each record has only
two outcomes. Locality between two whole laboratories is insufficient.
-/

namespace PhyslibBellTests.SpinEvidence

open MeasureTheory Filter PhyslibQuantumMechanics CHSH Collective RecordVariation

noncomputable section

/-! ## Sampling a pair without replacement -/

/-- Keep the two settings and outcomes, averaging over the 90 equally
likely ordered distinct pairs. The diagonal tables are never used. -/
def uniformPairs (P : Fin 10 → Fin 10 → Fine.Table) : Fine.Table :=
  fun x y a b => ordered (fun i j => P i j x y a b) / 90

private theorem ordered_add (E G : Fin 10 → Fin 10 → ℝ) :
    ordered (fun i j => E i j + G i j) = ordered E + ordered G := by
  simp only [ordered, Finset.sum_add_distrib]

private theorem ordered_sub (E G : Fin 10 → Fin 10 → ℝ) :
    ordered (fun i j => E i j - G i j) = ordered E - ordered G := by
  simp only [ordered, Finset.sum_sub_distrib]

theorem uniform_valid {P : Fin 10 → Fin 10 → Fine.Table}
    (h : ∀ i j, i ≠ j → Fine.Valid (P i j)) : Fine.Valid (uniformPairs P) := by
  constructor
  · intro x y a b
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
      (h i j (Finset.mem_erase.mp hj).1.symm).1 _ _ _ _
  · intro x y
    have ht : ordered (fun i j => ∑ a, ∑ b, P i j x y a b) =
        ordered (fun _ _ : Fin 10 => 1) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
        (h i j (Finset.mem_erase.mp hj).1.symm).2 x y
    simp only [uniformPairs, Fintype.sum_bool, ← add_div, ← ordered_add] at ht ⊢
    rw [ht, ordered_const]
    norm_num

/-- A preparation with one common pair marginal gives precisely this
marginal after uniform pair sampling. -/
theorem uniform_common {P : Fin 10 → Fin 10 → Fine.Table} {p : Fine.Table}
    (h : ∀ i j, i ≠ j → P i j = p) : uniformPairs P = p := by
  funext x y a b
  have he : ordered (fun i j => P i j x y a b) = ordered (fun _ _ : Fin 10 => p x y a b) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
      exact congrArg (fun q : Fine.Table => q x y a b) (h i j (Finset.mem_erase.mp hj).1.symm)
  rw [uniformPairs, he, ordered_const]
  norm_num

/-- Each particle carries two bits, one for each available setting. -/
def plans (a b : Fin 10 → Bool) (i j : Fin 10) : Fine.Table :=
  Fine.deterministic ((a i, b i), (a j, b j))

theorem plans_valid (a b : Fin 10 → Bool) : Fine.Valid (uniformPairs (plans a b)) :=
  uniform_valid fun _ _ _ => (Fine.deterministic_law _).1

private theorem plans_first (a b : Fin 10 → Bool) :
    10 * firstMean (uniformPairs (plans a b)) = singles a := by
  have h (i j : Fin 10) : firstMean (plans a b i j) = TwoQubit.sign (a i) := by
    cases hi : a i <;> cases hj : a j <;>
      norm_num [firstMean, plans, Fine.deterministic, Fine.answer, hi, hj, TwoQubit.sign]
  have he : 10 * firstMean (uniformPairs (plans a b)) =
      10 * (ordered (fun i j => firstMean (plans a b i j)) / 90) := by
    simp only [firstMean, Fintype.sum_bool, uniformPairs, ← add_div, ← sub_div,
      ← ordered_add, ← ordered_sub]
  rw [he]
  simp [h, ordered_eq, singles, ← Finset.mul_sum]
  ring

private theorem plans_corr (a b : Fin 10 → Bool) (x y : Bool) :
    10 * (10 - 1) * Fine.corr (uniformPairs (plans a b)) x y =
      pairs (if x then b else a) (if y then b else a) := by
  have h (i j : Fin 10) : Fine.corr (plans a b i j) x y =
      TwoQubit.sign ((if x then b else a) i) * TwoQubit.sign ((if y then b else a) j) := by
    simp only [Fine.corr, plans, Fine.deterministic, Fine.answer, ite_apply]
    cases hx : (if x then b i else a i) <;> cases hy : (if y then b j else a j) <;>
      norm_num [TwoQubit.sign]
  have he : Fine.corr (uniformPairs (plans a b)) x y =
      ordered (fun i j => Fine.corr (plans a b i j) x y) / 90 := by
    simp only [Fine.corr, uniformPairs, ← add_div, ← sub_div, ← ordered_add, ← ordered_sub]
  rw [he]
  simp only [h, pairs]
  ring

/-- Every deterministic ten-particle plan realises the aggregated null.
The one- and two-particle sums require different sampling factors. -/
theorem plans_local (a b : Fin 10 → Bool) : TableLocal 10 (uniformPairs (plans a b)) := by
  rw [TableLocal, plans_first, plans_corr, plans_corr, plans_corr]
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance,
    fun _ => 10, fun _ => a, fun _ => b, ?_⟩
  simp

/-! ## Monitoring the Bell expression -/

/-- The 00 cell supplies the one-body term and part of the two-body
term. The 01 cell supplies the entire mixed term. Every trial pays the
same offset. The factors of four undo uniform setting probabilities. -/
def payoff (z : Record) : ℝ :=
  let a := TwoQubit.sign z.2.1
  let b := TwoQubit.sign z.2.2
  let cost := match z.1 with
    | (false, false) => -80 * a + 180 * a * b
    | (false, true) => -360 * a * b
    | (true, false) => 0
    | (true, true) => 180 * a * b
  (-(cost + 20)) / 420

theorem bounded (z : Record) : |payoff z| ≤ 1 := by
  rcases z with ⟨⟨x, y⟩, a, b⟩
  cases x <;> cases y <;> cases a <;> cases b <;> norm_num [payoff, TwoQubit.sign]

/-- Exact relation between the mean per record and the Bell expression.
This uses the full probabilities and needs no symmetry of the pair law. -/
theorem mean_payoff {P : Fine.Table} (hv : Fine.Valid P) :
    mean (law P) payoff = -tableScore 10 P / 420 := by
  have h := mass hv
  simp only [mean, Fintype.sum_prod_type, Fintype.sum_bool, law, payoff, TwoQubit.sign,
    Bool.false_eq_true, ↓reduceIte, tableScore, Collective.score, firstMean, Fine.corr] at h ⊢
  linarith only [h]

/-- Prespecified fraction of current wealth to stake on each trial. -/
def stake : ℝ := 1/4200

/-- Upper bound on the conditional mean reciprocal multiplier. -/
def rate : ℝ := 1 - stake ^ 2

/-- A sufficient count for the stated moment bound. No optimality is claimed. -/
def trials : ℕ := 4200 ^ 2 * 9

theorem stake_mem : stake ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> norm_num [stake]

private theorem rate_pos : 0 < rate := by norm_num [rate, stake]

private theorem envelope (z : Record) :
    (1 + stake * payoff z)⁻¹ ≤ (1 - stake * payoff z) / rate := by
  have hp := (sub_pos.mpr stake_mem.2).trans_le (factor_lower bounded stake_mem.1 z)
  have hs : payoff z ^ 2 ≤ 1 := by nlinarith [abs_le.mp (bounded z)]
  rw [← one_div, div_le_div_iff₀ hp rate_pos, rate]
  nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg stake)]

/-- The reciprocal bound follows from the score margin and the
payoff range, with no further assumption on its distribution. -/
theorem reciprocal {P : Fine.Table} (hv : Fine.Valid P) (hs : tableScore 10 P ≤ -1/5) :
    mean (law P) (fun z => (1 + stake * payoff z)⁻¹) ≤ rate := by
  calc
    _ ≤ ∑ z, law P z * ((1 - stake * payoff z) / rate) := by
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (envelope z)
        (div_nonneg (hv.1 _ _ _ _) (by norm_num))
    _ = (1 - stake * mean (law P) payoff) / rate := by
      simp only [mean, ← mul_div_assoc, ← Finset.sum_div, mul_sub, mul_one,
        Finset.sum_sub_distrib, mass hv, Finset.mul_sum, mul_left_comm (law P _) stake]
    _ ≤ rate := by
      rw [div_le_iff₀ rate_pos, mean_payoff hv]
      unfold rate stake
      linarith

/-- Each block of 4200² trials at least halves the reciprocal bound,
by Bernoulli's inequality. Nine blocks give a factor of at least 512. -/
theorem budget : 20 * rate ^ trials ≤ 1/20 := by
  have h : (2 : ℝ) ≤ (1 + stake ^ 2) ^ (4200 ^ 2 : ℕ) :=
    le_trans (by norm_num [stake])
      (one_add_mul_le_pow (show -2 ≤ stake ^ 2 by norm_num [stake]) (4200 ^ 2))
  have hk : rate ^ (4200 ^ 2 : ℕ) ≤ 1/2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg rate_pos.le _)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by norm_num [rate, stake]) (by norm_num [rate, stake])
  rw [trials, pow_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg rate_pos.le _) hk 9)
    (by norm_num : (0 : ℝ) ≤ 20)).trans (by norm_num)

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m} {μ : Measure Ω}

/-- Constant strategy used for the trial budget. -/
def bet (F : Filtration ℕ m) : Strategy F :=
  constantStake F stake ⟨stake_mem.1, stake_mem.2.le⟩

/-- Given the past, the two fresh settings are uniform and the
complete pair table satisfies the indicated hypothesis. -/
def Conditional (R : Run F) (μ : Measure Ω) (accept : Fine.Table → Prop) : Prop :=
  ∀ i, ∀ᵐ ω ∂μ, ∃ P, Fine.Valid P ∧ accept P ∧
    Hardware.conditional μ (F i) (R.read i) ω = law P

/-- Independent repetitions of one table realise the conditional law. -/
theorem independent {P : Fine.Table} (hv : Fine.Valid P) {accept : Fine.Table → Prop}
    (ha : accept P) :
    Conditional (readStream (measurable_id (α := Record)))
      (Measure.infinitePi (fun _ : ℕ => hv.records)) accept := by
  intro i
  filter_upwards [Hardware.fresh_law hv i] with ω hω
  exact ⟨P, hv, ha, hω⟩

/-- Independent uniform sampling from fixed particle instructions
gives an explicit instance of the conditional null. -/
theorem local_example (a b : Fin 10 → Bool) :
    Conditional (readStream (measurable_id (α := Record)))
      (Measure.infinitePi (fun _ : ℕ => (plans_valid a b).records)) (TableLocal 10) :=
  independent (plans_valid a b) (plans_local a b)

variable [IsProbabilityMeasure μ]

/-- Particle-local conditional moments suffice for a five per cent
false-alarm cap, even with memory and arbitrary repeated inspections. -/
theorem false_alarm (R : Run F) (h : Conditional R μ (TableLocal 10)) :
    μ.real {ω | ∃ i, 20 ≤ R.evidence (bet F) payoff i ω} ≤ 1/20 := by
  refine ville (R.test (bet F) bounded ?_) (capital_zero _)
    (R.bounded (bet F) bounded).capital_nonneg (by norm_num)
  intro i
  filter_upwards [h i, Hardware.expand (μ := μ) (R.measurable i) (F i) payoff] with ω ht he
  obtain ⟨P, hv, hl, hw⟩ := ht
  rw [he, hw, mean_payoff hv, Pi.zero_apply]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (table_local_bound hl)) (by norm_num)

/-- At least 95% power by the sufficient count. The conditional
alternative may change between successive trials. -/
theorem power (R : Run F) (h : Conditional R μ (fun P => tableScore 10 P ≤ -1/5)) :
    μ.real {ω | ∀ i ≤ trials, R.evidence (bet F) payoff i ω < 20} ≤ 1/20 := by
  refine (R.power bounded stake_mem (by norm_num) rate_pos.le ?_ trials).trans budget
  intro i
  filter_upwards [h i, Hardware.expand (μ := μ) (R.measurable i) (F i)
    (fun z => (1 + stake * payoff z)⁻¹)] with ω ht he
  obtain ⟨P, hv, hs, hw⟩ := ht
  rw [hw] at he
  exact he.le.trans (reciprocal hv hs)

/-- A fixed valid pair law repeated independently suffices. -/
theorem iid_power {P : Fine.Table} (hv : Fine.Valid P) (hs : tableScore 10 P ≤ -1/5) :
    (Measure.infinitePi (fun _ : ℕ => hv.records)).real
      {ω | ∀ i ≤ trials, (readStream (measurable_id (α := Record))).evidence
        (bet (past Record)) payoff i ω < 20} ≤ 1/20 :=
  power _ (independent hv hs)

/-- A fresh noisy Dicke preparation with 99% signal on every trial
meets the power guarantee although each pair separately is CHSH-local. -/
theorem dicke_power :
    let hv := Dicke.valid_table ⟨99/100, by norm_num⟩ Dicke.calibrated
    (Measure.infinitePi (fun _ : ℕ => hv.records)).real
      {ω | ∀ i ≤ trials, (readStream (measurable_id (α := Record))).evidence
        (bet (past Record)) payoff i ω < 20} ≤ 1/20 := by
  intro hv
  apply iid_power hv
  rw [Dicke.examples.2.1]
  norm_num

end
end PhyslibBellTests.SpinEvidence
