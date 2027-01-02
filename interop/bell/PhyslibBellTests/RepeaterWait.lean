/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.NetworkReduction

/-!
# Storage and waiting for a repeater herald

In one epoch every link attempts generation until it first succeeds or
runs out of ticks. Store the first success perfectly. Potential attempts
after that success are unused. Once all links are ready, attempt each
required swap once. Reset the apparatus at the epoch boundary.

The finite law makes different links, ticks and swap flags independent.
`probability_eq` sums the weight of the accepted histories. The worked
example uses four links, four ticks and three swaps. The comparison
charges time for all four ticks, with negligible swap and reset times.

The herald precedes both setting choices. Combining this calculation
with the endpoint predictions assumes the same independent link error
laws given the flags, including at different storage times. A swap
success flag must preserve the stated Bell instrument. No independence
across epochs or between flags and errors follows from this calculation.
-/

namespace PhyslibBellTests.RepeaterWait

open PhyslibQuantumMechanics.Network

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The product law of n independent copies of a finite random variable. -/
def iid (n : ℕ) (p : Weights α) : Weights (Fin n → α) where
  mass f := ∏ i, p.mass (f i)
  nonneg f := Finset.prod_nonneg fun _ _ => p.nonneg _
  total := by
    rw [← Fintype.prod_sum (fun _ : Fin n => p.mass)]
    simp [p.total]

/-- Every copy must satisfy the test. -/
theorem all_mean (n : ℕ) (p : Weights α) (ok : α → Prop) [DecidablePred ok] :
    (iid n p).mean (fun f => if ∀ i, ok (f i) then 1 else 0) =
      (p.mean fun a => if ok a then 1 else 0)^n := by
  have h (f : Fin n → α) :
      (if ∀ i, ok (f i) then (1 : ℝ) else 0) = ∏ i, if ok (f i) then 1 else 0 := by
    rw [Fintype.prod_boole]
    congr 1
  simp only [iid, Weights.mean, h, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun x => p.mass x * if ok x then 1 else 0)]
  simp

private theorem both_mean (p : Weights α) (q : Weights β)
    (u : α → Prop) (v : β → Prop) [DecidablePred u] [DecidablePred v] :
    (p.product q).mean (fun z => if u z.1 ∧ v z.2 then 1 else 0) =
      (p.mean fun a => if u a then 1 else 0) * (q.mean fun b => if v b then 1 else 0) := by
  simp only [Weights.mean, Weights.product, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hu : u a <;> by_cases hv : v b <;> simp [hu,hv]

/-- A single independent success flag. -/
def flag (p : Set.Icc (0 : ℝ) 1) : Weights Bool where
  mass b := if b then p.val else 1 - p.val
  nonneg b := by cases b; exact sub_nonneg.mpr p.property.2; exact p.property.1
  total := by simp

/-- At least one success on a link makes it available at the deadline. -/
theorem ready (p : Set.Icc (0 : ℝ) 1) (ticks : ℕ) :
    (iid ticks (flag p)).mean (fun f => if ∃ t, f t = true then 1 else 0) =
      1 - (1 - p.val)^ticks := by
  have h := all_mean ticks (flag p) (fun b => b = false)
  have hf : (flag p).mean (fun b => if b = false then 1 else 0) = 1 - p.val := by
    simp [Weights.mean, flag]
  rw [hf] at h
  rw [← h, eq_sub_iff_add_eq, Weights.mean_add]
  have hc (f : Fin ticks → Bool) :
      (if ∃ t, f t = true then (1 : ℝ) else 0) +
      (if ∀ t, f t = false then 1 else 0) = 1 := by
    by_cases hs : ∃ t, f t = true
    · obtain ⟨t, ht⟩ := hs
      simp [show ∃ t, f t = true from ⟨t, ht⟩,
        show ¬ ∀ t, f t = false from fun hf => by simpa [ht] using hf t]
    · simp [show ∀ t, f t = false by simpa using hs]
  simp_rw [hc, Weights.mean_const]

/-- Probability of all links ready and all swap flags positive. -/
def probability (p q : Set.Icc (0 : ℝ) 1) (links swaps ticks : ℕ) : ℝ :=
  ((iid links (iid ticks (flag p))).product (iid swaps (flag q))).mean fun z =>
    if (∀ i, ∃ t, z.1 i t = true) ∧ (∀ j, z.2 j = true) then 1 else 0

theorem probability_eq (p q : Set.Icc (0 : ℝ) 1) (links swaps ticks : ℕ) :
    probability p q links swaps ticks = (1 - (1 - p.val)^ticks)^links * q.val^swaps := by
  rw [probability, both_mean _ _ (fun f : Fin links → Fin ticks → Bool => ∀ i, ∃ t, f i t = true)
    (fun g : Fin swaps → Bool => ∀ j, g j = true),
    all_mean _ _ (fun f : Fin ticks → Bool => ∃ t, f t = true),
    all_mean _ _ (fun b : Bool => b = true), ready]
  simp [Weights.mean, flag]

/-- Four links with probability 1/2 per tick and three independent
swap flags each with probability 4/5. -/
def success (ticks : ℕ) : ℝ :=
  probability ⟨1/2, by norm_num⟩ ⟨4/5, by norm_num⟩ 4 3 ticks

theorem success_eq (ticks : ℕ) :
    success ticks = (1 - (1/2:ℝ)^ticks)^4 * (4/5)^3 := by
  rw [success, probability_eq]
  norm_num

theorem epoch : success 4 = (15/16)^4 * (4/5)^3 := by rw [success_eq]; norm_num

theorem single : success 1 = (1/2)^4 * (4/5)^3 := by rw [success_eq]; norm_num

/-- Even after charging four ticks, storage more than triples the
expected number of successes per tick in this example. -/
theorem rate_gain : 3 * success 1 < success 4 / 4 := by rw [single, epoch]; norm_num

end
end PhyslibBellTests.RepeaterWait
