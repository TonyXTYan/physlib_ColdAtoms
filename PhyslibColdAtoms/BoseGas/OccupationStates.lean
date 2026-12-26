/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finsupp.Basic
import PhyslibColdAtoms.BoseGas.ManyBosons
import PhyslibColdAtoms.BoseGas.TrapCondensation
import PhyslibStatisticalMechanics.Ensembles.MaximumEntropy

/-!
# The sum over states of an ideal Bose gas is a product over its levels

## Overview

A state of an ideal Bose gas is a set of occupation numbers `n : ι →₀ ℕ`, finitely many of them not
zero (`PhyslibColdAtoms.BoseGas.ManyBosons`). There may be infinitely many levels `ι`. With
`xᵢ = (εᵢ - μ)/kT > 0` the exponent `(E - μN)/kT` is `cost x n = ∑ nᵢ xᵢ`, and the state has weight
`e^{-cost x n}`.

The only condition for a finite sum over all states is that the Bose occupations `1/(e^{xᵢ} - 1)` of
the levels add up to a finite number. Everything about one level then follows from the weights
`e^{-k xᵢ}`, `k = 0, 1, 2, …`: these are derived here, not assumed.

## Key results

* `summable_weight` : the sum over states is finite.
* `hasProd_partitionSum` : it is `∏ᵢ (1 + 1/(e^{xᵢ} - 1)) = ∏ᵢ 1/(1 - e^{-xᵢ})`.
* `hasSum_one_level` : the mean of any function of `nᵢ` is its mean with the weights `e^{-k xᵢ}`.
* `levels_independent` : the occupations of different levels are independent.
* `hasSum_mean_cost` : the mean of `∑ nᵢ cᵢ` is `∑ cᵢ/(e^{xᵢ} - 1)`; with `c = 1` this is the number
  of atoms and with `c = ε` the energy.
-/

namespace PhyslibColdAtoms

open Filter Topology Finset PhyslibStatisticalMechanics
open Real (exp)

variable {ι : Type*}

/-- `∑ᵢ nᵢ xᵢ`. -/
noncomputable def cost (x : ι → ℝ) (n : ι →₀ ℕ) : ℝ := n.sum fun i k => (k : ℝ) * x i

theorem cost_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (n : ι →₀ ℕ) : 0 ≤ cost x n :=
  sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hx i)

theorem cost_eq_sum (x : ι → ℝ) {n : ι →₀ ℕ} {s : Finset ι} (h : n.support ⊆ s) :
    cost x n = ∑ i ∈ s, (n i : ℝ) * x i :=
  Finsupp.sum_of_support_subset n h _ fun _ _ => by simp

theorem cost_one (n : ι →₀ ℕ) : cost (fun _ => 1) n = totalNumber n := by
  rw [cost, totalNumber, Finsupp.sum, Finsupp.sum]; push_cast; simp

theorem cost_linear (a b : ℝ) (x y : ι → ℝ) (n : ι →₀ ℕ) :
    cost (fun i => a * x i + b * y i) n = a * cost x n + b * cost y n := by
  simp only [cost, Finsupp.sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-! ## A. Finitely many levels -/

theorem one_add_bose_eq_inv {x : ℝ} (hx : 0 < x) : 1 + bose x = (1 - exp (-x))⁻¹ := by
  have h : 0 < 1 - exp (-x) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  rw [bose_eq]; field_simp; ring

theorem hasSum_levels {κ : Type*} [Fintype κ] {x : κ → ℝ} (hx : ∀ i, 0 < x i) :
    HasSum (fun k : κ → ℕ => exp (-∑ i, (k i : ℝ) * x i)) (∏ i, (1 + bose (x i))) := by
  let e := Fintype.equivFin κ
  have h := hasSum_boltzmann (x := fun j => x (e.symm j)) fun _ => hx _
  have h1 : ∏ j, (1 - exp (-x (e.symm j)))⁻¹ = ∏ i, (1 + bose (x i)) := by
    rw [← e.symm.prod_comp fun i => 1 + bose (x i)]
    exact prod_congr rfl fun j _ => (one_add_bose_eq_inv (hx _)).symm
  rw [h1] at h
  let u : (κ → ℕ) ≃ (Fin (Fintype.card κ) → ℕ) := e.arrowCongr (Equiv.refl ℕ)
  rw [← u.hasSum_iff] at h
  refine hasSum_of_eq h fun k => ?_
  simp only [Function.comp_apply, excitation]
  congr 2
  rw [← e.symm.sum_comp fun i => (k i : ℝ) * x i]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-! ## B. Splitting off finitely many levels -/

section split

variable (s : Finset ι)

/-- A state is the occupation numbers of the levels in `s` together with those of the others. -/
noncomputable def splitLevels : (ι →₀ ℕ) ≃ (s → ℕ) × ({i // i ∉ s} →₀ ℕ) := by
  classical
  refine Equiv.ofBijective (fun n => (fun i => n i, n.subtypeDomain (· ∉ s))) ⟨?_, ?_⟩
  · intro n p h
    simp only [Prod.mk.injEq] at h
    ext i
    by_cases hi : i ∈ s
    · exact congrFun h.1 ⟨i, hi⟩
    · exact DFunLike.congr_fun h.2 ⟨i, hi⟩
  · rintro ⟨k, m⟩
    refine ⟨Finsupp.onFinset (s ∪ m.support.map (Function.Embedding.subtype _))
      (fun i => if h : i ∈ s then k ⟨i, h⟩ else m ⟨i, h⟩) fun i hi => ?_, ?_⟩
    · by_cases h : i ∈ s
      · exact mem_union_left _ h
      · rw [dite_eq_right h] at hi
        exact mem_union_right _ (mem_map.2 ⟨⟨i, h⟩, Finsupp.mem_support_iff.2 hi, rfl⟩)
    · refine Prod.ext (funext fun i => ?_) (Finsupp.ext fun i => ?_)
      · exact dite_eq_left i.2
      · exact dite_eq_right i.2

theorem splitLevels_fst (n : ι →₀ ℕ) (i : s) : (splitLevels s n).1 i = n i := rfl

theorem cost_split (x : ι → ℝ) (n : ι →₀ ℕ) : cost x n =
    ∑ i, ((splitLevels s n).1 i : ℝ) * x i + cost (fun i => x i.1) (splitLevels s n).2 := by
  classical
  have h2 : cost (fun i : {i // i ∉ s} => x i.1) (splitLevels s n).2 =
      ∑ i ∈ n.support with i ∉ s, (n i : ℝ) * x i := by
    change (n.subtypeDomain (· ∉ s)).sum _ = _
    rw [Finsupp.sum, Finsupp.support_subtypeDomain, ← sum_subtype_eq_sum_filter]
    rfl
  have h1 : ∑ i, ((splitLevels s n).1 i : ℝ) * x i =
      ∑ i ∈ n.support with i ∈ s, (n i : ℝ) * x i := by
    simp only [splitLevels_fst]
    rw [sum_coe_sort s fun i => (n i : ℝ) * x i]
    symm
    refine sum_subset (fun i hi => (mem_filter.1 hi).2) fun i hi h => ?_
    have h3 : n i = 0 := by
      by_contra h4
      exact h (mem_filter.2 ⟨Finsupp.mem_support_iff.2 h4, hi⟩)
    simp [h3]
  rw [h1, h2, cost, Finsupp.sum, sum_filter_add_sum_filter_not]

end split

attribute [irreducible] splitLevels

/-! ## C. The sum over all states is finite -/

theorem prod_one_add_bose_le {κ : Type*} [Fintype κ] {x : κ → ℝ} (hx : ∀ i, 0 < x i) :
    ∏ i, (1 + bose (x i)) ≤ exp (∑ i, bose (x i)) := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => by linarith [bose_pos (hx i)]) fun i _ => by
    linarith [Real.add_one_le_exp (bose (x i))]

variable {x : ι → ℝ}

theorem sum_weight_le (hx : ∀ i, 0 < x i) (hb : Summable fun i => bose (x i))
    (F : Finset (ι →₀ ℕ)) : ∑ n ∈ F, exp (-cost x n) ≤ exp (∑' i, bose (x i)) := by
  classical
  set s := F.biUnion Finsupp.support with hs
  have hsub : ∀ n ∈ F, n.support ⊆ s := fun n hn => subset_biUnion_of_mem _ hn
  let r : (ι →₀ ℕ) → (s → ℕ) := fun n i => n i
  have hr : Set.InjOn r F := by
    intro n hn p hp h
    ext i
    by_cases hi : i ∈ s
    · exact congrFun h ⟨i, hi⟩
    · rw [Finsupp.notMem_support_iff.1 fun h1 => hi (hsub n hn h1),
        Finsupp.notMem_support_iff.1 fun h1 => hi (hsub p hp h1)]
  have h1 : ∑ n ∈ F, exp (-cost x n) = ∑ k ∈ F.image r, exp (-∑ i, (k i : ℝ) * x i) := by
    rw [sum_image hr]
    refine sum_congr rfl fun n hn => ?_
    rw [cost_eq_sum x (hsub n hn), ← sum_coe_sort s fun i => (n i : ℝ) * x i]
  have h2 := sum_le_hasSum (F.image r) (fun k _ => (Real.exp_pos _).le)
    (hasSum_levels (x := fun i : s => x i) fun i => hx i)
  refine h1.le.trans (h2.trans ((prod_one_add_bose_le fun i : s => hx i).trans ?_))
  rw [Real.exp_le_exp, sum_coe_sort s fun i => bose (x i)]
  exact hb.sum_le_tsum s fun i _ => (bose_pos (hx i)).le

/-- **The sum over states is finite** as soon as the Bose occupations have a finite sum. -/
theorem summable_weight (hx : ∀ i, 0 < x i) (hb : Summable fun i => bose (x i)) :
    Summable fun n : ι →₀ ℕ => exp (-cost x n) :=
  summable_of_sum_le (fun _ => (Real.exp_pos _).le) (sum_weight_le hx hb)

theorem partitionSum_le (hx : ∀ i, 0 < x i) (hb : Summable fun i => bose (x i)) :
    partitionSum (cost x) ≤ exp (∑' i, bose (x i)) :=
  (summable_weight hx hb).tsum_le_of_sum_le (sum_weight_le hx hb)

theorem one_le_partitionSum (hx : ∀ i, 0 < x i) (hb : Summable fun i => bose (x i)) :
    1 ≤ partitionSum (cost x) := by
  have h := (summable_weight hx hb).le_tsum 0 fun _ _ => (Real.exp_pos _).le
  have e : exp (-cost x 0) = 1 := by simp [cost]
  rw [e] at h
  exact h

/-! ## D. Averages over some of the levels -/

/-- **Averages over the levels in `s`** separate from the sum over the others. -/
theorem hasSum_split (hx : ∀ i, 0 < x i) (hb : Summable fun i => bose (x i)) (s : Finset ι)
    {G : (s → ℕ) → ℝ} {a : ℝ} (hG : HasSum (fun k => G k * exp (-∑ i, (k i : ℝ) * x i)) a) :
    HasSum (fun n : ι →₀ ℕ => G (fun i => n i) * exp (-cost x n))
      (a * partitionSum (cost fun i : {i // i ∉ s} => x i.1)) := by
  have h2 := summable_weight (x := fun i : {i // i ∉ s} => x i.1) (fun i => hx i.1)
    (hb.comp_injective Subtype.val_injective)
  have h3 : HasSum (fun m => exp (-cost (fun i : {i // i ∉ s} => x i.1) m))
      (partitionSum (cost fun i : {i // i ∉ s} => x i.1)) := h2.hasSum
  let F : (s → ℕ) × ({i // i ∉ s} →₀ ℕ) → ℝ := fun p =>
    G p.1 * exp (-∑ i, (p.1 i : ℝ) * x i) * exp (-cost (fun i : {i // i ∉ s} => x i.1) p.2)
  have hs : Summable F := summable_mul_of_summable_norm
    (f := fun k : s → ℕ => G k * exp (-∑ i, (k i : ℝ) * x i))
    (g := fun m => exp (-cost (fun i : {i // i ∉ s} => x i.1) m)) hG.summable.norm h2.norm
  have h : HasSum F (a * partitionSum (cost fun i : {i // i ∉ s} => x i.1)) :=
    HasSum.mul (f := fun k : s → ℕ => G k * exp (-∑ i, (k i : ℝ) * x i))
      (g := fun m => exp (-cost (fun i : {i // i ∉ s} => x i.1) m)) hG h3 hs
  have h4 : HasSum (F ∘ splitLevels s) (a * partitionSum (cost fun i : {i // i ∉ s} => x i.1)) :=
    (Equiv.hasSum_iff (splitLevels s)).2 h
  refine hasSum_of_eq h4 fun n => ?_
  have e : (splitLevels s n).1 = fun i : s => n i := funext fun i => splitLevels_fst s n i
  have e1 : (F ∘ splitLevels s) n = G (splitLevels s n).1 *
      exp (-∑ i, ((splitLevels s n).1 i : ℝ) * x i) *
        exp (-cost (fun i : {i // i ∉ s} => x i.1) (splitLevels s n).2) := rfl
  rw [e1, cost_split s x n, neg_add, Real.exp_add, ← mul_assoc, e]

theorem partitionSum_split (hx : ∀ i, 0 < x i) (hb : Summable fun i => bose (x i)) (s : Finset ι) :
    partitionSum (cost x) =
      (∏ i ∈ s, (1 + bose (x i))) * partitionSum (cost fun i : {i // i ∉ s} => x i.1) := by
  have h1 : HasSum (fun k : s → ℕ => (1 : ℝ) * exp (-∑ i, (k i : ℝ) * x i))
      (∏ i : s, (1 + bose (x i))) :=
    hasSum_of_eq (hasSum_levels (x := fun i : s => x i) fun i => hx i) fun _ => one_mul _
  have h := (hasSum_split hx hb s (G := fun _ => 1) h1).tsum_eq
  simp only [one_mul] at h
  rw [partitionSum, h, prod_coe_sort s fun i => 1 + bose (x i)]

/-- **The sum over states is a product over levels**, `∏ᵢ (1 + 1/(e^{xᵢ} - 1)) = ∏ᵢ 1/(1 - e^{-xᵢ})`,
also for infinitely many levels. -/
theorem hasProd_partitionSum (hx : ∀ i, 0 < x i) (hb : Summable fun i => bose (x i)) :
    HasProd (fun i => 1 + bose (x i)) (partitionSum (cost x)) := by
  have h0 := tendsto_tsum_compl_atTop_zero fun i => bose (x i)
  have hbs : ∀ s : Finset ι, Summable fun i : {i // i ∉ s} => bose (x i.1) := fun s =>
    hb.comp_injective Subtype.val_injective
  have h1 : Tendsto (fun s : Finset ι => partitionSum (cost fun i : {i // i ∉ s} => x i.1)) atTop
      (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp h0
    rw [Real.exp_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun s => one_le_partitionSum (fun i => hx i.1) (hbs s))
      fun s => partitionSum_le (fun i => hx i.1) (hbs s)
  have h2 : Tendsto (fun s : Finset ι => partitionSum (cost x) /
      partitionSum (cost fun i : {i // i ∉ s} => x i.1)) atTop (𝓝 (partitionSum (cost x))) := by
    have h := (tendsto_const_nhds (x := partitionSum (cost x))).div h1 one_ne_zero
    rw [div_one] at h
    exact h
  have h3 : Tendsto (fun s : Finset ι => ∏ i ∈ s, (1 + bose (x i))) atTop
      (𝓝 (partitionSum (cost x))) := by
    refine h2.congr fun s => ?_
    have h4 := one_le_partitionSum (x := fun i : {i // i ∉ s} => x i.1) (fun i => hx i.1) (hbs s)
    rw [partitionSum_split hx hb s, mul_div_assoc, div_self (by linarith), mul_one]
  simpa [HasProd] using h3

/-- Averages with the normalised weights, over the levels in `s`. -/
theorem hasSum_gibbs_split (hx : ∀ i, 0 < x i) (hb : Summable fun i => bose (x i)) (s : Finset ι)
    {G : (s → ℕ) → ℝ} {a : ℝ} (hG : HasSum (fun k => G k * exp (-∑ i, (k i : ℝ) * x i)) a) :
    HasSum (fun n : ι →₀ ℕ => gibbs (cost x) n * G (fun i => n i))
      (a / ∏ i ∈ s, (1 + bose (x i))) := by
  have h := (hasSum_split hx hb s hG).div_const (partitionSum (cost x))
  have h4 := one_le_partitionSum (x := fun i : {i // i ∉ s} => x i.1) (fun i => hx i.1)
    (hb.comp_injective Subtype.val_injective)
  have h5 : a * partitionSum (cost fun i : {i // i ∉ s} => x i.1) / partitionSum (cost x) =
      a / ∏ i ∈ s, (1 + bose (x i)) := by
    rw [partitionSum_split hx hb s]
    exact mul_div_mul_right _ _ (by linarith)
  rw [h5] at h
  refine hasSum_of_eq h fun n => ?_
  rw [gibbs]; ring

/-- **The occupations of different levels are independent**, and level `i` holds `k` atoms with
probability `(1 - e^{-xᵢ}) e^{-k xᵢ}`. -/
theorem levels_independent (hx : ∀ i, 0 < x i) (hb : Summable fun i => bose (x i)) (s : Finset ι)
    (k : ι → ℕ) [DecidablePred fun n : ι →₀ ℕ => ∀ i ∈ s, n i = k i] :
    ∑' n : ι →₀ ℕ, (if ∀ i ∈ s, n i = k i then gibbs (cost x) n else 0) =
      ∏ i ∈ s, (1 - exp (-x i)) * exp (-(k i * x i)) := by
  classical
  have hG : HasSum (fun p : s → ℕ => (if p = fun i : s => k i then (1 : ℝ) else 0) *
      exp (-∑ i, (p i : ℝ) * x i)) (exp (-∑ i : s, (k i : ℝ) * x i)) := by
    refine hasSum_of_eq (hasSum_ite_eq (fun i : s => k i)
      (exp (-∑ i : s, (k i : ℝ) * x i))) fun p => ?_
    split_ifs with h
    · rw [h, one_mul]
    · rw [zero_mul]
  have h := (hasSum_gibbs_split hx hb s hG).tsum_eq
  have e : ∀ n : ι →₀ ℕ, (if ∀ i ∈ s, n i = k i then gibbs (cost x) n else 0) =
      gibbs (cost x) n * if (fun i : s => n i) = fun i : s => k i then (1 : ℝ) else 0 := fun n => by
    have h1 : (∀ i ∈ s, n i = k i) ↔ (fun i : s => n i) = fun i : s => k i :=
      ⟨fun h => funext fun i => h i i.2, fun h i hi => congrFun h ⟨i, hi⟩⟩
    by_cases h2 : ∀ i ∈ s, n i = k i
    · rw [ite_eq_left h2, ite_eq_left (h1.1 h2), mul_one]
    · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (h1.2 h3), mul_zero]
  simp only [e, h]
  rw [sum_coe_sort s fun i => (k i : ℝ) * x i, ← sum_neg_distrib, Real.exp_sum, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [one_add_bose_eq_inv (hx i), div_inv_eq_mul, mul_comm]

/-- **One level.** The mean of any function of the number of atoms in level `i` is its mean with the
weights `e^{-k xᵢ}`, `k = 0, 1, 2, …`. -/
theorem hasSum_one_level (hx : ∀ i, 0 < x i) (hb : Summable fun i => bose (x i)) (i : ι)
    {G : ℕ → ℝ} (hG : Summable fun k : ℕ => G k * exp (-(k * x i))) :
    HasSum (fun n : ι →₀ ℕ => gibbs (cost x) n * G (n i))
      ((∑' k : ℕ, G k * exp (-(k * x i))) / ∑' k : ℕ, exp (-(k * x i))) := by
  let u : (({i} : Finset ι) → ℕ) ≃ ℕ :=
    { toFun := fun k => k ⟨i, mem_singleton_self i⟩
      invFun := fun a _ => a
      left_inv := fun k => funext fun ⟨j, hj⟩ => by
        obtain rfl := mem_singleton.1 hj
        rfl
      right_inv := fun _ => rfl }
  have h1 := hG.hasSum
  rw [← u.hasSum_iff] at h1
  have h2 : HasSum (fun k : (({i} : Finset ι) → ℕ) => G (k ⟨i, mem_singleton_self i⟩) *
      exp (-∑ j, (k j : ℝ) * x j)) (∑' k : ℕ, G k * exp (-(k * x i))) := by
    refine hasSum_of_eq h1 fun k => ?_
    have h3 : ∑ j : ({i} : Finset ι), (k j : ℝ) * x j =
        (k ⟨i, mem_singleton_self i⟩ : ℝ) * x i := by
      have h4 : ∀ j : ({i} : Finset ι), (k j : ℝ) * x j =
          (fun j' : ι => (k ⟨i, mem_singleton_self i⟩ : ℝ) * x j') j := by
        rintro ⟨j, hj⟩
        obtain rfl := mem_singleton.1 hj
        rfl
      rw [sum_congr rfl fun j _ => h4 j, sum_coe_sort ({i} : Finset ι)
        fun j' : ι => (k ⟨i, mem_singleton_self i⟩ : ℝ) * x j', sum_singleton]
    rw [h3]; rfl
  have h := hasSum_gibbs_split hx hb {i} (G := fun k => G (k ⟨i, mem_singleton_self i⟩)) h2
  rwa [prod_singleton, ← (hasSum_weight (hx i)).tsum_eq] at h

theorem summable_mul_weight {y : ℝ} (hy : 0 < y) :
    Summable fun k : ℕ => (k : ℝ) * exp (-(k * y)) := by
  have hq : ‖exp (-y)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (by linarith)
  refine (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable.congr fun k => ?_
  rw [← Real.exp_nat_mul]; ring_nf

/-- **Bose occupation**, from the sum over all states of the gas: `⟨nᵢ⟩ = 1/(e^{xᵢ} - 1)`. -/
theorem hasSum_mean_occupation (hx : ∀ i, 0 < x i) (hb : Summable fun i => bose (x i)) (i : ι) :
    HasSum (fun n : ι →₀ ℕ => gibbs (cost x) n * (n i : ℝ)) (bose (x i)) := by
  have h := hasSum_one_level hx hb i (G := fun k => (k : ℝ)) (summable_mul_weight (hx i))
  rwa [mean_occupation (hx i)] at h

/-- **Mean of `∑ᵢ nᵢ cᵢ`** for `c ≥ 0`: the sum of `cᵢ/(e^{xᵢ} - 1)` over all levels. -/
theorem hasSum_mean_cost (hx : ∀ i, 0 < x i) (hb : Summable fun i => bose (x i)) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hcb : Summable fun i => c i * bose (x i)) :
    HasSum (fun n : ι →₀ ℕ => gibbs (cost x) n * cost c n) (∑' i, c i * bose (x i)) := by
  have hZ := summable_weight hx hb
  let f : ι × (ι →₀ ℕ) → ℝ := fun p => gibbs (cost x) p.2 * ((p.2 p.1 : ℝ) * c p.1)
  have hf0 : 0 ≤ f := fun p => mul_nonneg (gibbs_pos hZ p.2).le
    (mul_nonneg (Nat.cast_nonneg _) (hc _))
  have h1 : ∀ i, HasSum (fun n => f (i, n)) (c i * bose (x i)) := fun i =>
    hasSum_of_eq ((hasSum_mean_occupation hx hb i).mul_left (c i)) fun n => by
      simp only [f]; ring
  have hs : Summable f := (summable_prod_of_nonneg hf0).2
    ⟨fun i => (h1 i).summable, hcb.congr fun i => (h1 i).tsum_eq.symm⟩
  have h2 : ∑' p, f p = ∑' i, c i * bose (x i) := (hs.hasSum.prod_fiberwise h1).tsum_eq.symm
  have h3 := hs.hasSum
  rw [h2, ← (Equiv.prodComm (ι →₀ ℕ) ι).hasSum_iff] at h3
  refine h3.prod_fiberwise fun n => ?_
  have h4 : cost c n = ∑ i ∈ n.support, (n i : ℝ) * c i := rfl
  rw [h4, mul_sum]
  refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
  simp [f, Finsupp.notMem_support_iff.1 hi]

end PhyslibColdAtoms
