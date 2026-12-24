/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Pair collisions of numbered atoms that depend on who is already there

## Overview

A particle simulation numbers its atoms and gives each a place in phase space, here a cell
`t : T`. Two atoms collide and arrive in new cells. For bosons the arrival in a cell that already
holds `n` atoms is `1 + n` times as likely. This file finds the equilibrium of all such rules at
once: atoms arrive in a cell that holds `n` others with a factor `r n`, any function of `n`.

A collision takes atoms `i`, `j` from cells `t₁, t₂` to `t₃, t₄` with the rate
`k t₁ t₂ t₃ t₄ · r(n₃) r(n₄)`, where `n₃`, `n₄` count the **other** atoms, and `k` is the same for
the reverse collision. If `t₃ = t₄` the second atom also counts the first.

## Key results

* `weight` : `∏ₜ r(0) r(1) ⋯ r(nₜ - 1) · ∏ⱼ x(tⱼ)`, for a configuration of the numbered atoms.
* `weight_mul_pairRate` : **detailed balance**, exact for every number of atoms, if
  `x t₁ · x t₂ = x t₃ · x t₄` whenever `k ≠ 0`. With `x t = e^{-(E t - μ)/k_BT}` this is
  conservation of energy (`weight_mul_pairRate_boltzmann`).
* `sum_weight_bose` : for `r n = 1 + n` the occupation numbers `n` have the weight
  `N! ∏ₜ x(t)^{nₜ}`, the Bose gas; for `r n = 1` it is `N! ∏ₜ x(t)^{nₜ}/nₜ!`, numbered atoms without
  statistics (`sum_weight_classical`).

Cells are discrete here: a rule that looks for partners in cells of finite size is modelled as it
stands, and nothing is said about the limit of small cells.
-/

namespace PhyslibColdAtoms.Simulation

open Finset Function
open scoped Nat

variable {A T : Type*} [Fintype A] [DecidableEq A] [DecidableEq T]

/-- Atoms of the configuration `a` in the cell `t`, leaving out those in `s`. -/
def others (a : A → T) (s : Finset A) (t : T) : ℕ := #{m ∈ sᶜ | a m = t}

/-- Atoms in the cell `t`. -/
def occ (a : A → T) (t : T) : ℕ := #{m | a m = t}

/-- `r 0 · r 1 ⋯ r (n - 1)`: the factors met by `n` atoms that arrive one after the other. -/
def arrivals (r : ℕ → ℝ) (n : ℕ) : ℝ := ∏ l ∈ range n, r l

theorem arrivals_succ (r : ℕ → ℝ) (n : ℕ) : arrivals r (n + 1) = arrivals r n * r n :=
  prod_range_succ r n

/-- Factor of two atoms that arrive in `t₁` and `t₂`, where `n` atoms are already. -/
def pairFactor (r : ℕ → ℝ) (n : T → ℕ) (t₁ t₂ : T) : ℝ :=
  r (n t₁) * r (n t₂ + if t₁ = t₂ then 1 else 0)

omit [DecidableEq A] in
/-- Occupation numbers with the atoms `i ≠ j` put in last. -/
theorem occ_eq [DecidableEq A] (a : A → T) {i j : A} (hij : i ≠ j) (t : T) :
    occ a t = others a {i, j} t + (if a i = t then 1 else 0) + if a j = t then 1 else 0 := by
  have h : (univ : Finset A) = insert i (insert j ({i, j} : Finset A)ᶜ) := by
    ext m; simp only [mem_univ, mem_insert, mem_compl, mem_singleton, true_iff]; tauto
  have hj : j ∉ ({i, j} : Finset A)ᶜ := by simp
  have hi : i ∉ insert j ({i, j} : Finset A)ᶜ := by simp [hij]
  rw [occ, others, card_filter, h, sum_insert hi, sum_insert hj, card_filter]
  ring

theorem others_congr {a a' : A → T} {s : Finset A} (h : ∀ m ∉ s, a' m = a m) (t : T) :
    others a' s t = others a s t := by
  unfold others
  congr 1
  refine filter_congr fun m hm => ?_
  rw [h m (mem_compl.1 hm)]

variable [Fintype T]

/-- Weight of a configuration of the numbered atoms. -/
def weight (r : ℕ → ℝ) (x : T → ℝ) (a : A → T) : ℝ :=
  (∏ t, arrivals r (occ a t)) * ∏ m, x (a m)

/-- The weight with the last two atoms split off. -/
theorem weight_eq (r : ℕ → ℝ) (x : T → ℝ) (a : A → T) {i j : A} (hij : i ≠ j) :
    weight r x a = (∏ t, arrivals r (others a {i, j} t)) * (∏ m ∈ ({i, j} : Finset A)ᶜ, x (a m)) *
      (x (a i) * x (a j)) * pairFactor r (others a {i, j}) (a i) (a j) := by
  have h1 : ∏ m, x (a m) = (∏ m ∈ ({i, j} : Finset A)ᶜ, x (a m)) * (x (a i) * x (a j)) := by
    rw [← prod_compl_mul_prod ({i, j} : Finset A), prod_pair hij]
  have h2 : ∏ t, arrivals r (occ a t) =
      (∏ t, arrivals r (others a {i, j} t)) * pairFactor r (others a {i, j}) (a i) (a j) := by
    set n := others a {i, j} with hn
    have h3 : ∀ t, arrivals r (occ a t) = arrivals r (n t) *
        ((if a i = t then r (n t) else 1) *
          if a j = t then r (n t + if a i = a j then 1 else 0) else 1) := by
      intro t
      rw [occ_eq a hij t, ← hn]
      by_cases hi : a i = t <;> by_cases hj : a j = t
      · have : a i = a j := hi.trans hj.symm
        simp only [hi, hj, if_true, arrivals_succ, if_pos (hi.trans hj.symm)]; ring
      · simp [hi, hj, arrivals_succ]
      · have : a i ≠ a j := fun h => hi (h.trans hj)
        have h' : ¬ a i = t := hi
        simp [h', hj, arrivals_succ, this]
      · simp [hi, hj]
    simp_rw [h3]
    rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq, prod_ite_eq]
    simp [pairFactor]
  rw [weight, h1, h2]; ring

/-- Rate of the collision of atoms `i` and `j` that takes the configuration `a` to `a'`. All other
atoms stay; `k t₁ t₂ t₃ t₄` is the rate for empty cells. -/
noncomputable def pairRate (r : ℕ → ℝ) (k : T → T → T → T → ℝ) (i j : A) (a a' : A → T) : ℝ :=
  open Classical in
  if ∀ m ∉ ({i, j} : Finset A), a' m = a m then
    k (a i) (a j) (a' i) (a' j) * pairFactor r (others a {i, j}) (a' i) (a' j) else 0

/-- **Detailed balance of pair collisions**, for any arrival factor `r`. The rate `k` for empty
cells is the same in both directions, and `x t₁ x t₂ = x t₃ x t₄` for every collision that
happens. Collisions that a rule leaves out are allowed (`k = 0`), if it leaves out the reverse as
well. -/
theorem weight_mul_pairRate (r : ℕ → ℝ) {x : T → ℝ} {k : T → T → T → T → ℝ}
    (hk : ∀ t₁ t₂ t₃ t₄, k t₁ t₂ t₃ t₄ = k t₃ t₄ t₁ t₂)
    (hx : ∀ t₁ t₂ t₃ t₄, k t₁ t₂ t₃ t₄ ≠ 0 → x t₁ * x t₂ = x t₃ * x t₄)
    {i j : A} (hij : i ≠ j) (a a' : A → T) :
    weight r x a * pairRate r k i j a a' = weight r x a' * pairRate r k i j a' a := by
  classical
  unfold pairRate
  by_cases h : ∀ m ∉ ({i, j} : Finset A), a' m = a m
  · have h' : ∀ m ∉ ({i, j} : Finset A), a m = a' m := fun m hm => (h m hm).symm
    have ho : others a' {i, j} = others a {i, j} := funext (others_congr h)
    have hp : ∏ m ∈ ({i, j} : Finset A)ᶜ, x (a' m) = ∏ m ∈ ({i, j} : Finset A)ᶜ, x (a m) :=
      prod_congr rfl fun m hm => by rw [h m (mem_compl.1 hm)]
    rw [if_pos h, if_pos h', weight_eq r x a hij, weight_eq r x a' hij, ho, hp,
      hk (a' i) (a' j) (a i) (a j)]
    by_cases h0 : k (a i) (a j) (a' i) (a' j) = 0
    · rw [h0]; ring
    · rw [hx _ _ _ _ h0]; ring
  · have h' : ¬ ∀ m ∉ ({i, j} : Finset A), a m = a' m := fun h2 => h fun m hm => (h2 m hm).symm
    rw [if_neg h, if_neg h', mul_zero, mul_zero]

/-- All pairs together: the total rate from `a` to `a'` is in balance. -/
theorem weight_mul_sum_pairRate (r : ℕ → ℝ) {x : T → ℝ} {k : T → T → T → T → ℝ}
    (hk : ∀ t₁ t₂ t₃ t₄, k t₁ t₂ t₃ t₄ = k t₃ t₄ t₁ t₂)
    (hx : ∀ t₁ t₂ t₃ t₄, k t₁ t₂ t₃ t₄ ≠ 0 → x t₁ * x t₂ = x t₃ * x t₄) (a a' : A → T) :
    weight r x a * ∑ p ∈ (univ : Finset (A × A)) with p.1 ≠ p.2, pairRate r k p.1 p.2 a a' =
      weight r x a' * ∑ p ∈ (univ : Finset (A × A)) with p.1 ≠ p.2, pairRate r k p.1 p.2 a' a := by
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun p hp => weight_mul_pairRate r hk hx (mem_filter.1 hp).2 a a'

/-- **Collisions that conserve energy** keep the weights with `x t = e^{-(E t - μ)/k_BT}`, at every
temperature and chemical potential (`β = 1/k_BT`). -/
theorem weight_mul_pairRate_boltzmann (r : ℕ → ℝ) {E : T → ℝ} (β μ : ℝ) {k : T → T → T → T → ℝ}
    (hk : ∀ t₁ t₂ t₃ t₄, k t₁ t₂ t₃ t₄ = k t₃ t₄ t₁ t₂)
    (hE : ∀ t₁ t₂ t₃ t₄, k t₁ t₂ t₃ t₄ ≠ 0 → E t₁ + E t₂ = E t₃ + E t₄)
    {i j : A} (hij : i ≠ j) (a a' : A → T) :
    weight r (fun t => Real.exp (-(β * (E t - μ)))) a * pairRate r k i j a a' =
      weight r (fun t => Real.exp (-(β * (E t - μ)))) a' * pairRate r k i j a' a := by
  refine weight_mul_pairRate r hk (fun t₁ t₂ t₃ t₄ h => ?_) hij a a'
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  linear_combination -β * hE _ _ _ _ h

/-! ## Occupation numbers

The atoms carry numbers only in the program. Summed over all ways to number them, the weights are
those of the occupation numbers. -/

theorem prod_atoms (x : T → ℝ) (a : A → T) : ∏ m, x (a m) = ∏ t, x t ^ occ a t := by
  rw [← prod_fiberwise (s := univ) (g := a)]
  refine prod_congr rfl fun t _ => ?_
  rw [prod_congr rfl (g := fun _ => x t) fun m hm => by rw [(mem_filter.1 hm).2], prod_const, occ]

/-- Two numberings of the same occupation numbers differ by a relabelling of the atoms. -/
theorem exists_perm {a b : A → T} (h : occ a = occ b) : ∃ σ : Equiv.Perm A, b = a ∘ σ := by
  have hc : ∀ t, Fintype.card {m // b m = t} = Fintype.card {m // a m = t} := fun t => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (congrFun h t).symm
  let e := fun t => Fintype.equivOfCardEq (hc t)
  refine ⟨(Equiv.sigmaFiberEquiv b).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv a)), funext fun m => ?_⟩
  exact ((e _) ((Equiv.sigmaFiberEquiv b).symm m).2).2.symm

/-- **Number of ways to number the atoms**: `N!/∏ nₜ!`. -/
theorem card_numberings (a : A → T) :
    #{b : A → T | occ b = occ a} * ∏ t, (occ a t)! = (Fintype.card A)! := by
  classical
  have h1 : Fintype.card {g : Equiv.Perm A // a ∘ g = a} = ∏ t, (occ a t)! := by
    rw [DomMulAct.stabilizer_card a]
    exact prod_congr rfl fun t _ => by rw [Fintype.card_subtype, occ]
  have h2 : ∀ b ∈ ({b : A → T | occ b = occ a} : Finset (A → T)),
      #{σ : Equiv.Perm A | a ∘ σ = b} = ∏ t, (occ a t)! := by
    intro b hb
    obtain ⟨τ, rfl⟩ := exists_perm (mem_filter.1 hb).2.symm
    rw [← h1, Fintype.card_subtype]
    refine card_bij' (fun σ _ => σ * τ⁻¹) (fun σ _ => σ * τ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      ext m
      have := congrFun hσ (τ⁻¹ m)
      simpa using this
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      ext m
      exact congrFun hσ (τ m)
    · intro σ _; simp
    · intro σ _; simp
  have h3 : ∀ σ ∈ (univ : Finset (Equiv.Perm A)),
      a ∘ σ ∈ ({b : A → T | occ b = occ a} : Finset (A → T)) := by
    intro σ _
    simp only [mem_filter, mem_univ, true_and]
    ext t
    refine card_bij (fun m _ => σ m) ?_ ?_ ?_
    · intro m hm; simpa using hm
    · intro m _ n _ h; exact σ.injective h
    · intro m hm; exact ⟨σ⁻¹ m, by simpa using hm, by simp⟩
  rw [← Fintype.card_perm, ← card_univ, card_eq_sum_card_fiberwise h3, sum_congr rfl h2,
    sum_const, smul_eq_mul]

/-- Weight of the occupation numbers of `a`, for any arrival factor. -/
theorem sum_weight (r : ℕ → ℝ) (x : T → ℝ) (a : A → T) :
    ∑ b : A → T with occ b = occ a, weight r x b =
      (Fintype.card A)! * ∏ t, x t ^ occ a t * (arrivals r (occ a t) / (occ a t)!) := by
  have h : ∀ b ∈ ({b : A → T | occ b = occ a} : Finset (A → T)), weight r x b = weight r x a := by
    intro b hb
    rw [weight, weight, prod_atoms x, prod_atoms x, (mem_filter.1 hb).2]
  have hf : (∏ t, ((occ a t)! : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun t _ => by positivity
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, ← card_numberings a, prod_mul_distrib,
    prod_div_distrib, weight, prod_atoms x]
  push_cast
  field_simp

theorem arrivals_bose (n : ℕ) : arrivals (fun l => 1 + l) n = n ! := by
  induction n with
  | zero => simp [arrivals]
  | succ n ih => rw [arrivals_succ, ih, Nat.factorial_succ]; push_cast; ring

/-- **Bosons**: with the factor `1 + n` the occupation numbers have the weight `∏ x(t)^{nₜ}`, up to
the constant `N!`. For `x = e^{-(E-μ)/k_BT}` these are the grand canonical weights of an ideal Bose
gas, at the number of atoms of the simulation. -/
theorem sum_weight_bose (x : T → ℝ) (a : A → T) :
    ∑ b : A → T with occ b = occ a, weight (fun l => 1 + l) x b =
      (Fintype.card A)! * ∏ t, x t ^ occ a t := by
  rw [sum_weight]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  rw [arrivals_bose, div_self (by positivity), mul_one]

/-- **Without the factor** the numbers of atoms in the cells are those of independent atoms. -/
theorem sum_weight_classical (x : T → ℝ) (a : A → T) :
    ∑ b : A → T with occ b = occ a, weight (fun _ => 1) x b =
      (Fintype.card A)! * ∏ t, x t ^ occ a t / (occ a t)! := by
  rw [sum_weight]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  simp [arrivals, div_eq_mul_inv]

end PhyslibColdAtoms.Simulation
