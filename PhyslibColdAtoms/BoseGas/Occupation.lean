/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Occupation of one level by bosons

## Overview

`bose x = 1 / (eˣ - 1)` is the mean number of bosons in a level, with `x = (E - μ) / kT > 0`.
It is derived here for one level from the grand canonical weights `e^{-nx}`, `n = 0, 1, 2, …`. These
weights are themselves derived in `PhyslibColdAtoms.BoseGas.GrandCanonical`, from the states of many
identical bosons and the largest entropy at given mean energy and number of atoms.

## Key results

* `mean_occupation`, `variance_occupation` : for the weights `e^{-nx}` the mean is `bose x` and the
  variance is `bose x (1 + bose x)`.
* `exp_neg_lt_bose`, `tendsto_bose_mul_exp` : few atoms per level, `bose x ≈ e^{-x}`.
* `bose_lt_inv`, `inv_sub_half_lt_bose`, `tendsto_mul_bose` : many atoms per level, `bose x ≈ 1/x`.
* `detailed_balance` : two-body collisions `1 + 2 ⇄ 3 + 4` that conserve energy balance, when the
  rate into a level carries the factor `1 + n`.
* `eq_bose_of_balance` : the converse. A continuous positive occupation that balances every such
  collision is `bose (βE - α)` for some `β` and `α`.
-/

namespace PhyslibColdAtoms

open Filter Topology Real

theorem hasSum_of_eq {β : Type*} {f g : β → ℝ} {a : ℝ} (h : HasSum f a) (e : ∀ n, g n = f n) :
    HasSum g a := by rwa [funext e]

/-- Bose occupation `1 / (eˣ - 1)`, with `x = (E - μ) / kT`. -/
noncomputable def bose (x : ℝ) : ℝ := 1 / (exp x - 1)

variable {x y : ℝ}

theorem exp_sub_one_pos (hx : 0 < x) : 0 < exp x - 1 := sub_pos.2 (one_lt_exp_iff.2 hx)

theorem bose_pos (hx : 0 < x) : 0 < bose x := one_div_pos.2 (exp_sub_one_pos hx)

/-- Higher levels hold fewer atoms. -/
theorem bose_lt_bose (hx : 0 < x) (hxy : x < y) : bose y < bose x :=
  one_div_lt_one_div_of_lt (exp_sub_one_pos hx) (sub_lt_sub_right (exp_lt_exp.2 hxy) 1)

theorem one_add_bose (hx : 0 < x) : 1 + bose x = exp x * bose x := by
  have h := (exp_sub_one_pos hx).ne'
  rw [bose]; field_simp; ring

/-- `n / (1 + n) = e^{-x}`. -/
theorem bose_div_one_add (hx : 0 < x) : bose x / (1 + bose x) = exp (-x) := by
  rw [one_add_bose hx, exp_neg]
  have := (bose_pos hx).ne'
  field_simp

/-- In terms of `q = e^{-x}`. -/
theorem bose_eq (x : ℝ) : bose x = exp (-x) / (1 - exp (-x)) := by
  rw [bose, exp_neg]
  have h := (exp_pos x).ne'
  rcases eq_or_ne (exp x) 1 with h1 | h1
  · simp [h1]
  · have h2 : exp x - 1 ≠ 0 := sub_ne_zero.2 h1
    have h3 : 1 - (exp x)⁻¹ ≠ 0 := by
      rw [sub_ne_zero]; intro h4; exact h1 (inv_eq_one.1 h4.symm)
    field_simp

/-! ## A. The grand canonical weights -/

private theorem q_lt_one (hx : 0 < x) : ‖exp (-x)‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_lt_one_iff.2 (by linarith)

/-- The weights `e^{-nx}` add up to `1 + bose x`. -/
theorem hasSum_weight (hx : 0 < x) : HasSum (fun n : ℕ => exp (-(n * x))) (1 + bose x) := by
  have h := hasSum_geometric_of_norm_lt_one (q_lt_one hx)
  have h1 : 1 - exp (-x) ≠ 0 := (sub_pos.2 (exp_lt_one_iff.2 (by linarith))).ne'
  convert h using 1
  · ext n; rw [← exp_nat_mul]; ring_nf
  · rw [bose_eq]; field_simp; ring

/-- **Mean number in the level**, for the weights `e^{-nx}`. -/
theorem mean_occupation (hx : 0 < x) :
    (∑' n : ℕ, (n : ℝ) * exp (-(n * x))) / ∑' n : ℕ, exp (-(n * x)) = bose x := by
  have h := tsum_coe_mul_geometric_of_norm_lt_one (q_lt_one hx)
  have h1 : 0 < 1 - exp (-x) := sub_pos.2 (exp_lt_one_iff.2 (by linarith))
  have h2 : ∑' n : ℕ, (n : ℝ) * exp (-(n * x)) = exp (-x) / (1 - exp (-x)) ^ 2 := by
    rw [← h]; congr 1; ext n; rw [← exp_nat_mul]; ring_nf
  rw [h2, (hasSum_weight hx).tsum_eq, bose_eq]
  field_simp
  ring

/-- **Fluctuations**: `⟨(n - n̄)²⟩ = n̄ (1 + n̄)`, larger than the `n̄` of independent particles. -/
theorem variance_occupation (hx : 0 < x) :
    (∑' n : ℕ, ((n : ℝ) - bose x) ^ 2 * exp (-(n * x))) / ∑' n : ℕ, exp (-(n * x)) =
      bose x * (1 + bose x) := by
  set q := exp (-x) with hq
  have h1 : 0 < 1 - q := sub_pos.2 (exp_lt_one_iff.2 (by linarith))
  have hw : ∀ n : ℕ, exp (-(n * x)) = q ^ n := fun n => by rw [hq, ← exp_nat_mul]; ring_nf
  have s0 := hasSum_geometric_of_norm_lt_one (q_lt_one hx)
  have s1 := hasSum_coe_mul_geometric_of_norm_lt_one (q_lt_one hx)
  have s2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 (q_lt_one hx)
  have hs : HasSum (fun n : ℕ => ((n : ℝ) - bose x) ^ 2 * exp (-(n * x)))
      (2 * (1 / (1 - q) ^ 3) - (3 + 2 * bose x) * (q / (1 - q) ^ 2) +
        (bose x ^ 2 - 2) * (1 - q)⁻¹) := by
    refine hasSum_of_eq (((s2.mul_left 2).sub (s1.mul_left (3 + 2 * bose x))).add
      (s0.mul_left (bose x ^ 2 - 2))) fun n => ?_
    rw [hw]
    have : (((n + 2).choose 2 : ℕ) : ℝ) = (n + 2) * (n + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [this]; ring
  rw [hs.tsum_eq, (hasSum_weight hx).tsum_eq, bose_eq, ← hq]
  field_simp
  ring

/-! ## B. Few and many atoms per level -/

/-- The Boltzmann factor is always below the Bose occupation. -/
theorem exp_neg_lt_bose (hx : 0 < x) : exp (-x) < bose x := by
  rw [← bose_div_one_add hx, div_lt_iff₀ (by linarith [bose_pos hx])]
  nlinarith [mul_pos (bose_pos hx) (bose_pos hx)]

/-- **Few atoms per level**: `bose x / e^{-x} → 1` far above the chemical potential. -/
theorem tendsto_bose_mul_exp : Tendsto (fun x => bose x * exp x) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => (1 - exp (-x))⁻¹) atTop (𝓝 1) := by
    have h1 := (tendsto_exp_neg_atTop_nhds_zero.const_sub (1 : ℝ)).inv₀ (by simp)
    simpa using h1
  refine h.congr fun x => ?_
  rw [bose_eq, div_mul_eq_mul_div, ← exp_add]; simp

/-- The classical value `kT / (E - μ)` is an upper bound. -/
theorem bose_lt_inv (hx : 0 < x) : bose x < 1 / x :=
  one_div_lt_one_div_of_lt hx (by linarith [add_one_lt_exp hx.ne'])

/-- `x < sinh x`, in the form needed below. -/
private theorem two_mul_exp_sub_one_lt (hx : 0 < x) : 2 * (exp x - 1) < x * (exp x + 1) := by
  let f : ℝ → ℝ := fun y => y * (exp y + 1) - 2 * (exp y - 1)
  have hd : ∀ y, HasDerivAt f (y * exp y - exp y + 1) y := fun y => by
    have h1 := (hasDerivAt_id y).mul ((Real.hasDerivAt_exp y).add_const (1 : ℝ))
    have h2 := ((Real.hasDerivAt_exp y).sub_const (1 : ℝ)).const_mul (2 : ℝ)
    refine (h1.sub h2).congr_deriv ?_
    simp only [id]; ring
  have hm : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    have hy' : 0 < y := hy
    rw [(hd y).deriv]
    have h1 := add_one_lt_exp (neg_ne_zero.2 hy'.ne')
    have h2 : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
    nlinarith [mul_lt_mul_of_pos_left h1 (exp_pos y)]
  have h := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
  simp only [f, exp_zero] at h
  linarith

/-- Next order for many atoms: `1/x - 1/2 < bose x`. -/
theorem inv_sub_half_lt_bose (hx : 0 < x) : 1 / x - 1 / 2 < bose x := by
  have h1 := exp_sub_one_pos hx
  have h2 := two_mul_exp_sub_one_lt hx
  rw [bose, div_sub_div _ _ hx.ne' two_ne_zero, div_lt_div_iff₀ (by positivity) h1]
  nlinarith

/-- **Many atoms per level**: `x · bose x → 1`, so `n ≈ kT / (E - μ)`. -/
theorem tendsto_mul_bose : Tendsto (fun x => x * bose x) (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => 1 - x / 2) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun x : ℝ => 1 - x / 2) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have h := mul_lt_mul_of_pos_left (inv_sub_half_lt_bose hx) hx
    have h2 : x * (1 / x - 1 / 2) = 1 - x / 2 := by field_simp
    linarith
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have h := mul_lt_mul_of_pos_left (bose_lt_inv hx) hx
    have h2 : x * (1 / x) = 1 := by field_simp
    linarith

/-- The occupation has no bound as the chemical potential reaches the level. -/
theorem tendsto_bose_atTop : Tendsto bose (𝓝[>] 0) atTop := by
  have h : Tendsto (fun x : ℝ => 1 / x - 1 / 2) (𝓝[>] 0) atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right _ (-(1 / 2) : ℝ) (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using (inv_sub_half_lt_bose hx).le

/-! ## C. Collisions -/

/-- **Detailed balance.** With bosonic enhancement `1 + n` of the final levels, the collisions
`1 + 2 → 3 + 4` and `3 + 4 → 1 + 2` run at the same rate if energy is conserved. -/
theorem detailed_balance {x₁ x₂ x₃ x₄ : ℝ} (h₁ : 0 < x₁) (h₂ : 0 < x₂) (h₃ : 0 < x₃) (h₄ : 0 < x₄)
    (h : x₁ + x₂ = x₃ + x₄) :
    bose x₁ * bose x₂ * (1 + bose x₃) * (1 + bose x₄) =
      bose x₃ * bose x₄ * (1 + bose x₁) * (1 + bose x₂) := by
  rw [one_add_bose h₁, one_add_bose h₂, one_add_bose h₃, one_add_bose h₄]
  have h' : exp x₁ * exp x₂ = exp x₃ * exp x₄ := by rw [← exp_add, ← exp_add, h]
  linear_combination (-(bose x₁ * bose x₂ * bose x₃ * bose x₄)) * h'

/-- A function that is additive on `[0, ∞)` and continuous there is linear. -/
private theorem linear_of_additive {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Ici 0))
    (ha : ∀ x y, 0 ≤ x → 0 ≤ y → h (x + y) = h x + h y) {x : ℝ} (hx : 0 ≤ x) :
    h x = h 1 * x := by
  have h0 : h 0 = 0 := by have := ha 0 0 le_rfl le_rfl; simp at this; linarith
  let F : ℝ → ℝ := fun x => h (max x 0) - h (max (-x) 0)
  have key : ∀ x a b, 0 ≤ a → 0 ≤ b → x = a - b → F x = h a - h b := by
    intro x a b ha0 hb0 hxab
    have e1 : max x 0 + b = a + max (-x) 0 := by
      rcases le_total 0 x with h1 | h1
      · rw [max_eq_left h1, max_eq_right (by linarith)]; linarith
      · rw [max_eq_right h1, max_eq_left (by linarith)]; linarith
    have e2 := ha (max x 0) b (le_max_right _ _) hb0
    have e3 := ha a (max (-x) 0) ha0 (le_max_right _ _)
    rw [e1] at e2
    simp only [F]; linarith
  have hadd : ∀ x y, F (x + y) = F x + F y := by
    intro x y
    have e := key (x + y) (max x 0 + max y 0) (max (-x) 0 + max (-y) 0)
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by
        have p : ∀ z : ℝ, z = max z 0 - max (-z) 0 := fun z => by
          rcases le_total 0 z with h1 | h1
          · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
        linarith [p x, p y])
    rw [e, ha _ _ (le_max_right _ _) (le_max_right _ _),
      ha _ _ (le_max_right _ _) (le_max_right _ _)]
    simp only [F]; ring
  have hF : Continuous F := by
    refine Continuous.sub ?_ ?_
    · exact hc.comp_continuous (by fun_prop) fun x => Set.mem_Ici.2 (le_max_right _ _)
    · exact hc.comp_continuous (by fun_prop) fun x => Set.mem_Ici.2 (le_max_right _ _)
  have hl := map_real_smul (AddMonoidHom.mk' F hadd) hF x 1
  simp only [AddMonoidHom.mk'_apply, smul_eq_mul, mul_one] at hl
  have f1 : F 1 = h 1 := by simp [F, h0]
  have f2 : F x = h x := by simp [F, hx, h0]
  rw [f1, f2] at hl
  rw [hl, mul_comm]

/-- **Only the Bose occupation is steady.** Let `n(E) > 0` be continuous for `E ≥ 0` and balance
every collision with `E₁ + E₂ = E₃ + E₄`. Then `n(E) = 1 / (e^{βE - α} - 1)` for some `β` and `α`,
and `βE - α > 0`. -/
theorem eq_bose_of_balance {n : ℝ → ℝ} (hn : ∀ E, 0 ≤ E → 0 < n E)
    (hc : ContinuousOn n (Set.Ici 0))
    (hb : ∀ E₁ E₂ E₃ E₄, 0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → 0 ≤ E₄ → E₁ + E₂ = E₃ + E₄ →
      n E₁ * n E₂ * (1 + n E₃) * (1 + n E₄) = n E₃ * n E₄ * (1 + n E₁) * (1 + n E₂)) :
    ∃ β α : ℝ, ∀ E, 0 ≤ E → 0 < β * E - α ∧ n E = bose (β * E - α) := by
  let g : ℝ → ℝ := fun E => log ((1 + n E) / n E)
  have hr : ∀ E, 0 ≤ E → 1 < (1 + n E) / n E := fun E hE => by
    rw [lt_div_iff₀ (hn E hE)]; linarith
  have hgc : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.log ((continuousOn_const.add hc).div hc fun E hE => (hn E hE).ne') ?_
    intro E hE; have := hr E hE; positivity
  have hg : ∀ a b, 0 ≤ a → 0 ≤ b → g (a + b) + g 0 = g a + g b := by
    intro a b ha hb'
    have hab : 0 ≤ a + b := add_nonneg ha hb'
    have p1 := hn _ hab; have p2 := hn 0 le_rfl; have p3 := hn a ha; have p4 := hn b hb'
    simp only [g]
    rw [← log_mul (by positivity) (by positivity), ← log_mul (by positivity) (by positivity)]
    congr 1
    have h := hb (a + b) 0 a b hab le_rfl ha hb' (by ring)
    field_simp
    linarith
  have hl : ∀ E, 0 ≤ E → g E - g 0 = (g 1 - g 0) * E := fun E hE =>
    linear_of_additive (h := fun E => g E - g 0) (hgc.sub continuousOn_const)
      (fun a b ha hb' => by have := hg a b ha hb'; linarith) hE
  refine ⟨g 1 - g 0, -g 0, fun E hE => ?_⟩
  have e : (g 1 - g 0) * E - -g 0 = g E := by linarith [hl E hE]
  have hpos : 0 < g E := log_pos (hr E hE)
  refine ⟨e ▸ hpos, ?_⟩
  have p := hn E hE
  rw [e, bose, exp_log (by positivity)]
  field_simp
  ring

end PhyslibColdAtoms
