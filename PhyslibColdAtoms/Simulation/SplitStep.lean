/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Exponential

/-!
# Errors of a split time step

## Overview

A simulation cannot follow all parts of the motion at once. It does one after the other, or it
draws the random events of a step at a rate that is frozen within each trial. This file bounds the
errors that this makes, with constants, for bounded linear generators: `A`, `B` in a complete
normed algebra. The generators of a classical field on finitely many modes, with its density held
fixed, and those of a random process with bounded rates are of this kind.

`x` stands for `h (‖A‖ + ‖B‖)`, a pure number.

## Key results

* `norm_strang_sub_exp_le` : one mirror-symmetric step
  `e^{hA/2} e^{hB} e^{hA/2}` is right up to `x³/3 · eˣ`.
* `norm_strang_pow_sub_le` : after `n` steps over a fixed time the error is at most
  `n · x³/3 · eˣ`, so of order `1/n²`, if the steps do not amplify (unitary steps, probabilities).
* `norm_lie_sub_le` : the one-sided step `e^{hA} e^{hB}` misses by `h²/2 (AB - BA)`, up to
  `x³/3 · eˣ`.
* `lie_pow_eq` : all the same, a run of one-sided steps is a run of symmetric ones, started and
  read half a step of `A` later. Its larger error does not build up.
* `norm_trials_sub_exp_le` : `M` trials with frozen rates against the exact process, `‖C‖²/(2M)`.
* `norm_trials_apply_sub_le` : the same for one observable `f`: only `C²f` counts, which for a
  quantity per atom need not grow with the number of atoms.
* `hasSum_poisson_trials` : the exact process is the one with a **random** number of trials, Poisson
  distributed with mean `M`. Frozen rates change the times of the events and nothing else.
* `normSq_rk4`, `rk4_normSq_lt` : the classical Runge-Kutta step of fourth order multiplies
  the number of atoms by `1 + z⁶(z² - 8)/576` for phase `z`. Hence there is loss for `0 < z² < 8`,
  growth for `z² > 8` and no change for `z = 0` or `z² = 8`.
-/

namespace PhyslibColdAtoms.Simulation

open NormedSpace Finset
open scoped Nat

/-! ## A. Products of exponentials to second order -/

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸]

/-- `F = 1 + f₁ + f₂ + rest`, with `f₁`, `f₂` and the rest bounded by the terms of a number
`Φ = 1 + φ₁ + φ₂ + rest`. -/
structure Jet (F f₁ f₂ : 𝔸) (Φ φ₁ φ₂ : ℝ) : Prop where
  h₁ : ‖f₁‖ ≤ φ₁
  h₂ : ‖f₂‖ ≤ φ₂
  rest : ‖F - (1 + f₁ + f₂)‖ ≤ Φ - (1 + φ₁ + φ₂)

variable {F G f₁ f₂ g₁ g₂ : 𝔸} {Φ Γ φ₁ φ₂ γ₁ γ₂ : ℝ}

theorem Jet.norm_le (h : Jet F f₁ f₂ Φ φ₁ φ₂) : ‖F‖ ≤ Φ := by
  have h3 : F = (F - (1 + f₁ + f₂)) + (1 + f₁ + f₂) := by abel
  have h4 : ‖1 + f₁ + f₂‖ ≤ 1 + φ₁ + φ₂ :=
    (norm_add₃_le).trans (by rw [norm_one]; linarith [h.h₁, h.h₂])
  rw [h3]
  exact (norm_add_le _ _).trans (by linarith [h.rest])

theorem Jet.mul (hF : Jet F f₁ f₂ Φ φ₁ φ₂) (hG : Jet G g₁ g₂ Γ γ₁ γ₂) :
    Jet (F * G) (f₁ + g₁) (f₂ + f₁ * g₁ + g₂) (Φ * Γ) (φ₁ + γ₁) (φ₂ + φ₁ * γ₁ + γ₂) := by
  have p1 := (norm_nonneg _).trans hF.h₁
  have p2 := (norm_nonneg _).trans hF.h₂
  have q1 := (norm_nonneg _).trans hG.h₁
  have q2 := (norm_nonneg _).trans hG.h₂
  have hm : ∀ {u v : 𝔸} {U V : ℝ}, ‖u‖ ≤ U → ‖v‖ ≤ V → ‖u * v‖ ≤ U * V := fun hu hv =>
    (norm_mul_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
  refine ⟨(norm_add_le _ _).trans (add_le_add hF.h₁ hG.h₁), ?_, ?_⟩
  · exact (norm_add₃_le).trans (add_le_add (add_le_add hF.h₂ (hm hF.h₁ hG.h₁)) hG.h₂)
  · have e : F * G - (1 + (f₁ + g₁) + (f₂ + f₁ * g₁ + g₂)) =
        (F - (1 + f₁ + f₂)) * G + (1 + f₁ + f₂) * (G - (1 + g₁ + g₂)) +
          (f₁ * g₂ + f₂ * g₁ + f₂ * g₂) := by noncomm_ring
    have h4 : ‖1 + f₁ + f₂‖ ≤ 1 + φ₁ + φ₂ :=
      (norm_add₃_le).trans (by rw [norm_one]; linarith [hF.h₁, hF.h₂])
    have b1 := hm hF.rest hG.norm_le
    have b2 := hm h4 hG.rest
    have b3 : ‖f₁ * g₂ + f₂ * g₁ + f₂ * g₂‖ ≤ φ₁ * γ₂ + φ₂ * γ₁ + φ₂ * γ₂ :=
      (norm_add₃_le).trans
        (add_le_add (add_le_add (hm hF.h₁ hG.h₂) (hm hF.h₂ hG.h₁)) (hm hF.h₂ hG.h₂))
    rw [e]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add b1 b2) b3).trans (le_of_eq ?_))
    ring

/-- Two elements with the same terms up to second order. -/
theorem Jet.norm_sub_le (hF : Jet F f₁ f₂ Φ φ₁ φ₂) (hG : Jet G f₁ f₂ Φ φ₁ φ₂) :
    ‖F - G‖ ≤ 2 * (Φ - (1 + φ₁ + φ₂)) := by
  have e : F - G = (F - (1 + f₁ + f₂)) - (G - (1 + f₁ + f₂)) := by abel
  have h := _root_.norm_sub_le (F - (1 + f₁ + f₂)) (G - (1 + f₁ + f₂))
  rw [e]
  linarith [hF.rest, hG.rest]

/-- Errors of single steps add up, if the steps do not amplify. -/
theorem norm_pow_sub_pow_le {S E : 𝔸} (hS : ‖S‖ ≤ 1) (hE : ‖E‖ ≤ 1) (n : ℕ) :
    ‖S ^ n - E ^ n‖ ≤ n * ‖S - E‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : S ^ (n + 1) - E ^ (n + 1) = S * (S ^ n - E ^ n) + (S - E) * E ^ n := by
      rw [pow_succ', pow_succ']; noncomm_ring
    have h1 : ‖E ^ n‖ ≤ 1 := (norm_pow_le E n).trans (pow_le_one₀ (norm_nonneg _) hE)
    rw [e]
    calc ‖S * (S ^ n - E ^ n) + (S - E) * E ^ n‖
        ≤ 1 * (n * ‖S - E‖) + ‖S - E‖ * 1 :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_mul_le _ _).trans (mul_le_mul hS ih (norm_nonneg _) zero_le_one))
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))))
      _ = ((n + 1 : ℕ) : ℝ) * ‖S - E‖ := by push_cast; ring

variable [CompleteSpace 𝔸]

omit [NormOneClass 𝔸] in
/-- Mathlib states the rules of the exponential for algebras over `ℚ`; these are over `ℝ`. -/
theorem exp_add' {X Y : 𝔸} (h : Commute X Y) : exp (X + Y) = exp X * exp Y :=
  let +nondep : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exp_add_of_commute h

omit [NormOneClass 𝔸] in
theorem exp_nsmul' (n : ℕ) (X : 𝔸) : exp (n • X) = exp X ^ n :=
  let +nondep : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exp_nsmul n X

/-- The exponential series from the term `m` on. -/
theorem norm_exp_sub_sum_le (X : 𝔸) (m : ℕ) :
    ‖exp X - ∑ k ∈ range m, (k ! : ℝ)⁻¹ • X ^ k‖ ≤
      Real.exp ‖X‖ - ∑ k ∈ range m, ‖X‖ ^ k / k ! := by
  have hs : HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ • X ^ k) (exp X) := by
    simpa [expSeries_apply_eq] using expSeries_hasSum_exp (𝕂 := ℝ) X
  have hr : HasSum (fun k : ℕ => ‖X‖ ^ k / k !) (Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]; exact expSeries_div_hasSum_exp ‖X‖
  have h1 := (hasSum_nat_add_iff' m).2 hs
  have h2 := (hasSum_nat_add_iff' m).2 hr
  refine h1.norm_le_of_bounded h2 fun k => ?_
  rw [norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le X _) (by positivity)

theorem jet_exp (X : 𝔸) {c : ℝ} (hc : ‖X‖ ≤ c) :
    Jet (exp X) X ((2 : ℝ)⁻¹ • X ^ 2) (Real.exp c) c (c ^ 2 / 2) := by
  refine ⟨hc, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_ofNat, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_pow_le X 2).trans (pow_le_pow_left₀ (norm_nonneg _) hc 2)) (by norm_num)
  · have h := norm_exp_sub_sum_le X 3
    have hs : HasSum (fun k : ℕ => ‖X‖ ^ k / k !) (Real.exp ‖X‖) := by
      rw [Real.exp_eq_exp_ℝ]; exact expSeries_div_hasSum_exp ‖X‖
    have hr : HasSum (fun k : ℕ => c ^ k / k !) (Real.exp c) := by
      rw [Real.exp_eq_exp_ℝ]; exact expSeries_div_hasSum_exp c
    have h2 := hasSum_le (fun k => by gcongr)
      ((hasSum_nat_add_iff' 3).2 hs) ((hasSum_nat_add_iff' 3).2 hr)
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, inv_one, one_smul, div_one, Nat.cast_ofNat, mul_one, Nat.succ_eq_add_one,
      Nat.reduceAdd, Nat.reduceMul] at h h2
    exact h.trans h2

/-- `eˣ - 1 - x - x²/2 ≤ x³/6 · eˣ`. -/
theorem exp_rest_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - (1 + x + x ^ 2 / 2) ≤ x ^ 3 / 6 * Real.exp x := by
  have hr : HasSum (fun k : ℕ => x ^ k / k !) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact expSeries_div_hasSum_exp x
  have h1 := (hasSum_nat_add_iff' 3).2 hr
  have h2 := hr.mul_left (x ^ 3 / 6)
  have h3 := hasSum_le (fun k => ?_) h1 h2
  · simpa [sum_range_succ, Nat.factorial] using h3
  · have h4 : (6 * k ! : ℝ) ≤ (k + 3)! := by
      have : 3 ! * k ! ≤ (k + 3)! :=
        Nat.le_of_dvd (Nat.factorial_pos _)
          (mul_comm 3 ! k ! ▸ Nat.factorial_mul_factorial_dvd_factorial_add k 3)
      exact_mod_cast this
    rw [div_mul_div_comm, ← pow_add, add_comm 3 k]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h4

/-! ## B. The symmetric and the one-sided step -/

/-- Half a step of `A`, a step of `B`, half a step of `A`. -/
noncomputable def strang (A B : 𝔸) (h : ℝ) : 𝔸 :=
  exp ((h / 2) • A) * exp (h • B) * exp ((h / 2) • A)

/-- A step of `A`, then one of `B`. -/
noncomputable def lie (A B : 𝔸) (h : ℝ) : 𝔸 := exp (h • A) * exp (h • B)

variable (A B : 𝔸) {h : ℝ}

/-- **Error of one symmetric step**, third order in its length. -/
theorem norm_strang_sub_exp_le (hh : 0 ≤ h) :
    ‖strang A B h - exp (h • (A + B))‖ ≤
      (h * (‖A‖ + ‖B‖)) ^ 3 / 3 * Real.exp (h * (‖A‖ + ‖B‖)) := by
  set a := h / 2 * ‖A‖ with ha
  set b := h * ‖B‖ with hb
  have na : ‖(h / 2) • A‖ ≤ a := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have nb : ‖h • B‖ ≤ b := by rw [norm_smul, Real.norm_of_nonneg hh]
  have nx : ‖h • (A + B)‖ ≤ a + b + a := by
    rw [norm_smul, Real.norm_of_nonneg hh]
    calc h * ‖A + B‖ ≤ h * (‖A‖ + ‖B‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hh
      _ = _ := by rw [ha, hb]; ring
  have J := ((jet_exp _ na).mul (jet_exp _ nb)).mul (jet_exp _ na)
  have K := jet_exp _ nx
  rw [← Real.exp_add, ← Real.exp_add] at J
  have e1 : (h / 2) • A + h • B + (h / 2) • A = h • (A + B) := by module
  have e2 : (2 : ℝ)⁻¹ • ((h / 2) • A) ^ 2 + (h / 2) • A * (h • B) + (2 : ℝ)⁻¹ • (h • B) ^ 2 +
      ((h / 2) • A + h • B) * ((h / 2) • A) + (2 : ℝ)⁻¹ • ((h / 2) • A) ^ 2 =
      (2 : ℝ)⁻¹ • (h • (A + B)) ^ 2 := by
    simp only [pow_two, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_add, smul_smul]
    module
  have e3 : a ^ 2 / 2 + a * b + b ^ 2 / 2 + (a + b) * a + a ^ 2 / 2 = (a + b + a) ^ 2 / 2 := by
    ring
  rw [e1, e2, e3] at J
  have h1 := J.norm_sub_le K
  have h2 := exp_rest_le (x := a + b + a) (by positivity)
  have e4 : h * (‖A‖ + ‖B‖) = a + b + a := by rw [ha, hb]; ring
  rw [e4]
  exact h1.trans (by linarith)

/-- **Error after `n` symmetric steps**: at most `n` times the error of one. Over the fixed time
`n h` it falls like `1/n²`. -/
theorem norm_strang_pow_sub_le (hh : 0 ≤ h) (h1 : ‖strang A B h‖ ≤ 1)
    (h2 : ‖exp (h • (A + B))‖ ≤ 1) (n : ℕ) :
    ‖strang A B h ^ n - exp ((n * h) • (A + B))‖ ≤
      n * ((h * (‖A‖ + ‖B‖)) ^ 3 / 3 * Real.exp (h * (‖A‖ + ‖B‖))) := by
  have e : exp ((n * h) • (A + B)) = exp (h • (A + B)) ^ n := by
    rw [← exp_nsmul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [e]
  exact (norm_pow_sub_pow_le h1 h2 n).trans
    (mul_le_mul_of_nonneg_left (norm_strang_sub_exp_le A B hh) (Nat.cast_nonneg n))

/-- **Error of one one-sided step**: `h²/2 (AB - BA)`, up to third order. -/
theorem norm_lie_sub_le (hh : 0 ≤ h) :
    ‖lie A B h - exp (h • (A + B)) - (h ^ 2 / 2) • (A * B - B * A)‖ ≤
      (h * (‖A‖ + ‖B‖)) ^ 3 / 3 * Real.exp (h * (‖A‖ + ‖B‖)) := by
  set a := h * ‖A‖ with ha
  set b := h * ‖B‖ with hb
  have na : ‖h • A‖ ≤ a := by rw [norm_smul, Real.norm_of_nonneg hh]
  have nb : ‖h • B‖ ≤ b := by rw [norm_smul, Real.norm_of_nonneg hh]
  have nx : ‖h • (A + B)‖ ≤ a + b := by
    rw [norm_smul, Real.norm_of_nonneg hh]
    calc h * ‖A + B‖ ≤ h * (‖A‖ + ‖B‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hh
      _ = _ := by rw [ha, hb]; ring
  have J := (jet_exp _ na).mul (jet_exp _ nb)
  have K := jet_exp _ nx
  rw [← Real.exp_add] at J
  have e : lie A B h - exp (h • (A + B)) - (h ^ 2 / 2) • (A * B - B * A) =
      (lie A B h - (1 + (h • A + h • B) +
        ((2 : ℝ)⁻¹ • (h • A) ^ 2 + h • A * (h • B) + (2 : ℝ)⁻¹ • (h • B) ^ 2))) -
      (exp (h • (A + B)) - (1 + h • (A + B) + (2 : ℝ)⁻¹ • (h • (A + B)) ^ 2)) := by
    simp only [pow_two, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_add, smul_smul,
      smul_sub]
    module
  have h2 := exp_rest_le (x := a + b) (by positivity)
  have e4 : h * (‖A‖ + ‖B‖) = a + b := by rw [ha, hb]; ring
  rw [e, e4]
  refine (norm_sub_le _ _).trans ?_
  have r1 := J.rest
  have r2 := K.rest
  have e5 : a ^ 2 / 2 + a * b + b ^ 2 / 2 = (a + b) ^ 2 / 2 := by ring
  rw [e5] at r1
  unfold lie
  linarith

/-- **One-sided steps are symmetric steps, read off at another moment**: `n` of them equal `n`
symmetric ones between half a step of `A` at the start and its inverse at the end. So the larger
error of a one-sided step does not build up over a run. -/
theorem lie_pow_eq (h : ℝ) (n : ℕ) :
    lie A B h ^ n = exp ((h / 2) • A) * strang A B h ^ n * exp (-((h / 2) • A)) := by
  have hi : exp (-((h / 2) • A)) * exp ((h / 2) • A) = 1 := by
    rw [← exp_add' ((Commute.refl _).neg_left), neg_add_cancel, exp_zero]
  have hi' : exp ((h / 2) • A) * exp (-((h / 2) • A)) = 1 := by
    rw [← exp_add' ((Commute.refl _).neg_right), add_neg_cancel, exp_zero]
  have hh : exp (h • A) = exp ((h / 2) • A) * exp ((h / 2) • A) := by
    rw [← exp_add' (Commute.refl _), ← add_smul, add_halves]
  have h1 : lie A B h = exp ((h / 2) • A) * strang A B h * exp (-((h / 2) • A)) := by
    unfold lie strang
    rw [hh]
    simp only [mul_assoc]
    rw [hi', mul_one]
  induction n with
  | zero => simp [hi']
  | succ n ih =>
    rw [pow_succ, ih, h1, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc (exp (-((h / 2) • A))) (exp ((h / 2) • A)), hi, one_mul]

/-! ## C. Rates that are frozen within a trial -/

/-- **`M` trials with frozen rates against the exact process.** `C` is the generator times the
length of the step, `1 + C/M` one trial. In a norm in which probabilities have norm at most one,
the error is at most `‖C‖²/(2M)`, up to a factor `e^{‖C‖/M}`. -/
theorem norm_trials_sub_exp_le (C : 𝔸) {M : ℕ} (hM : M ≠ 0) (h1 : ‖1 + (M : ℝ)⁻¹ • C‖ ≤ 1)
    (h2 : ‖exp ((M : ℝ)⁻¹ • C)‖ ≤ 1) :
    ‖(1 + (M : ℝ)⁻¹ • C) ^ M - exp C‖ ≤ ‖C‖ ^ 2 / (2 * M) * Real.exp (‖C‖ / M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  set X := (M : ℝ)⁻¹ • C with hX
  have nx : ‖X‖ = ‖C‖ / M := by
    rw [hX, norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
  have e : exp C = exp X ^ M := by
    rw [← exp_nsmul', ← Nat.cast_smul_eq_nsmul ℝ, hX, smul_smul, mul_inv_cancel₀ hM'.ne', one_smul]
  have h3 := norm_exp_sub_sum_le X 2
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, inv_one, one_smul, div_one, mul_one] at h3
  have h4 : Real.exp ‖X‖ - (1 + ‖X‖) ≤ ‖X‖ ^ 2 / 2 * Real.exp ‖X‖ := by
    have hr : HasSum (fun k : ℕ => ‖X‖ ^ k / k !) (Real.exp ‖X‖) := by
      rw [Real.exp_eq_exp_ℝ]; exact expSeries_div_hasSum_exp ‖X‖
    have q := hasSum_le (fun k => ?_) ((hasSum_nat_add_iff' 2).2 hr) (hr.mul_left (‖X‖ ^ 2 / 2))
    · simpa [sum_range_succ, Nat.factorial] using q
    · have h5 : (2 * k ! : ℝ) ≤ (k + 2)! := by
        have : 2 ! * k ! ≤ (k + 2)! :=
          Nat.le_of_dvd (Nat.factorial_pos _)
            (mul_comm 2 ! k ! ▸ Nat.factorial_mul_factorial_dvd_factorial_add k 2)
        exact_mod_cast this
      rw [div_mul_div_comm, ← pow_add, add_comm 2 k]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h5
  rw [e]
  refine (norm_pow_sub_pow_le h1 h2 M).trans ?_
  rw [norm_sub_rev]
  calc (M : ℝ) * ‖exp X - (1 + X)‖ ≤ M * (‖X‖ ^ 2 / 2 * Real.exp ‖X‖) :=
        mul_le_mul_of_nonneg_left (h3.trans h4) hM'.le
    _ = _ := by rw [nx]; field_simp

/-- **Frozen rates only shift the times of the events.** The exact process over the step is a
mixture of `m = 0, 1, 2, …` trials with the weights `e^{-M} M^m/m!` of a Poisson law with mean
`M`; the simulation does exactly `M`. -/
theorem hasSum_poisson_trials (C : 𝔸) {M : ℕ} (hM : M ≠ 0) :
    HasSum (fun m : ℕ => (Real.exp (-M) * M ^ m / m !) • (1 + (M : ℝ)⁻¹ • C) ^ m) (exp C) := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  set T := 1 + (M : ℝ)⁻¹ • C with hT
  have hs : HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ • ((M : ℝ) • T) ^ k) (exp ((M : ℝ) • T)) := by
    simpa [expSeries_apply_eq] using expSeries_hasSum_exp (𝕂 := ℝ) ((M : ℝ) • T)
  have e : exp ((M : ℝ) • T) = Real.exp M • exp C := by
    have e1 : (M : ℝ) • T = algebraMap ℝ 𝔸 M + C := by
      rw [hT, smul_add, smul_smul, mul_inv_cancel₀ hM', one_smul, Algebra.algebraMap_eq_smul_one]
    rw [e1, exp_add' (Algebra.commutes _ _), ← algebraMap_exp_comm, Algebra.smul_def,
      Real.exp_eq_exp_ℝ]
  have h := hs.const_smul (Real.exp (-M))
  rw [e, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at h
  refine h.congr_fun fun m => ?_
  rw [smul_pow, smul_smul, smul_smul]
  congr 1
  field_simp

end Algebra

/-- **Frozen rates, for one observable.** `X` is the space of observables, `C` the generator times
the step. Only the size of `C² g` for `g = e^{jC/M} f` counts, `j < M`: how fast the *rate of
change* of the observable changes. For a quantity per atom this need not grow with the number of
atoms, though `‖C‖` does. -/
theorem norm_trials_apply_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Nontrivial X] (C : X →L[ℝ] X) (f : X) {M : ℕ} (hM : M ≠ 0) {c : ℝ}
    (h1 : ‖1 + (M : ℝ)⁻¹ • C‖ ≤ 1)
    (hc : ∀ j < M, ‖C (C ((exp ((M : ℝ)⁻¹ • C) ^ j) f))‖ ≤ c) :
    ‖((1 + (M : ℝ)⁻¹ • C) ^ M) f - exp C f‖ ≤ c / (2 * M) * Real.exp (‖C‖ / M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  set Y := (M : ℝ)⁻¹ • C with hY
  set S := 1 + Y with hS
  set E := exp Y with hE
  have ny : ‖Y‖ = ‖C‖ / M := by
    rw [hY, norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
  have e : exp C = E ^ M := by
    rw [hE, ← exp_nsmul', ← Nat.cast_smul_eq_nsmul ℝ, hY, smul_smul, mul_inv_cancel₀ hM'.ne',
      one_smul]
  have one : ∀ g : X, ‖E g - S g‖ ≤ ‖Y (Y g)‖ / 2 * Real.exp ‖Y‖ := by
    intro g
    have hs : HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ • Y ^ k) E := by
      simpa [expSeries_apply_eq] using expSeries_hasSum_exp (𝕂 := ℝ) Y
    have hg := (hs.mapL (ContinuousLinearMap.apply ℝ X g))
    have h2 := (hasSum_nat_add_iff' 2).2 hg
    have hr : HasSum (fun k : ℕ => ‖Y‖ ^ k / k !) (Real.exp ‖Y‖) := by
      rw [Real.exp_eq_exp_ℝ]; exact expSeries_div_hasSum_exp ‖Y‖
    have h3 := h2.norm_le_of_bounded (hr.mul_left (‖Y (Y g)‖ / 2)) fun k => ?_
    · refine le_trans (le_of_eq ?_) h3
      simp [sum_range_succ, Nat.factorial, hS]
    · have h5 : (2 * k ! : ℝ) ≤ (k + 2)! := by
        have : 2 ! * k ! ≤ (k + 2)! :=
          Nat.le_of_dvd (Nat.factorial_pos _)
            (mul_comm 2 ! k ! ▸ Nat.factorial_mul_factorial_dvd_factorial_add k 2)
        exact_mod_cast this
      have h6 : (Y ^ (k + 2)) g = (Y ^ k) (Y (Y g)) := by rw [pow_add, pow_two]; rfl
      simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply]
      rw [h6, norm_smul, norm_inv, Real.norm_natCast]
      calc ((k + 2)! : ℝ)⁻¹ * ‖(Y ^ k) (Y (Y g))‖ ≤ (2 * k ! : ℝ)⁻¹ * (‖Y‖ ^ k * ‖Y (Y g)‖) := by
            gcongr
            exact ((Y ^ k).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (norm_pow_le Y k) (norm_nonneg _))
        _ = _ := by field_simp
  have two : ∀ j < M, ‖E ((E ^ j) f) - S ((E ^ j) f)‖ ≤ c / (2 * M ^ 2) * Real.exp ‖Y‖ := by
    intro j hj
    refine (one _).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h7 : Y (Y ((E ^ j) f)) = ((M : ℝ)⁻¹ * (M : ℝ)⁻¹) • C (C ((E ^ j) f)) := by
      simp only [hY, ContinuousLinearMap.smul_apply, map_smul, smul_smul]
    rw [h7, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (M : ℝ)⁻¹ * (M : ℝ)⁻¹ * ‖C (C ((E ^ j) f))‖ / 2 ≤ (M : ℝ)⁻¹ * (M : ℝ)⁻¹ * c / 2 := by
          gcongr; exact hc j hj
      _ = _ := by field_simp
  have all : ∀ j ≤ M, ‖(S ^ j) f - (E ^ j) f‖ ≤ j * (c / (2 * M ^ 2) * Real.exp ‖Y‖) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have e1 : (S ^ (j + 1)) f - (E ^ (j + 1)) f =
          S ((S ^ j) f - (E ^ j) f) - (E ((E ^ j) f) - S ((E ^ j) f)) := by
        rw [pow_succ', pow_succ', map_sub]
        simp only [ContinuousLinearMap.mul_apply]
        abel
      rw [e1]
      have h8 : ‖S ((S ^ j) f - (E ^ j) f)‖ ≤ 1 * ‖(S ^ j) f - (E ^ j) f‖ :=
        S.le_of_opNorm_le h1 _
      have h9 := ih (by omega)
      have h10 := two j (by omega)
      refine (norm_sub_le _ _).trans ?_
      push_cast
      linarith
  rw [e, ← ny]
  refine (all M le_rfl).trans (le_of_eq ?_)
  field_simp

/-! ## D. The Runge-Kutta step and the number of atoms -/

/-- One classical Runge-Kutta step of fourth order for `ċ = -i u c`, `z = u h`. -/
noncomputable def rk4 (z : ℝ) : ℂ :=
  1 - Complex.I * z - z ^ 2 / 2 + Complex.I * z ^ 3 / 6 + z ^ 4 / 24

/-- The four stages of the step give this factor. -/
theorem rk4_stages (z : ℝ) (c : ℂ) :
    let f : ℂ → ℂ := fun c => -(Complex.I * z) * c
    let k₁ := f c
    let k₂ := f (c + k₁ / 2)
    let k₃ := f (c + k₂ / 2)
    let k₄ := f (c + k₃)
    c + (k₁ + 2 * k₂ + 2 * k₃ + k₄) / 6 = rk4 z * c := by
  simp only [rk4]
  linear_combination (Complex.I_sq) * (c * (z ^ 2 / 2 - Complex.I * z ^ 3 / 6 +
    z ^ 4 * (Complex.I ^ 2 - 1) / 24))

/-- **Atoms are not conserved**: `|R|² = 1 - z⁶/72 + z⁸/576`. -/
theorem normSq_rk4 (z : ℝ) : Complex.normSq (rk4 z) = 1 - z ^ 6 / 72 + z ^ 8 / 576 := by
  have hr : (rk4 z).re = 1 - z ^ 2 / 2 + z ^ 4 / 24 := by
    simp [rk4, ← Complex.ofReal_pow, Complex.div_re]
  have hi : (rk4 z).im = -z + z ^ 3 / 6 := by
    simp [rk4, ← Complex.ofReal_pow, Complex.div_im]
  rw [Complex.normSq_apply, hr, hi]
  ring

/-- The step loses atoms for `0 < z² < 8`. -/
theorem rk4_normSq_lt {z : ℝ} (h0 : z ≠ 0) (h : z ^ 2 < 8) : Complex.normSq (rk4 z) < 1 := by
  have h1 : 0 < z ^ 2 := by positivity
  have h2 : 0 < z ^ 6 := by positivity
  rw [normSq_rk4]
  nlinarith [mul_pos h2 (sub_pos.2 h)]

end PhyslibColdAtoms.Simulation
