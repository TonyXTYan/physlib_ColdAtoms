/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.RadialWave

/-!
# The radial equation with angular momentum

## Overview

For two atoms with `l` units of relative angular momentum the relative wave is `r^l v(r)` times a
function of the direction, and `v` obeys `v'' + (2l + 2)/r v' = W v`, that is `(rᵈv')' = rᵈ W v` with
`d = 2l + 2`. The usual radial function is `u = r^{l+1} v` with `u'' = (l(l+1)/r² + W)u`; the
centrifugal term has no bound at the origin, but `v` is as tame there as an s-wave. This file solves
the equation for `v` in the integrated form

`v(r) = f₀(r) + ∫_c^r t⁻ᵈ ∫_c^t sᵈ W(s) v(s) ds dt`,

for every power `d`, a measurable and bounded `W` and `r ≥ c ≥ 0`. The function `f₀` holds the
initial data: `f₀ = 1` for the regular wave without a core, and `f₀ = ∫_c^r t⁻ᵈ dt` for a wave that
vanishes at a core. The p-wave has `d = 4`.

## Key results

* `regWave`, `regWave_eq` : **existence**, by the series of repeated integrals.
* `regWave_unique` : **uniqueness** among continuous functions.
* `exists_regWave_sub_le` : the wave and `r⁴v'` depend continuously on `W`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval Nat

variable {W W₁ W₂ v v₁ v₂ f₀ : ℝ → ℝ} {M c : ℝ} {d : ℕ}

/-! ## A. One integration of the equation -/

/-- `∫_c^r sᵈ W v ds`, the change of `rᵈv'`. -/
noncomputable def gained (d : ℕ) (W v : ℝ → ℝ) (c r : ℝ) : ℝ := ∫ s in c..r, s ^ d * (W s * v s)

/-- `t⁻ᵈ ∫_c^t sᵈ W v ds` for `t ≥ c`, and zero before. -/
noncomputable def gainSlope (d : ℕ) (W v : ℝ → ℝ) (c t : ℝ) : ℝ :=
  gained d W v c (max t c) / max t c ^ d

lemma intervalIntegrable_gained (hW : BoundedBy W M) (hv : Continuous v) (a b : ℝ) :
    IntervalIntegrable (fun s => s ^ d * (W s * v s)) volume a b := by
  have := hW.intervalIntegrable_mul (f := fun s => s ^ d * v s) (by fun_prop) a b
  refine this.congr fun s _ => ?_
  ring

lemma continuous_gained (hW : BoundedBy W M) (hv : Continuous v) (c : ℝ) :
    Continuous (gained d W v c) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_gained hW hv) c

@[simp] lemma gained_self (W v : ℝ → ℝ) (c : ℝ) : gained d W v c c = 0 := by simp [gained]

lemma gainSlope_of_le (W v : ℝ → ℝ) {c t : ℝ} (ht : t ≤ c) : gainSlope d W v c t = 0 := by
  rw [gainSlope, max_eq_right ht, gained_self, zero_div]

lemma gainSlope_of_ge (W v : ℝ → ℝ) {c t : ℝ} (ht : c ≤ t) :
    gainSlope d W v c t = gained d W v c t / t ^ d := by
  rw [gainSlope, max_eq_left ht]

/-- How the gain changes with the potential and the wave. -/
lemma abs_gained_sub_le (hW₁ : BoundedBy W₁ M) (hW₂ : BoundedBy W₂ M) {η : ℝ}
    (hη : ∀ s, |W₁ s - W₂ s| ≤ η) (h₁ : Continuous v₁) (h₂ : Continuous v₂) (hc : 0 ≤ c) {t : ℝ}
    (ht : c ≤ t) : |gained d W₁ v₁ c t - gained d W₂ v₂ c t| ≤
      (∫ s in c..t, (M * |v₁ s - v₂ s| + η * |v₂ s|)) * t ^ d := by
  rw [gained, gained, ← intervalIntegral.integral_sub (intervalIntegrable_gained hW₁ h₁ _ _)
    (intervalIntegrable_gained hW₂ h₂ _ _), ← Real.norm_eq_abs,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs => ?_)
    ((by fun_prop : Continuous fun s =>
      (M * |v₁ s - v₂ s| + η * |v₂ s|) * t ^ d).intervalIntegrable _ _)
  have hs0 : 0 ≤ s := hc.trans hs.1.le
  have e : s ^ d * (W₁ s * v₁ s) - s ^ d * (W₂ s * v₂ s) =
      s ^ d * (W₁ s * (v₁ s - v₂ s) + (W₁ s - W₂ s) * v₂ s) := by ring
  rw [e, norm_mul, Real.norm_of_nonneg (by positivity), mul_comm]
  refine mul_le_mul ?_ (by gcongr; exact hs.2) (by positivity) ?_
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hW₁.abs_le s) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hη s) (abs_nonneg _))
  · have := hW₁.nonneg
    have := (abs_nonneg _).trans (hη s)
    positivity

lemma abs_gainSlope_sub_le (hW₁ : BoundedBy W₁ M) (hW₂ : BoundedBy W₂ M) {η : ℝ}
    (hη : ∀ s, |W₁ s - W₂ s| ≤ η) (h₁ : Continuous v₁) (h₂ : Continuous v₂) (hc : 0 ≤ c) {t : ℝ}
    (ht : c ≤ t) : |gainSlope d W₁ v₁ c t - gainSlope d W₂ v₂ c t| ≤
      ∫ s in c..t, (M * |v₁ s - v₂ s| + η * |v₂ s|) := by
  rw [gainSlope_of_ge _ _ ht, gainSlope_of_ge _ _ ht, ← sub_div]
  rcases (hc.trans ht).eq_or_lt with h0 | h0
  · have : c = t := le_antisymm ht (h0 ▸ hc)
    subst this
    simp
  · rw [abs_div, abs_of_pos (pow_pos h0 d), div_le_iff₀ (pow_pos h0 d)]
    exact abs_gained_sub_le hW₁ hW₂ hη h₁ h₂ hc ht

lemma abs_gainSlope_le (hW : BoundedBy W M) (hv : Continuous v) (hc : 0 ≤ c) {t : ℝ} (ht : c ≤ t) :
    |gainSlope d W v c t| ≤ ∫ s in c..t, M * |v s| := by
  have h := abs_gainSlope_sub_le (d := d) (v₂ := fun _ => 0) hW hW (η := 0) (by simp) hv continuous_const hc
    ht
  simpa [gainSlope, gained] using h

lemma continuous_gainSlope (hW : BoundedBy W M) (hv : Continuous v) (hc : 0 ≤ c) :
    Continuous (gainSlope d W v c) := by
  have hm : Continuous fun t : ℝ => max t c := by fun_prop
  refine continuous_iff_continuousAt.2 fun t => ?_
  rcases (hc.trans (le_max_right t c)).eq_or_lt with h0 | h0
  · -- at the origin
    have hc0 : c = 0 := le_antisymm (h0 ▸ le_max_right t c) hc
    have ht0 : t ≤ c := hc0 ▸ h0 ▸ le_max_left t c
    have hJ : Continuous fun x => ∫ s in c..max x c, M * |v s| :=
      (intervalIntegral.continuous_primitive (fun a b =>
        (by fun_prop : Continuous fun s => M * |v s|).intervalIntegrable a b) c).comp hm
    rw [ContinuousAt, gainSlope_of_le _ _ ht0]
    refine squeeze_zero_norm (fun x => ?_) (a := fun x => ∫ s in c..max x c, M * |v s|) ?_
    · rcases le_total c x with h | h
      · rw [max_eq_left h]; exact abs_gainSlope_le hW hv hc h
      · rw [gainSlope_of_le _ _ h, max_eq_right h]; simp
    · have := hJ.tendsto t
      rwa [max_eq_right ht0, intervalIntegral.integral_same] at this
  · exact (((continuous_gained hW hv c).comp hm).continuousAt).div
      ((hm.pow d).continuousAt) (pow_pos h0 d).ne'

/-! ## B. Existence -/

/-- Terms of the wave: `f₀`, then repeated integrals. -/
noncomputable def regTerm (d : ℕ) (W : ℝ → ℝ) (c : ℝ) (f₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f₀
  | n + 1 => fun r => ∫ t in c..r, gainSlope d W (regTerm d W c f₀ n) c t

/-- The solution with the initial data `f₀`. -/
noncomputable def regWave (d : ℕ) (W : ℝ → ℝ) (c : ℝ) (f₀ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∑' n, regTerm d W c f₀ n r

lemma continuous_regTerm (hW : BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) (n : ℕ) :
    Continuous (regTerm d W c f₀ n) := by
  induction n with
  | zero => exact hf₀
  | succ n ih =>
    exact intervalIntegral.continuous_primitive
      (fun a b => (continuous_gainSlope hW ih hc).intervalIntegrable a b) c

lemma integral_sub_pow (c r : ℝ) (k : ℕ) :
    ∫ t in c..r, (t - c) ^ k = (r - c) ^ (k + 1) / (k + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ k) c, integral_pow]
  simp

lemma regTerm_succ_of_le {r : ℝ} (hr : r ≤ c) (n : ℕ) : regTerm d W c f₀ (n + 1) r = 0 := by
  change ∫ t in c..r, gainSlope d W (regTerm d W c f₀ n) c t = 0
  rw [intervalIntegral.integral_symm, neg_eq_zero]
  refine intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht => ?_)
  rw [uIoc_of_le hr] at ht
  exact gainSlope_of_le _ _ ht.2

lemma abs_regTerm_le (hW : BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) {B L : ℝ}
    (hB : ∀ r ∈ Icc c L, |f₀ r| ≤ B) (n : ℕ) : ∀ r ∈ Icc c L,
      |regTerm d W c f₀ n r| ≤ B * M ^ n / n ! * (r - c) ^ (2 * n) := by
  have hM := hW.nonneg
  induction n with
  | zero => intro r hr; simpa [regTerm] using hB r hr
  | succ n ih =>
    intro r hr
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB r hr)
    set K := B * M ^ n / n ! with hK
    have hK0 : 0 ≤ K := by positivity
    have h1 : ∀ t ∈ Ioc c r,
        ‖gainSlope d W (regTerm d W c f₀ n) c t‖ ≤ M * K * (t - c) ^ (2 * n + 1) := by
      intro t ht
      refine (abs_gainSlope_le hW (continuous_regTerm hW hf₀ hc n) hc ht.1.le).trans ?_
      calc ∫ s in c..t, M * |regTerm d W c f₀ n s| ≤ ∫ s in c..t, M * K * (s - c) ^ (2 * n) := by
            refine intervalIntegral.integral_mono_on ht.1.le
              ((continuous_const.mul (continuous_regTerm hW hf₀ hc n).abs).intervalIntegrable _ _)
              ((by fun_prop : Continuous fun s =>
                M * K * (s - c) ^ (2 * n)).intervalIntegrable _ _) fun s hs => ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (ih s ⟨hs.1, hs.2.trans (ht.2.trans hr.2)⟩) hM
        _ = M * K * ((t - c) ^ (2 * n + 1) / ((2 * n : ℕ) + 1)) := by
            rw [intervalIntegral.integral_const_mul, integral_sub_pow]
        _ ≤ _ := by
            have ht0 : 0 ≤ t - c := sub_nonneg.2 ht.1.le
            gcongr
            refine div_le_self (by positivity) ?_
            have : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
    have h2 : ‖∫ t in c..r, gainSlope d W (regTerm d W c f₀ n) c t‖ ≤
        ∫ t in c..r, M * K * (t - c) ^ (2 * n + 1) :=
      intervalIntegral.norm_integral_le_of_norm_le hr.1 (ae_of_all _ h1)
      ((by fun_prop : Continuous fun t : ℝ =>
        M * K * (t - c) ^ (2 * n + 1)).intervalIntegrable _ _)
    refine h2.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_sub_pow, hK, Nat.factorial_succ]
    have hr0 : 0 ≤ r - c := sub_nonneg.2 hr.1
    have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
    push_cast
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    calc M * (B * M ^ n / n !) * ((r - c) ^ (2 * n + 1 + 1) / (2 * n + 1 + 1))
        = B * M ^ (n + 1) / ((2 * n + 1 + 1) * n !) * (r - c) ^ (2 * n + 1 + 1) := by
          field_simp
          ring
      _ ≤ _ := by
          gcongr
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
          linarith

/-- Bounds of all terms on `|r - c| ≤ L`. -/
lemma exists_regTerm_bound (hW : BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) (L : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ n r, |r - c| ≤ L → |regTerm d W c f₀ n r| ≤ B * ((M * L ^ 2) ^ n / n !) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := c - L) (b := c + L)).exists_bound_of_continuousOn
    hf₀.continuousOn
  have hM := hW.nonneg
  refine ⟨max B 0, le_max_right _ _, fun n r hr => ?_⟩
  have hL : 0 ≤ L := (abs_nonneg _).trans hr
  have hr' := abs_le.1 hr
  have hBr : ∀ r ∈ Icc (c - L) (c + L), |f₀ r| ≤ max B 0 := fun r hr =>
    (hB r hr).trans (le_max_left _ _)
  rcases le_total c r with h | h
  · refine (abs_regTerm_le hW hf₀ hc (L := c + L)
      (fun r hr => hBr r ⟨by linarith [hr.1], hr.2⟩) n r ⟨h, by linarith⟩).trans ?_
    have h0 : 0 ≤ r - c := sub_nonneg.2 h
    have h1 : r - c ≤ L := by linarith
    calc max B 0 * M ^ n / n ! * (r - c) ^ (2 * n) ≤ max B 0 * M ^ n / n ! * L ^ (2 * n) := by
          gcongr
      _ = _ := by rw [mul_pow, pow_mul]; ring
  · cases n with
    | zero => simpa [regTerm] using hBr r ⟨by linarith, by linarith⟩
    | succ n =>
      rw [regTerm_succ_of_le h, abs_zero]
      positivity

lemma summable_regBound (B x : ℝ) : Summable fun n : ℕ => B * (x ^ n / n !) :=
  (Real.summable_pow_div_factorial x).mul_left B

lemma hasSum_regTerm (hW : BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) (r : ℝ) :
    HasSum (fun n => regTerm d W c f₀ n r) (regWave d W c f₀ r) := by
  obtain ⟨B, -, hB⟩ := exists_regTerm_bound hW hf₀ hc |r - c|
  exact (Summable.of_norm_bounded (summable_regBound B _) fun n => hB n r le_rfl).hasSum

lemma continuous_regWave (hW : BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) :
    Continuous (regWave d W c f₀) := by
  refine continuous_iff_continuousAt.2 fun r => ?_
  obtain ⟨B, -, hB⟩ := exists_regTerm_bound hW hf₀ hc (|r - c| + 1)
  have h : ContinuousOn (regWave d W c f₀) (Metric.closedBall c (|r - c| + 1)) :=
    continuousOn_tsum (fun n => (continuous_regTerm hW hf₀ hc n).continuousOn)
      (summable_regBound B _) fun n x hx => hB n x (by simpa [Real.dist_eq] using hx)
  refine h.continuousAt (mem_of_superset (Metric.ball_mem_nhds r one_pos) fun x hx => ?_)
  have h1 := abs_sub_le x r c
  simp only [Metric.mem_ball, Real.dist_eq, Metric.mem_closedBall] at hx ⊢
  linarith

lemma hasSum_gainSlope (hW : BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) (t : ℝ) :
    HasSum (fun n => gainSlope d W (regTerm d W c f₀ n) c t) (gainSlope d W (regWave d W c f₀) c t) := by
  obtain ⟨B, hB0, hB⟩ := exists_regTerm_bound hW hf₀ hc (max t c - c)
  have hm : c ≤ max t c := le_max_right _ _
  have hM := hW.nonneg
  have h : HasSum (fun n => gained d W (regTerm d W c f₀ n) c (max t c))
      (gained d W (regWave d W c f₀) c (max t c)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => max t c ^ d * M * B * ((M * (max t c - c) ^ 2) ^ n / n !))
      (fun n => ((measurable_id.pow_const d).mul (hW.meas.mul
        (continuous_regTerm hW hf₀ hc n).measurable)).aestronglyMeasurable)
      (fun n => ae_of_all _ fun s hs => ?_)
      (ae_of_all _ fun s _ => summable_regBound _ _) intervalIntegrable_const
      (ae_of_all _ fun s _ => ((hasSum_regTerm hW hf₀ hc s).mul_left _).mul_left _)
    rw [uIoc_of_le hm] at hs
    have hs0 : 0 ≤ s := hc.trans hs.1.le
    have h1 := hB n s (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ s ^ d), mul_assoc, mul_assoc]
    refine mul_le_mul (by gcongr; exact hs.2) ?_ (by positivity) (by positivity)
    exact mul_le_mul (hW.abs_le s) h1 (abs_nonneg _) hM
  exact h.div_const _

/-- **Existence.** `regWave d W c f₀` solves the integrated equation. -/
theorem regWave_eq (hW : BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) (r : ℝ) :
    regWave d W c f₀ r = f₀ r + ∫ t in c..r, gainSlope d W (regWave d W c f₀) c t := by
  have hM := hW.nonneg
  obtain ⟨B, hB0, hB⟩ := exists_regTerm_bound hW hf₀ hc |r - c|
  have h1 : HasSum (fun n => regTerm d W c f₀ (n + 1) r)
      (∫ t in c..r, gainSlope d W (regWave d W c f₀) c t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => |r - c| * M * B * ((M * |r - c| ^ 2) ^ n / n !))
      (fun n => (continuous_gainSlope hW (continuous_regTerm hW hf₀ hc n)
        hc).aestronglyMeasurable)
      (fun n => ae_of_all _ fun t ht => ?_)
      (ae_of_all _ fun s _ => summable_regBound _ _) intervalIntegrable_const
      (ae_of_all _ fun s _ => hasSum_gainSlope hW hf₀ hc s)
    have ht' := abs_sub_le_of_mem_uIoc ht
    rcases le_total c t with h | h
    · refine (abs_gainSlope_le hW (continuous_regTerm hW hf₀ hc n) hc h).trans ?_
      have h2 : ∀ s ∈ Ι c t, ‖M * |regTerm d W c f₀ n s|‖ ≤
          M * (B * ((M * |r - c| ^ 2) ^ n / n !)) := fun s hs => by
        rw [norm_mul, Real.norm_of_nonneg hM, norm_abs_eq_norm]
        exact mul_le_mul_of_nonneg_left (hB n s ((abs_sub_le_of_mem_uIoc hs).trans ht')) hM
      refine (le_abs_self _).trans
        ((intervalIntegral.norm_integral_le_of_norm_le_const h2).trans ?_)
      calc M * (B * ((M * |r - c| ^ 2) ^ n / n !)) * |t - c|
          ≤ M * (B * ((M * |r - c| ^ 2) ^ n / n !)) * |r - c| := by gcongr
        _ = _ := by ring
    · rw [gainSlope_of_le _ _ h, norm_zero]
      positivity
  have h2 := (hasSum_nat_add_iff' (f := fun n => regTerm d W c f₀ n r) 1).2
    (hasSum_regTerm hW hf₀ hc r)
  have h3 := h1.unique h2
  simp only [Finset.range_one, Finset.sum_singleton, regTerm] at h3
  linarith

/-! ## C. Uniqueness and dependence on the potential -/

/-- Two solutions with the same initial data for potentials that differ by at most `η` differ by at
most `(L-c)²ηN e^{(L-c)²M}` on `[c, L]`, where `N` bounds the second one. -/
theorem abs_sub_le_of_regular (hW₁ : BoundedBy W₁ M) (hW₂ : BoundedBy W₂ M) {η : ℝ}
    (hη : ∀ s, |W₁ s - W₂ s| ≤ η) (h₁ : Continuous v₁) (h₂ : Continuous v₂) (hc : 0 ≤ c)
    (e₁ : ∀ r, c ≤ r → v₁ r = f₀ r + ∫ t in c..r, gainSlope d W₁ v₁ c t)
    (e₂ : ∀ r, c ≤ r → v₂ r = f₀ r + ∫ t in c..r, gainSlope d W₂ v₂ c t) {L N : ℝ}
    (hN : ∀ r ∈ Icc c L, |v₂ r| ≤ N) {r : ℝ} (hr : r ∈ Icc c L) :
    |v₁ r - v₂ r| ≤ (L - c) ^ 2 * (η * N) * Real.exp ((L - c) * M * (r - c)) := by
  have hM := hW₁.nonneg
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0)
  have hLc : 0 ≤ L - c := sub_nonneg.2 (hr.1.trans hr.2)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN r hr)
  have cd : Continuous fun s => |v₁ s - v₂ s| := (h₁.sub h₂).abs
  refine le_mul_exp_of_le_integral (f := fun r => |v₁ r - v₂ r|) cd (by positivity)
    (fun x hx => ?_) hr
  set J := ∫ s in c..x, |v₁ s - v₂ s|
  have hxL : x - c ≤ L - c := by linarith [hx.2]
  -- a bound of the difference of the slopes that does not depend on the point
  have h1 : ∀ t ∈ Ι c x,
      ‖gainSlope d W₁ v₁ c t - gainSlope d W₂ v₂ c t‖ ≤ M * J + (L - c) * (η * N) := by
    intro t ht
    rw [uIoc_of_le hx.1] at ht
    refine (abs_gainSlope_sub_le hW₁ hW₂ hη h₁ h₂ hc ht.1.le).trans ?_
    calc ∫ s in c..t, (M * |v₁ s - v₂ s| + η * |v₂ s|)
        ≤ ∫ s in c..x, (M * |v₁ s - v₂ s| + η * |v₂ s|) := by
          refine intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2
            (ae_of_all _ fun s => by positivity)
            ((by fun_prop : Continuous fun s =>
              M * |v₁ s - v₂ s| + η * |v₂ s|).intervalIntegrable _ _)
      _ ≤ ∫ s in c..x, (M * |v₁ s - v₂ s| + η * N) := by
          refine intervalIntegral.integral_mono_on hx.1
            ((by fun_prop : Continuous fun s =>
              M * |v₁ s - v₂ s| + η * |v₂ s|).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun s =>
              M * |v₁ s - v₂ s| + η * N).intervalIntegrable _ _) fun s hs => ?_
          have := hN s ⟨hs.1, hs.2.trans hx.2⟩
          gcongr
      _ = M * J + (x - c) * (η * N) := by
          rw [intervalIntegral.integral_add ((cd.const_mul M).intervalIntegrable _ _)
            intervalIntegrable_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := by gcongr
  have h2 : v₁ x - v₂ x = ∫ t in c..x, (gainSlope d W₁ v₁ c t - gainSlope d W₂ v₂ c t) := by
    rw [intervalIntegral.integral_sub ((continuous_gainSlope hW₁ h₁ hc).intervalIntegrable _ _)
      ((continuous_gainSlope hW₂ h₂ hc).intervalIntegrable _ _), e₁ x hx.1, e₂ x hx.1]
    ring
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hx.1 fun _ _ => abs_nonneg _
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  rw [← h2, abs_of_nonneg (sub_nonneg.2 hx.1)] at h3
  refine h3.trans ?_
  calc (M * J + (L - c) * (η * N)) * (x - c) ≤ (M * J + (L - c) * (η * N)) * (L - c) := by gcongr
    _ = _ := by ring

/-- **Uniqueness**: the integrated equation has only one continuous solution for `r ≥ c`. -/
theorem regWave_unique (hW : BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) (hv : Continuous v)
    (h : ∀ r, c ≤ r → v r = f₀ r + ∫ t in c..r, gainSlope d W v c t) {r : ℝ} (hr : c ≤ r) :
    v r = regWave d W c f₀ r := by
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := c) (b := r)).exists_bound_of_continuousOn
    (continuous_regWave hW hf₀ hc).continuousOn
  have := abs_sub_le_of_regular hW hW (η := 0) (by simp) hv (continuous_regWave hW hf₀ hc) hc h
    (fun r _ => regWave_eq hW hf₀ hc r) hN (right_mem_Icc.2 hr)
  rw [zero_mul, mul_zero, zero_mul] at this
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))

/-- **Continuous dependence on the potential**: at a fixed `r`, wave and gain change by at most a
constant times `η` when `W` changes by `η`. The constant depends on `W₂`, `M`, `c`, `r`, `f₀`. -/
theorem exists_regWave_sub_le (hW₂ : BoundedBy W₂ M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) {r : ℝ}
    (hr : c ≤ r) : ∃ C, 0 ≤ C ∧ ∀ W₁ η, BoundedBy W₁ M → (∀ s, |W₁ s - W₂ s| ≤ η) →
      |regWave d W₁ c f₀ r - regWave d W₂ c f₀ r| ≤ η * C ∧
        |gained d W₁ (regWave d W₁ c f₀) c r - gained d W₂ (regWave d W₂ c f₀) c r| ≤ η * C := by
  have hM := hW₂.nonneg
  have c2 := continuous_regWave (d := d) hW₂ hf₀ hc
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := c) (b := r)).exists_bound_of_continuousOn c2.continuousOn
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN r (right_mem_Icc.2 hr))
  have hrc : 0 ≤ r - c := sub_nonneg.2 hr
  have hr0 : 0 ≤ r := hc.trans hr
  set D := (r - c) ^ 2 * N * Real.exp ((r - c) * M * (r - c)) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D + (M * D + N) * (r - c) * r ^ d, by positivity, fun W₁ η hW₁ hη => ?_⟩
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0)
  have c1 := continuous_regWave (d := d) hW₁ hf₀ hc
  have h1 : ∀ x ∈ Icc c r, |regWave d W₁ c f₀ x - regWave d W₂ c f₀ x| ≤ η * D := fun x hx => by
    refine (abs_sub_le_of_regular hW₁ hW₂ hη c1 c2 hc (fun r _ => regWave_eq hW₁ hf₀ hc r)
      (fun r _ => regWave_eq hW₂ hf₀ hc r) hN hx).trans ?_
    calc (r - c) ^ 2 * (η * N) * Real.exp ((r - c) * M * (x - c))
        ≤ (r - c) ^ 2 * (η * N) * Real.exp ((r - c) * M * (r - c)) := by
          gcongr; exact hx.2
      _ = _ := by rw [hD]; ring
  constructor
  · refine (h1 r (right_mem_Icc.2 hr)).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · refine (abs_gained_sub_le hW₁ hW₂ hη c1 c2 hc hr).trans ?_
    have h2 : ∫ s in c..r, (M * |regWave d W₁ c f₀ s - regWave d W₂ c f₀ s| + η * |regWave d W₂ c f₀ s|) ≤
        ∫ _ in c..r, (M * (η * D) + η * N) := by
      refine intervalIntegral.integral_mono_on hr
        ((by fun_prop : Continuous fun s => M * |regWave d W₁ c f₀ s - regWave d W₂ c f₀ s| +
          η * |regWave d W₂ c f₀ s|).intervalIntegrable _ _) intervalIntegrable_const fun s hs => ?_
      have a1 := h1 s hs
      have a2 : |regWave d W₂ c f₀ s| ≤ N := hN s hs
      gcongr
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    calc _ ≤ (r - c) * (M * (η * D) + η * N) * r ^ d := by gcongr
      _ = η * ((M * D + N) * (r - c) * r ^ d) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hD0

end PhyslibColdAtoms.Scattering
