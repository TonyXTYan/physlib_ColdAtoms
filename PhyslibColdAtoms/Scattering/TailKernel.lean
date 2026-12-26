/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TwoSlopes

/-!
# The potential far out times a function of `kr`

## Overview

Along the tail the free waves enter as `U(r) q(kr)`, where `q` is a product of two of them. Each slope in `k` brings a factor
`r`, and with `|U| ≤ D/r⁶` two of them leave an integrable function.

## Key results

* `kern` : a function as an element of the integrable functions beyond `a`.
* `kernel_slopes` : **`U(r) q(kr)` is a smooth function of `k`** with values in the integrable functions, with the bound `QD/a⁵`
  and the scale `a`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Asymptotics
open scoped Topology

variable {a D x₀ k₀ : ℝ} {U : ℝ → ℝ}

/-- A function as an element of the integrable functions beyond `a`. -/
noncomputable def kern (a : ℝ) (F : ℝ → ℝ) : Lp ℝ 1 (volume.restrict (Ioi a)) :=
  open Classical in if h : Integrable F (volume.restrict (Ioi a)) then h.toL1 F else 0

lemma kern_eq {F : ℝ → ℝ} (h : IntegrableOn F (Ioi a)) : kern a F = Integrable.toL1 F h.integrable := by rw [kern, dite_eq_left h.integrable]

lemma kern_coe {F : ℝ → ℝ} (h : IntegrableOn F (Ioi a)) : ∀ᵐ s ∂volume.restrict (Ioi a), kern a F s = F s := by
  rw [kern_eq h]; exact Integrable.coeFn_toL1 h.integrable

lemma norm_kern_le {F G : ℝ → ℝ} (h : IntegrableOn F (Ioi a)) (hG : IntegrableOn G (Ioi a)) (hFG : ∀ s, a < s → |F s| ≤ G s) :
    ‖kern a F‖ ≤ ∫ s in Ioi a, G s := by
  rw [kern_eq h, L1.norm_of_fun_eq_integral_norm]
  exact setIntegral_mono_on h.norm hG measurableSet_Ioi fun s hs => hFG s hs

/-- The potential times a power of the distance times a function of `kr`. -/
def piece (U : ℝ → ℝ) (j : ℕ) (f : ℝ → ℝ) (k s : ℝ) : ℝ := U s * s ^ j * f (k * s)

/-- `∫_a^∞ s^j/s⁶ ds ≤ a^j/a⁵`. -/
lemma integral_pow_div_six (ha : 0 < a) {j : ℕ} (hj : j ≤ 3) : IntegrableOn (fun s : ℝ => s ^ j / s ^ 6) (Ioi a) ∧
    ∫ s in Ioi a, s ^ j / s ^ 6 ≤ a ^ j / a ^ 5 := by
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  have e : ∀ s ∈ Ioi a, s ^ ((j : ℝ) - 6) = s ^ j / s ^ 6 := fun s hs => by
    have h0 : 0 < s := ha.trans hs
    rw [Real.rpow_sub h0, Real.rpow_natCast]
    norm_cast
  have h1 := integrableOn_Ioi_rpow_of_lt (a := (j : ℝ) - 6) (by linarith) ha
  refine ⟨h1.congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt (by linarith) ha]
  have e2 : a ^ ((j : ℝ) - 6 + 1) = a ^ j / a ^ 5 := by
    rw [show (j : ℝ) - 6 + 1 = j - 5 by ring, Real.rpow_sub ha, Real.rpow_natCast]
    norm_cast
  rw [e2, neg_div, ← div_neg]
  exact div_le_self (by positivity) (by linarith)

section Bounds

variable (hU : Measurable U) (ha : 0 < a) (hD : ∀ s, a < s → |U s| ≤ D / s ^ 6)
include hU ha hD

omit hU in
lemma piece_le {j : ℕ} {f : ℝ → ℝ} {Q k : ℝ} (hf : ∀ x, k * a < x → |f x| ≤ Q) (hk : 0 < k) {s : ℝ} (hs : a < s) :
    |piece U j f k s| ≤ Q * D * (s ^ j / s ^ 6) := by
  have hs0 : 0 < s := ha.trans hs
  have h1 := hf (k * s) (mul_lt_mul_of_pos_left hs hk)
  rw [piece, abs_mul, abs_mul, abs_of_pos (pow_pos hs0 j)]
  calc |U s| * s ^ j * |f (k * s)| ≤ D / s ^ 6 * s ^ j * Q :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hD s hs) (by positivity)) h1 (abs_nonneg _)
          (mul_nonneg ((abs_nonneg _).trans (hD s hs)) (by positivity))
    _ = _ := by ring

lemma integrable_piece {j : ℕ} (hj : j ≤ 3) {f : ℝ → ℝ} {Q k : ℝ} (hf : ∀ x, k * a < x → |f x| ≤ Q) (hk : 0 < k)
    (hc : ContinuousOn f (Ioi 0)) : IntegrableOn (piece U j f k) (Ioi a) := by
  refine Integrable.mono' ((integral_pow_div_six ha hj).1.const_mul (Q * D)) ?_
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => piece_le ha hD hf hk hs)
  refine ((hU.mul (measurable_id.pow_const j)).aestronglyMeasurable).mul (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
  exact hc.comp (by fun_prop) fun s hs => mul_pos hk (ha.trans hs)

/-- **The slope in `k`**: one more power of the distance, and the slope of the function. -/
lemma hasDerivAt_kern_piece {j : ℕ} (hj : j ≤ 1) {f f' f'' : ℝ → ℝ} {Q : ℝ} (h1 : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (h2 : ∀ x, 0 < x → HasDerivAt f' (f'' x) x) (hx₀ : 0 < x₀) (b0 : ∀ x, x₀ < x → |f x| ≤ Q) (b1 : ∀ x, x₀ < x → |f' x| ≤ Q)
    (b2 : ∀ x, x₀ < x → |f'' x| ≤ Q) {k : ℝ} (hk : x₀ / a < k) :
    HasDerivAt (fun k => kern a (piece U j f k)) (kern a (piece U (j + 1) f' k)) k := by
  have hka : ∀ {k}, x₀ / a < k → x₀ < k * a ∧ 0 < k := fun h => ⟨(div_lt_iff₀ ha).1 h, (div_pos hx₀ ha).trans h⟩
  have i0 : ∀ {k}, x₀ / a < k → IntegrableOn (piece U j f k) (Ioi a) := fun h =>
    integrable_piece hU ha hD (by lia) (fun x hx => b0 x ((hka h).1.trans hx)) (hka h).2 fun x hx =>
      (h1 x hx).continuousAt.continuousWithinAt
  have i1 : IntegrableOn (piece U (j + 1) f' k) (Ioi a) :=
    integrable_piece hU ha hD (by lia) (fun x hx => b1 x ((hka hk).1.trans hx)) (hka hk).2 fun x hx =>
      (h2 x hx).continuousAt.continuousWithinAt
  obtain ⟨p1, -⟩ := integral_pow_div_six ha (j := j + 2) (by lia)
  set C := ∫ s in Ioi a, Q * D * (s ^ (j + 2) / s ^ 6) with hC
  have key : ∀ y, x₀ / a < y → ‖kern a (piece U j f y) - kern a (piece U j f k) - (y - k) • kern a (piece U (j + 1) f' k)‖ ≤
      C * (y - k) ^ 2 := fun y hy => by
    have i2 : IntegrableOn (fun s => piece U j f y s - piece U j f k s - (y - k) * piece U (j + 1) f' k s) (Ioi a) :=
      ((i0 hy).sub (i0 hk)).sub (i1.const_mul _)
    have e : kern a (piece U j f y) - kern a (piece U j f k) - (y - k) • kern a (piece U (j + 1) f' k) =
        kern a fun s => piece U j f y s - piece U j f k s - (y - k) * piece U (j + 1) f' k s := by
      rw [kern_eq (i0 hy), kern_eq (i0 hk), kern_eq i1, kern_eq i2]
      rfl
    rw [e, hC, ← integral_mul_const]
    refine norm_kern_le i2 ((p1.const_mul (Q * D)).mul_const _) fun s hs => ?_
    have hs0 : 0 < s := ha.trans hs
    have hlin : ∀ k, HasDerivAt (fun k : ℝ => k * s) s k := fun k => by simpa using (hasDerivAt_id' k).mul_const s
    have hks : ∀ k ∈ Ioi (x₀ / a), x₀ < k * s := fun k hk =>
      (hka hk).1.trans (mul_lt_mul_of_pos_left hs (hka hk).2)
    have h3 := norm_sub_tangent_le (f := fun k => f (k * s)) (g := fun k => f' (k * s) * s) (h := fun k => f'' (k * s) * s * s)
      (convex_Ioi (x₀ / a)) (fun k hk => (h1 _ (hx₀.trans (hks k hk))).comp k (hlin k))
      (fun k hk => ((h2 _ (hx₀.trans (hks k hk))).comp k (hlin k)).mul_const s) (C := Q * s * s) (fun k hk => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs0]
        have := b2 _ (hks k hk)
        gcongr) hk hy
    rw [Real.norm_eq_abs, smul_eq_mul] at h3
    have e3 : piece U j f y s - piece U j f k s - (y - k) * piece U (j + 1) f' k s =
        U s * s ^ j * (f (y * s) - f (k * s) - (y - k) * (f' (k * s) * s)) := by
      simp only [piece]; ring
    rw [e3, abs_mul, abs_mul, abs_of_pos (pow_pos hs0 j)]
    calc |U s| * s ^ j * |f (y * s) - f (k * s) - (y - k) * (f' (k * s) * s)| ≤
          D / s ^ 6 * s ^ j * (Q * s * s * (y - k) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hD s hs) (by positivity)) h3 (abs_nonneg _)
            (mul_nonneg ((abs_nonneg _).trans (hD s hs)) (by positivity))
      _ = _ := by ring
  rw [hasDerivAt_iff_isLittleO]
  have h4 : (fun y => kern a (piece U j f y) - kern a (piece U j f k) - (y - k) • kern a (piece U (j + 1) f' k)) =O[𝓝 k]
      fun y => (y - k) ^ 2 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [Ioi_mem_nhds hk] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact key y hy
  refine h4.trans_isLittleO ?_
  have h5 := (isLittleO_pow_id (𝕜 := ℝ) one_lt_two).comp_tendsto (tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 k)))
  exact h5

/-- The function with two powers of the distance is continuous in `k`. -/
lemma continuousOn_kern_piece {f f' : ℝ → ℝ} {Q : ℝ} (h1 : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hx₀ : 0 < x₀)
    (b0 : ∀ x, x₀ < x → |f x| ≤ Q) (b1 : ∀ x, x₀ < x → |f' x| ≤ Q) :
    ContinuousOn (fun k => kern a (piece U 2 f k)) (Ioi (x₀ / a)) := by
  have hka : ∀ {k}, x₀ / a < k → x₀ < k * a ∧ 0 < k := fun h => ⟨(div_lt_iff₀ ha).1 h, (div_pos hx₀ ha).trans h⟩
  have i0 : ∀ {k}, x₀ / a < k → IntegrableOn (piece U 2 f k) (Ioi a) := fun h =>
    integrable_piece hU ha hD (by lia) (fun x hx => b0 x ((hka h).1.trans hx)) (hka h).2 fun x hx =>
      (h1 x hx).continuousAt.continuousWithinAt
  obtain ⟨p1, -⟩ := integral_pow_div_six ha (j := 3) le_rfl
  set C := ∫ s in Ioi a, Q * D * (s ^ 3 / s ^ 6) with hC
  intro k hk
  have key : ∀ y ∈ Ioi (x₀ / a), ‖kern a (piece U 2 f y) - kern a (piece U 2 f k)‖ ≤ C * |y - k| := fun y hy => by
    have i2 : IntegrableOn (fun s => piece U 2 f y s - piece U 2 f k s) (Ioi a) := (i0 hy).sub (i0 hk)
    have e : kern a (piece U 2 f y) - kern a (piece U 2 f k) = kern a fun s => piece U 2 f y s - piece U 2 f k s := by
      rw [kern_eq (i0 hy), kern_eq (i0 hk), kern_eq i2]
      rfl
    rw [e, hC, ← integral_mul_const]
    refine norm_kern_le i2 ((p1.const_mul (Q * D)).mul_const _) fun s hs => ?_
    have hs0 : 0 < s := ha.trans hs
    have hks : ∀ k ∈ Ioi (x₀ / a), x₀ < k * s := fun k hk =>
      (hka hk).1.trans (mul_lt_mul_of_pos_left hs (hka hk).2)
    have h3 := (convex_Ioi (x₀ / a)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun k => f (k * s)) (f' := fun k => f' (k * s) * s)
      (fun k hk => ((h1 _ (hx₀.trans (hks k hk))).comp k (by simpa using (hasDerivAt_id' k).mul_const s)).hasDerivWithinAt)
      (C := Q * s) (fun k hk => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
        have := b1 _ (hks k hk)
        gcongr) hk hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h3
    have e3 : piece U 2 f y s - piece U 2 f k s = U s * s ^ 2 * (f (y * s) - f (k * s)) := by
      simp only [piece]; ring
    rw [e3, abs_mul, abs_mul, abs_of_pos (pow_pos hs0 2)]
    calc |U s| * s ^ 2 * |f (y * s) - f (k * s)| ≤ D / s ^ 6 * s ^ 2 * (Q * s * |y - k|) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hD s hs) (by positivity)) h3 (abs_nonneg _)
            (mul_nonneg ((abs_nonneg _).trans (hD s hs)) (by positivity))
      _ = _ := by ring
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono key) ?_)
  have : Continuous fun y : ℝ => C * |y - k| := by fun_prop
  simpa using (this.tendsto k).mono_left nhdsWithin_le_nhds

/-- **The potential times a function of `kr`** depends smoothly on `k`. The bounds of `q` and its slopes beyond `x₀ < k₀a` give
the smoothness, and those beyond `k₀a` the size. -/
theorem kernel_slopes {q q₁ q₂ q₃ : ℝ → ℝ} {Q Q₀ : ℝ} (h1 : ∀ x, 0 < x → HasDerivAt q (q₁ x) x)
    (h2 : ∀ x, 0 < x → HasDerivAt q₁ (q₂ x) x) (h3 : ∀ x, 0 < x → HasDerivAt q₂ (q₃ x) x) (hx₀ : 0 < x₀) (hk₀ : x₀ < k₀ * a)
    (b : ∀ x, x₀ < x → |q x| ≤ Q ∧ |q₁ x| ≤ Q ∧ |q₂ x| ≤ Q ∧ |q₃ x| ≤ Q)
    (b' : ∀ x, k₀ * a < x → |q x| ≤ Q₀ ∧ |q₁ x| ≤ Q₀ ∧ |q₂ x| ≤ Q₀) :
    SlopesLe (fun k => kern a (piece U 0 q k)) k₀ (Q₀ * D / a ^ 5) a := by
  have hk1 : x₀ / a < k₀ := (div_lt_iff₀ ha).2 hk₀
  have hk0 : 0 < k₀ := (div_pos hx₀ ha).trans hk1
  have d1 : ∀ k ∈ Ioi (x₀ / a), HasDerivAt (fun k => kern a (piece U 0 q k)) (kern a (piece U 1 q₁ k)) k := fun k hk =>
    hasDerivAt_kern_piece hU ha hD (by lia) h1 h2 hx₀ (fun x hx => (b x hx).1) (fun x hx => (b x hx).2.1)
      (fun x hx => (b x hx).2.2.1) hk
  have d2 : ∀ k ∈ Ioi (x₀ / a), HasDerivAt (fun k => kern a (piece U 1 q₁ k)) (kern a (piece U 2 q₂ k)) k := fun k hk =>
    hasDerivAt_kern_piece hU ha hD le_rfl h2 h3 hx₀ (fun x hx => (b x hx).2.1) (fun x hx => (b x hx).2.2.1)
      (fun x hx => (b x hx).2.2.2) hk
  have c3 := continuousOn_kern_piece hU ha hD h3 hx₀ (fun x hx => (b x hx).2.2.1) (fun x hx => (b x hx).2.2.2)
  have hD0 : 0 ≤ D := by
    have h4 := (abs_nonneg _).trans (hD (a + 1) (by linarith))
    exact (div_nonneg_iff.1 h4).elim (·.1) fun h => absurd h.2 (not_le.2 (by positivity))
  have hQ0 : 0 ≤ Q₀ := (abs_nonneg _).trans (b' (k₀ * a + 1) (by linarith)).1
  have sz : ∀ {j : ℕ} {f : ℝ → ℝ}, j ≤ 3 → (∀ x, k₀ * a < x → |f x| ≤ Q₀) → ContinuousOn f (Ioi 0) →
      ‖kern a (piece U j f k₀)‖ ≤ Q₀ * D * (a ^ j / a ^ 5) := fun {j f} hj hf hc => by
    obtain ⟨p1, p2⟩ := integral_pow_div_six ha hj
    refine (norm_kern_le (integrable_piece hU ha hD hj hf hk0 hc) (p1.const_mul (Q₀ * D)) fun s hs => piece_le ha hD hf hk0 hs).trans ?_
    rw [integral_const_mul]
    gcongr
  refine SlopesLe.of_hasDerivAt (contDiffAt_two isOpen_Ioi hk1 d1 d2 c3) (by filter_upwards [Ioi_mem_nhds hk1] with k hk using d1 k hk) (d2 k₀ hk1) ?_ ?_ ?_
  · refine (sz (by lia) (fun x hx => (b' x hx).1) fun x hx => (h1 x hx).continuousAt.continuousWithinAt).trans (le_of_eq ?_)
    ring
  · refine (sz (by lia) (fun x hx => (b' x hx).2.1) fun x hx => (h2 x hx).continuousAt.continuousWithinAt).trans (le_of_eq ?_)
    ring
  · refine (sz (by lia) (fun x hx => (b' x hx).2.2) fun x hx => (h3 x hx).continuousAt.continuousWithinAt).trans (le_of_eq ?_)
    ring

end Bounds

end PhyslibColdAtoms.Scattering
