/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HighWaves

/-!
# The size of a wave of large angular momentum

## Overview

`HighWaves` shows that a wave of large angular momentum grows up to the turning point `σ²/k`, with
`σ⁴ = l(l+1)`. Here its size is given in terms of its amplitude `n` far away, for `|U| ≤ D/r⁶`:
`|u| ≤ 3σn` everywhere, `u ≤ (r/r_h)¹⁰ 3σn` up to half the turning point `r_h`, and
`|u - A ŝ_l(kr)|` at most of the order `n D k⁴/σ⁷`.

## Key results

* `HighWave.factors_le` : beyond the turning point `A² + B²` changes by a factor of `2` at most.
* `HighWave.value_le`, `HighWave.value_le_pow` : the size of the wave.
* `HighWave.factor_change_le` : how much the two factors change.
* `HighWave.abs_sub_free_le` : the distance to the free wave.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-- Below the turning point a wave differs from a free wave by at most the differences at the two
ends and the force between them. -/
lemma TailWave.abs_sub_free_le {U : ℝ → ℝ} {l : ℕ} {k a b : ℝ} {u p : ℝ → ℝ}
    (hT : TailWave U l k a u p) (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b)
    (hb : (k * b) ^ 2 ≤ l * (l + 1)) (A : ℝ) {M m : ℝ} (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hU : ∀ x ∈ Ioo a b, |U x * u x| ≤ m) (h1 : |u a - A * freeS l (k * a)| ≤ M)
    (h2 : |u b - A * freeS l (k * b)| ≤ M) :
    ∀ r ∈ Icc a b, |u r - A * freeS l (k * r)| ≤ M + m * (b - a) ^ 2 / 2 := by
  have lin : ∀ x, HasDerivAt (fun r => k * r) k x := fun x => by
    simpa using (hasDerivAt_id x).const_mul k
  have pos : ∀ x ∈ Icc a (b), 0 < x := fun x hx => ha.trans_le hx.1
  have d1 : ∀ x ∈ Icc a (b), HasDerivAt (fun r => u r - A * freeS l (k * r))
      (p x - A * (freeS' l (k * x) * k)) x := fun x hx =>
    (hT.hasDerivAt x hx.1).sub (((hasDerivAt_freeS l (mul_pos hk (pos x hx)).ne').comp x
      (lin x)).const_mul A)
  have d2 : ∀ x ∈ Icc a (b), HasDerivAt (fun r => A * (freeS' l (k * r) * k))
      (A * ((l * (l + 1) / (k * x) ^ 2 - 1) * freeS l (k * x) * k * k)) x := fun x hx =>
    (((hasDerivAt_freeS' l (mul_pos hk (pos x hx)).ne').comp x (lin x)).mul_const k).const_mul A
  have c2 : ContinuousOn (fun x => A * ((l * (l + 1) / (k * x) ^ 2 - 1) * freeS l (k * x) * k * k))
      (Icc a (b)) := by
    intro x hx
    have hx' := (mul_pos hk (pos x hx)).ne'
    have c3 : ContinuousAt (fun x => freeS l (k * x)) x :=
      ((hasDerivAt_freeS l hx').comp x (lin x)).continuousAt
    have c5 : ContinuousAt (fun x : ℝ => (k * x) ^ 2) x := by fun_prop
    have c4 : ContinuousAt (fun x : ℝ => (l * (l + 1) : ℝ) / (k * x) ^ 2 - 1) x := by
      have h0 : (fun x : ℝ => (k * x) ^ 2) x ≠ 0 := pow_ne_zero 2 hx'
      exact (ContinuousAt.div (f := fun _ => (l * (l + 1) : ℝ)) continuousAt_const c5 h0).sub
        continuousAt_const
    exact ((((c4.mul c3).mul continuousAt_const).mul continuousAt_const).const_mul
      A).continuousWithinAt
  refine abs_le_of_max_principle (f' := fun x => p x - A * (freeS' l (k * x) * k))
    (q := fun x => l * (l + 1) / x ^ 2 - k ^ 2) (g := fun x => U x * u x) hM hm d1 ?_ ?_ ?_ hU h1 h2
  · intro x hx y hy
    have hsub := uIcc_subset_Icc hx hy
    refine AbsolutelyContinuousOnInterval.sub ((hT.ac _ hab).mono ?_)
      (absolutelyContinuous_of_hasDerivAt (fun z hz => d2 z (hsub hz)) (c2.mono hsub))
    rwa [uIcc_of_le hab]
  · filter_upwards [hT.eq] with x hx hxab
    have hx0 := ha.trans hxab.1
    refine ((hx hxab.1).sub (d2 x ⟨hxab.1.le, hxab.2.le⟩)).congr_deriv ?_
    field_simp
    ring
  · intro x hx
    have hx0 := ha.trans hx.1
    rw [sub_nonneg, le_div_iff₀ (by positivity), ← mul_pow]
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) hb
    exact mul_le_mul_of_nonneg_left hx.2.le hk.le

namespace HighWave

variable {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ} (h : HighWave U l k c D B₀ σ u p)
include h

/-! ## C. The size of the wave -/

omit h in
/-- `(3σ)² ≥ 8σ²` and the like: a bound on squares as a bound on the function. -/
lemma abs_le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : |x| ≤ y :=
  abs_le_of_sq_le_sq h hy

/-- Beyond the turning point the free waves are at most `2σ`. -/
lemma abs_free_le {x : ℝ} (hx : σ ^ 2 ≤ x) : |freeS l x| ≤ 2 * σ ∧ |freeC l x| ≤ 2 * σ := by
  have hσ := h.σ_pos
  have hs : 0 < σ ^ 2 := by positivity
  have h1 := sq_le_turning (A := 1) (B := 0) h.one_le hs h.hσ (hs.trans_le hx) (Or.inl hx)
  have h2 := sq_le_turning (A := 0) (B := 1) h.one_le hs h.hσ (hs.trans_le hx) (Or.inl hx)
  simp only [freeMix, one_mul, zero_mul, add_zero, zero_add] at h1 h2
  exact ⟨abs_le_of_sq (by positivity) (by nlinarith), abs_le_of_sq (by positivity) (by nlinarith)⟩

lemma one_le_σ : 1 ≤ σ := by
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast h.one_le
  have h1 := h.hσ
  by_contra hcon
  push Not at hcon
  have h2 : σ ^ 2 ≤ 1 := pow_le_one₀ h.σ_pos.le hcon.le
  have h3 : (σ ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h2
  nlinarith

/-- `|ŝ_l| ≤ 2σ` everywhere. -/
lemma abs_freeS_le {x : ℝ} (hx : 0 < x) : |freeS l x| ≤ 2 * σ := by
  have h1σ := h.one_le_σ
  have near : ∀ x : ℝ, 0 < x → x ≤ 1 → |freeS l x| ≤ 2 * σ := fun x hx hx1 => by
    rw [abs_of_nonneg (freeS_nonneg hx hx1 l)]
    refine (freeS_le hx hx1 l).trans ?_
    have h2 : (1 : ℝ) ≤ ((2 * l + 1).doubleFactorial : ℕ) := by
      exact_mod_cast Nat.doubleFactorial_pos _
    calc x ^ (l + 1) / ((2 * l + 1).doubleFactorial : ℕ) ≤ 1 / 1 := by
          gcongr
          exact pow_le_one₀ hx.le hx1
      _ ≤ _ := by linarith
  rcases le_total x 1 with h1 | h1
  · exact near x hx h1
  rcases le_total (σ ^ 2) x with h2 | h2
  · exact (h.abs_free_le h2).1
  have ne : ∀ r ∈ Icc (1 : ℝ) (σ ^ 2), r ≠ 0 := fun r hr => (one_pos.trans_le hr.1).ne'
  have hc : ∀ r ∈ Icc (1 : ℝ) (σ ^ 2), ContinuousAt (fun r => (l * (l + 1) / r ^ 2 - 1) * freeS l r) r :=
    fun r hr => ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (ne r hr))).sub
      continuousAt_const).mul (hasDerivAt_freeS l (ne r hr)).continuousAt
  have h3 := abs_le_of_max_principle (f := freeS l) (f' := freeS' l)
    (q := fun r => l * (l + 1) / r ^ 2 - 1) (g := fun _ => 0) (a := 1) (b := σ ^ 2) (M := 2 * σ) (m := 0)
    (by linarith) le_rfl (fun r hr => hasDerivAt_freeS l (ne r hr))
    (fun x hx y hy => absolutelyContinuous_of_hasDerivAt
      (fun r hr => hasDerivAt_freeS' l (ne r (uIcc_subset_Icc hx hy hr)))
      fun r hr => (hc r (uIcc_subset_Icc hx hy hr)).continuousWithinAt)
    (ae_of_all _ fun r hr => by
      rw [add_zero]; exact hasDerivAt_freeS' l (ne r ⟨hr.1.le, hr.2.le⟩))
    (fun r hr => by
      have hr0 : (0 : ℝ) < r := one_pos.trans hr.1
      rw [sub_nonneg, one_le_div (by positivity), ← h.hσ]
      exact pow_le_pow_left₀ hr0.le hr.2.le 2) (fun _ _ => by simp) (near 1 one_pos le_rfl)
    (h.abs_free_le le_rfl).1 x ⟨h1, h2⟩
  simpa using h3

/-- The amplitude `A² + B²`. -/
lemma sq_value_le {r : ℝ} (hr : σ ^ 2 / k ≤ r) :
    u r ^ 2 ≤ 4 * σ ^ 2 * (sFactor l k u p r ^ 2 + cFactor l k u p r ^ 2) ∧
      (sFactor l k u p r * freeC l (k * r) - cFactor l k u p r * freeS l (k * r)) ^ 2 ≤
        4 * σ ^ 2 * (sFactor l k u p r ^ 2 + cFactor l k u p r ^ 2) := by
  have hk := h.k_pos
  have hs : 0 < σ ^ 2 := by have := h.σ_pos; positivity
  have hr0 : 0 < r := (by positivity : 0 < σ ^ 2 / k).trans_le hr
  have hx : σ ^ 2 ≤ k * r := by rwa [div_le_iff₀ hk, mul_comm] at hr
  constructor
  · have h1 := sq_le_turning (A := sFactor l k u p r) (B := cFactor l k u p r) h.one_le hs h.hσ
      (by positivity) (Or.inl hx)
    rwa [← (eq_freeMix l hk.ne' hr0.ne' u p).1] at h1
  · have h1 := sq_le_turning (A := -cFactor l k u p r) (B := sFactor l k u p r) h.one_le hs h.hσ
      (by positivity) (Or.inl hx)
    rw [freeMix] at h1
    refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_)) <;> ring

omit h in
/-- An integral of `1/r⁶`. -/
lemma hasDerivAt_pow_five (C : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => -(C / 5 / r ^ 5)) (C / r ^ 6) r := by
  refine ((hasDerivAt_const r (C / 5)).div (hasDerivAt_pow 5 r) (pow_ne_zero 5 hr)).neg.congr_deriv ?_
  push_cast
  field_simp
  ring

/-- The slope of the amplitude `A² + B²` beyond the turning point. -/
lemma amplitude_slope_le {r : ℝ} (hr : σ ^ 2 / k ≤ r) :
    |2 * (U r * u r) * (sFactor l k u p r * freeC l (k * r) - cFactor l k u p r * freeS l (k * r)) / k| ≤
      8 * D * σ ^ 2 * (sFactor l k u p r ^ 2 + cFactor l k u p r ^ 2) / k / r ^ 6 := by
  have hk := h.k_pos
  have hσ := h.σ_pos
  have hr0 : 0 < r := (by positivity : 0 < σ ^ 2 / k).trans_le hr
  obtain ⟨e1, e2⟩ := h.sq_value_le hr
  have e5 := h.tail_le r ((h.core_lt.trans_le h.half_le_turn).trans_le hr)
  have e6 : 0 ≤ D / r ^ 6 := (abs_nonneg _).trans e5
  set N := sFactor l k u p r ^ 2 + cFactor l k u p r ^ 2
  have hN : 0 ≤ N := by positivity
  set w := sFactor l k u p r * freeC l (k * r) - cFactor l k u p r * freeS l (k * r)
  have e4 : |u r * w| ≤ 4 * σ ^ 2 * N := by
    refine abs_le_of_sq (by positivity) ?_
    rw [mul_pow, sq (4 * σ ^ 2 * N)]
    exact mul_le_mul e1 e2 (sq_nonneg _) (by positivity)
  calc |2 * (U r * u r) * w / k| = 2 * |U r| * |u r * w| / k := by
        rw [abs_div, abs_of_pos hk, show 2 * (U r * u r) * w = 2 * U r * (u r * w) by ring, abs_mul,
          abs_mul, abs_two]
    _ ≤ 2 * (D / r ^ 6) * (4 * σ ^ 2 * N) / k := by gcongr
    _ = _ := by field_simp; ring

omit h in
/-- The change of a function whose slope is at most `C/r⁶`. -/
lemma abs_sub_le_of_pow_six {f f' : ℝ → ℝ} {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ r, r ∈ Ioo a b → HasDerivAt f (f' r) r ∧ |f' r| ≤ C / r ^ 6) :
    |f b - f a| ≤ C / 5 / a ^ 5 := by
  have hne : ∀ r ∈ uIcc a b, r ≠ 0 := fun r hr => by
    rw [uIcc_of_le hab] at hr; exact (ha.trans_le hr.1).ne'
  have hc : ContinuousOn (fun r : ℝ => C / r ^ 6) (uIcc a b) :=
    ContinuousOn.div continuousOn_const (continuous_pow 6).continuousOn
      fun r hr => pow_ne_zero 6 (hne r hr)
  have h1 := abs_sub_le_of_ac hab hf (fun r hr => hasDerivAt_pow_five C (hne r hr)) hc hd
  have h2 : 0 ≤ C / 5 / b ^ 5 := by have := ha.trans_le hab; positivity
  linarith

omit h in
private lemma hasDerivAt_sq_add_sq {A B : ℝ → ℝ} {a b r : ℝ} (hA : HasDerivAt A a r)
    (hB : HasDerivAt B b r) :
    HasDerivAt (fun r => A r * A r + B r * B r) (2 * (A r * a + B r * b)) r :=
  ((hA.mul hA).add (hB.mul hB)).congr_deriv (by ring)

/-- The change of the amplitude beyond the turning point, in terms of its largest value. -/
lemma amplitude_change_le {x y M : ℝ} (hx : σ ^ 2 / k ≤ x) (hxy : x ≤ y)
    (hM : ∀ r ∈ Icc x y, sFactor l k u p r ^ 2 + cFactor l k u p r ^ 2 ≤ M) :
    |(sFactor l k u p y * sFactor l k u p y + cFactor l k u p y * cFactor l k u p y) -
      (sFactor l k u p x * sFactor l k u p x + cFactor l k u p x * cFactor l k u p x)| ≤ M / 2 := by
  have hk := h.k_pos
  have hσ := h.σ_pos
  have ht : 0 < σ ^ 2 / k := by positivity
  have hct : c < σ ^ 2 / k := h.core_lt.trans_le h.half_le_turn
  have hx0 := ht.trans_le hx
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM x (left_mem_Icc.2 hxy))
  have hD0 := h.D_nonneg
  obtain ⟨⟨aA, aB⟩, hd⟩ := (h.tail _ hct).factors_deriv hk ht hx hxy
  have aN := (aA.mul aA).add (aB.mul aB)
  obtain ⟨C, hC⟩ : ∃ C, C = 8 * D * σ ^ 2 * M / k := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine (abs_sub_le_of_pow_six
    (f' := fun r => 2 * (U r * u r) * (sFactor l k u p r * freeC l (k * r) -
      cFactor l k u p r * freeS l (k * r)) / k) (C := C) hx0 hxy hC0 aN ?_).trans ?_
  · filter_upwards [hd] with r hr hrxy
    obtain ⟨d1, d2⟩ := hr hrxy
    refine ⟨(hasDerivAt_sq_add_sq d1 d2).congr_deriv (by ring), ?_⟩
    refine (h.amplitude_slope_le (hx.trans hrxy.1.le)).trans ?_
    rw [hC]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM r ⟨hrxy.1.le, hrxy.2.le⟩) (by positivity)) hk.le)
      (pow_nonneg (hx0.trans hrxy.1).le 6)
  · have h4 := pow_le_pow_left₀ ht.le hx 5
    rw [div_le_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by positivity))
    have h5 : M / 2 * (σ ^ 2 / k) ^ 5 = M * σ ^ 2 * (σ ^ 2) ^ 4 / (2 * k ^ 5) := by field_simp
    have h6 : C / 5 = M * σ ^ 2 * (16 / 5 * D * k ^ 4) / (2 * k ^ 5) := by rw [hC]; field_simp; ring
    rw [h5, h6]
    have := h.large'
    have h7 : 0 ≤ D * k ^ 4 := by positivity
    have h8 : 16 / 5 * D * k ^ 4 ≤ (σ ^ 2) ^ 4 := by linarith
    gcongr

/-- **Beyond the turning point the amplitude is nearly constant.** -/
theorem factors_le {a b : ℝ} (ha : σ ^ 2 / k ≤ a) (hb : σ ^ 2 / k ≤ b) :
    sFactor l k u p a ^ 2 + cFactor l k u p a ^ 2 ≤
      2 * (sFactor l k u p b ^ 2 + cFactor l k u p b ^ 2) := by
  have hk := h.k_pos
  have ht : 0 < σ ^ 2 / k := by have := h.σ_pos; positivity
  have hct : c < σ ^ 2 / k := h.core_lt.trans_le h.half_le_turn
  set N : ℝ → ℝ := fun r => sFactor l k u p r ^ 2 + cFactor l k u p r ^ 2 with hN
  -- on any interval
  have key : ∀ a b, σ ^ 2 / k ≤ a → a ≤ b → ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, N x ≤ 2 * N y := by
    intro a b ha hab x hx y hy
    obtain ⟨⟨aA, aB⟩, -⟩ := (h.tail _ hct).factors_deriv hk ht ha hab
    have hc : ContinuousOn N (Icc a b) := by
      have h1 := (aA.continuousOn.pow 2).add (aB.continuousOn.pow 2)
      rwa [uIcc_of_le hab] at h1
    obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hc
    have step : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y → |N y - N x| ≤ N z / 2 := by
      intro x y hx hy hxy
      have h1 := h.amplitude_change_le (ha.trans hx.1) hxy
        fun r hr => hmax ⟨hx.1.trans hr.1, hr.2.trans hy.2⟩
      simpa only [hN, sq] using h1
    have hx1 : N x ≤ N z := hmax hx
    rcases le_total y z with h3 | h3
    · linarith [(abs_le.1 (step y z hy hz h3)).2]
    · linarith [(abs_le.1 (step z y hz hy h3)).1]
  rcases le_total a b with h1 | h1
  · exact key a b ha h1 a (left_mem_Icc.2 h1) b (right_mem_Icc.2 h1)
  · exact key b a hb h1 a (right_mem_Icc.2 h1) b (left_mem_Icc.2 h1)

/-! ## D. In terms of the amplitude far away -/

section Far

variable {A B n : ℝ} (hA : Tendsto (sFactor l k u p) atTop (𝓝 A))
  (hB : Tendsto (cFactor l k u p) atTop (𝓝 B)) (hn : 0 ≤ n) (hn2 : n ^ 2 = A ^ 2 + B ^ 2)
include hA hB hn hn2

omit hn in
lemma amplitude_le {r : ℝ} (hr : σ ^ 2 / k ≤ r) :
    sFactor l k u p r ^ 2 + cFactor l k u p r ^ 2 ≤ 2 * n ^ 2 := by
  rw [hn2]
  refine ge_of_tendsto (((hA.pow 2).add (hB.pow 2)).const_mul 2) ?_
  filter_upwards [eventually_ge_atTop (σ ^ 2 / k)] with y hy using h.factors_le hr hy

/-- The amplitude far away is not zero. -/
lemma far_pos : 0 < n := by
  have ht : 0 < σ ^ 2 / k := by have := h.σ_pos; have := h.k_pos; positivity
  have h1 := h.amplitude_le hA hB hn2 le_rfl
  have h2 := (h.tail _ (h.core_lt.trans_le h.half_le_turn)).factors_pos h.k_pos ht le_rfl
  refine hn.lt_of_ne fun h0 => ?_
  rw [← h0] at h1
  linarith

/-- **The wave is nowhere larger than `3σ` times its amplitude far away.** -/
theorem value_le {r : ℝ} (hr : c < r) : |u r| ≤ 3 * σ * n := by
  have hσ := h.σ_pos
  have far : ∀ r, σ ^ 2 / k ≤ r → |u r| ≤ 3 * σ * n := fun r hr => by
    refine abs_le_of_sq (by positivity) ?_
    have h1 := (h.sq_value_le hr).1
    have h2 := h.amplitude_le hA hB hn2 hr
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * σ ^ 2)
    nlinarith [mul_nonneg (sq_nonneg σ) (sq_nonneg n)]
  rcases le_total (σ ^ 2 / k) r with h1 | h1
  · exact far r h1
  · refine le_trans ?_ (far _ le_rfl)
    have h2 := h.rises ⟨hr, h1⟩
    have h3 := h.rises ⟨h.core_lt.trans_le h.half_le_turn, le_rfl⟩
    rw [abs_of_pos h2.1, abs_of_pos h3.1]
    have hT := h.tail r hr
    exact le_of_ac (f' := p) h1 (hT.ac_value le_rfl h1) (ae_of_all _ fun s hs =>
      ⟨hT.hasDerivAt s hs.1.le, (h.rises ⟨hr.trans hs.1, hs.2.le⟩).2⟩)

/-- Below half the turning point the wave is smaller by `(r/r_h)¹⁰`. -/
theorem value_le_pow {r : ℝ} (hr : r ∈ Ioc c (σ ^ 2 / (2 * k))) :
    0 < u r ∧ u r ≤ (r / (σ ^ 2 / (2 * k))) ^ 10 * (3 * σ * n) := by
  have hr0 := h.c_nonneg.trans_lt hr.1
  have h1 := h.grows hr
  refine ⟨h1.1, ?_⟩
  set b := σ ^ 2 / (2 * k) with hb
  have hb0 : 0 < b := h.half_pos
  have hT := h.tail r hr.1
  have hne : ∀ x ∈ uIcc r b, x ≠ 0 := fun x hx => by
    rw [uIcc_of_le hr.2] at hx; exact (hr0.trans_le hx.1).ne'
  have h2 := le_of_ac (f := fun x => u x * (x ^ 10)⁻¹)
    (f' := fun x => p x * (x ^ 10)⁻¹ + u x * (-(((10 : ℕ) : ℝ) * x ^ (10 - 1)) / (x ^ 10) ^ 2)) hr.2
    ((hT.ac_value le_rfl hr.2).mul (ShortRange.ac_inv_pow 10 hne)) (ae_of_all _ fun x hx => by
      have hx0 := hr0.trans hx.1
      refine ⟨(hT.hasDerivAt x hx.1.le).mul ((hasDerivAt_pow 10 x).inv (pow_ne_zero 10 hx0.ne')), ?_⟩
      have h3 := (h.grows ⟨hr.1.trans hx.1, hx.2.le⟩).2
      have e : p x * (x ^ 10)⁻¹ + u x * (-(((10 : ℕ) : ℝ) * x ^ (10 - 1)) / (x ^ 10) ^ 2) =
          (x * p x - 10 * u x) / x ^ 11 := by
        push_cast
        field_simp
        ring
      rw [e]
      exact div_nonneg (by linarith) (by positivity))
  have h4 := h.value_le hA hB hn hn2 h.core_lt
  have h5 : u b ≤ 3 * σ * n := (le_abs_self _).trans h4
  have h6 : u r * (r ^ 10)⁻¹ ≤ 3 * σ * n * (b ^ 10)⁻¹ :=
    h2.trans (mul_le_mul_of_nonneg_right h5 (by positivity))
  calc u r = r ^ 10 * (u r * (r ^ 10)⁻¹) := by field_simp
    _ ≤ r ^ 10 * (3 * σ * n * (b ^ 10)⁻¹) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by rw [div_pow]; ring

/-- The potential times the wave: at most its value at half the turning point, and falling beyond. -/
lemma force_le {r : ℝ} (hr : c < r) :
    |U r * u r| ≤ D / (σ ^ 2 / (2 * k)) ^ 6 * (3 * σ * n) ∧
      |U r * u r| ≤ D / r ^ 6 * (3 * σ * n) := by
  have hr0 := h.c_nonneg.trans_lt hr
  have hD := h.D_nonneg
  have hσ := h.σ_pos
  have hU := h.tail_le r hr
  have hb0 : 0 < σ ^ 2 / (2 * k) := h.half_pos
  have h1 : |U r * u r| ≤ D / r ^ 6 * (3 * σ * n) := by
    rw [abs_mul]
    exact mul_le_mul hU (h.value_le hA hB hn hn2 hr) (abs_nonneg _) (by positivity)
  refine ⟨?_, h1⟩
  rcases le_total r (σ ^ 2 / (2 * k)) with h2 | h2
  · obtain ⟨h3, h4⟩ := h.value_le_pow hA hB hn hn2 ⟨hr, h2⟩
    set b := σ ^ 2 / (2 * k)
    have h5 : (r / b) ^ 10 ≤ (r / b) ^ 6 :=
      pow_le_pow_of_le_one (by positivity) ((div_le_one hb0).2 h2) (by norm_num)
    rw [abs_mul, abs_of_pos h3]
    calc |U r| * u r ≤ D / r ^ 6 * ((r / b) ^ 6 * (3 * σ * n)) := by
          refine mul_le_mul hU (h4.trans ?_) h3.le (by positivity)
          gcongr
      _ = _ := by rw [div_pow]; field_simp
  · exact h1.trans (by gcongr)

/-- **The change of the factors**: at most `384 D k⁴ n/σ⁸`, for the factor of `ĉ_l` anywhere, for the
factor of `ŝ_l` beyond the turning point. -/
lemma factor_change_le {a b : ℝ} (hab : a ≤ b) :
    (c < a → |cFactor l k u p b - cFactor l k u p a| ≤ 384 * D * k ^ 4 * n / σ ^ 8) ∧
      (σ ^ 2 / k ≤ a → |sFactor l k u p b - sFactor l k u p a| ≤ 384 * D * k ^ 4 * n / σ ^ 8) := by
  have hk := h.k_pos
  have hD := h.D_nonneg
  have hσ := h.σ_pos
  have hr0 := h.half_pos
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = σ ^ 2 / (2 * k) := ⟨_, rfl⟩
  rw [← hρ] at hr0
  have hcρ : c < ρ := by rw [hρ]; exact h.core_lt
  have eδ : 384 * D * k ^ 4 * n / σ ^ 8 = 2 * (D * (3 * σ * n) * (2 * σ) / k / ρ ^ 5) := by
    rw [hρ]; field_simp; ring
  set K := D * (3 * σ * n) * (2 * σ) / k with hK
  have hK0 : 0 ≤ K := by positivity
  -- the slope, for either factor
  have slope : ∀ {r w : ℝ}, c < r → |w| ≤ 2 * σ → |U r * u r * w / k| ≤ K / ρ ^ 6 ∧
      |U r * u r * w / k| ≤ K / r ^ 6 := by
    intro r w hr hw
    obtain ⟨h1, h2⟩ := h.force_le hA hB hn hn2 hr
    rw [← hρ] at h1
    rw [abs_div, abs_mul _ w, abs_of_pos hk]
    have hr' := h.c_nonneg.trans_lt hr
    constructor
    · calc |U r * u r| * |w| / k ≤ D / ρ ^ 6 * (3 * σ * n) * (2 * σ) / k := by gcongr
        _ = _ := by rw [hK]; ring
    · calc |U r * u r| * |w| / k ≤ D / r ^ 6 * (3 * σ * n) * (2 * σ) / k := by gcongr
        _ = _ := by rw [hK]; ring
  -- beyond half the turning point
  have far : ∀ {f w : ℝ → ℝ} {a b : ℝ}, ρ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval f a b →
      (∀ᵐ r, r ∈ Ioo a b → HasDerivAt f (U r * u r * w r / k) r ∧ |w r| ≤ 2 * σ) →
      |f b - f a| ≤ K / ρ ^ 5 := by
    intro f w a b ha hab hf hd
    have ha0 := hr0.trans_le ha
    refine (abs_sub_le_of_pow_six (f' := fun r => U r * u r * w r / k) ha0 hab hK0 hf ?_).trans ?_
    · filter_upwards [hd] with r hr hrab
      exact ⟨(hr hrab).1, (slope (hcρ.trans_le (ha.trans hrab.1.le)) (hr hrab).2).2⟩
    · calc K / 5 / a ^ 5 ≤ K / 1 / ρ ^ 5 := by gcongr; norm_num
        _ = _ := by rw [div_one]
  -- below it
  have near : ∀ {f w : ℝ → ℝ} {a b : ℝ}, c < a → b ≤ ρ → a ≤ b →
      AbsolutelyContinuousOnInterval f a b →
      (∀ᵐ r, r ∈ Ioo a b → HasDerivAt f (U r * u r * w r / k) r ∧ |w r| ≤ 2 * σ) →
      |f b - f a| ≤ K / ρ ^ 5 := by
    intro f w a b ha hb hab hf hd
    have ha0 := h.c_nonneg.trans_lt ha
    have h1 := abs_sub_le_of_ac (f' := fun r => U r * u r * w r / k)
      (g := fun r => K / ρ ^ 6 * r) (g' := fun _ => K / ρ ^ 6) hab hf
      (fun x _ => by simpa using (hasDerivAt_id x).const_mul (K / ρ ^ 6)) continuousOn_const (by
        filter_upwards [hd] with r hr hrab
        exact ⟨(hr hrab).1, (slope (ha.trans hrab.1) (hr hrab).2).1⟩)
    refine h1.trans ?_
    calc K / ρ ^ 6 * b - K / ρ ^ 6 * a ≤ K / ρ ^ 6 * ρ := by
          have h2 : 0 ≤ K / ρ ^ 6 := by positivity
          nlinarith [mul_nonneg h2 ha0.le, mul_nonneg h2 (sub_nonneg.2 hb)]
      _ = _ := by field_simp
  rw [eδ]
  have hKρ : 0 ≤ K / ρ ^ 5 := by positivity
  constructor
  · intro ha
    have ha0 := h.c_nonneg.trans_lt ha
    have cf : ∀ {x y : ℝ}, a ≤ x → x ≤ y → AbsolutelyContinuousOnInterval (cFactor l k u p) x y ∧
        ∀ᵐ r, r ∈ Ioo x y → HasDerivAt (cFactor l k u p) (U r * u r * (-freeS l (k * r)) / k) r ∧
          |(-freeS l (k * r))| ≤ 2 * σ := fun {x y} hx hxy => by
      obtain ⟨⟨-, a2⟩, hd⟩ := (h.tail a ha).factors_deriv hk ha0 hx hxy
      refine ⟨a2, ?_⟩
      filter_upwards [hd] with r hr hrxy
      refine ⟨(hr hrxy).2.congr_deriv (by ring), ?_⟩
      rw [abs_neg]
      exact h.abs_freeS_le (mul_pos hk ((ha0.trans_le hx).trans hrxy.1))
    rcases le_total b ρ with hb | hb
    · obtain ⟨h1, h2⟩ := cf le_rfl hab
      linarith [near ha hb hab h1 h2]
    rcases le_total ρ a with ha' | ha'
    · obtain ⟨h1, h2⟩ := cf le_rfl hab
      linarith [far ha' hab h1 h2]
    · obtain ⟨h1, h2⟩ := cf le_rfl ha'
      obtain ⟨h3, h4⟩ := cf ha' hb
      have h5 := near ha le_rfl ha' h1 h2
      have h6 := far le_rfl hb h3 h4
      have h7 := abs_sub_le (cFactor l k u p b) (cFactor l k u p ρ) (cFactor l k u p a)
      linarith
  · intro ha
    have hρa : ρ ≤ a := by rw [hρ]; exact h.half_le_turn.trans ha
    have ha0 := hr0.trans_le hρa
    obtain ⟨⟨a1, -⟩, hd⟩ := (h.tail a (hcρ.trans_le hρa)).factors_deriv hk ha0 le_rfl hab
    have h1 := far hρa hab a1 (w := fun r => freeC l (k * r)) (by
      filter_upwards [hd] with r hr hrab
      refine ⟨(hr hrab).1, (h.abs_free_le ?_).2⟩
      have := ha.trans hrab.1.le
      rwa [div_le_iff₀ hk, mul_comm] at this)
    linarith

/-- **The distance to the free wave.** From a radius `r₁` on, where `ŝ_l` and its slope are at most
`ε`, the wave differs from `A ŝ_l(kr)` by at most the bound here, which falls as `σ⁻⁷` when `ε` does,
and `B ŝ_l(kr)` is as small. Here `A` and `B` are the factors far away. -/
theorem abs_sub_free_le {r₁ ε v β : ℝ} (hr₁ : c < r₁) (h2r : 2 * r₁ ≤ σ ^ 2 / (2 * k)) (hε : 0 ≤ ε)
    (e0 : |freeS l (k * r₁)| ≤ ε) (e1 : |freeS' l (k * r₁)| ≤ ε)
    (hv : v = (2 * r₁ / (σ ^ 2 / (2 * k))) ^ 10 * (3 * σ * n)) (hβ : β = v * ε * (1 / (k * r₁) + 1))
    {r : ℝ} (hr : r₁ ≤ r) :
    |u r - A * freeS l (k * r)| ≤
        v + n * ε + 2 * σ * (3 * (384 * D * k ^ 4 * n / σ ^ 8) + β) ∧
      |B * freeS l (k * r)| ≤ v + n * ε + 2 * σ * (3 * (384 * D * k ^ 4 * n / σ ^ 8) + β) := by
  have hk := h.k_pos
  have hD := h.D_nonneg
  have hσ := h.σ_pos
  have hr₀ := h.c_nonneg.trans_lt hr₁
  have hr0 := hr₀.trans_le hr
  have hb0 := h.half_pos
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 384 * D * k ^ 4 * n / σ ^ 8 := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  rw [← hδ]
  have hAn : |A| ≤ n := abs_le_of_sq hn (by rw [hn2]; nlinarith [sq_nonneg B])
  -- the wave at `r₁`
  have u1 : 0 < u r₁ ∧ u r₁ ≤ v := by
    have h1 := h.value_le_pow hA hB hn hn2 ⟨hr₁, by linarith⟩
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [hv]
    gcongr
    linarith
  have p1 : 0 < p r₁ ∧ p r₁ ≤ v / r₁ := by
    have h1 := h.slope_le hr₁ h2r
    have h3 := (h.value_le_pow hA hB hn hn2 ⟨by linarith, h2r⟩).2
    rw [← hv] at h3
    exact ⟨h1.1, h1.2.trans (by gcongr)⟩
  have b1 : |cFactor l k u p r₁| ≤ β := by
    rw [cFactor, abs_neg, abs_div, abs_of_pos hk, div_le_iff₀ hk]
    calc |p r₁ * freeS l (k * r₁) - u r₁ * (k * freeS' l (k * r₁))|
        ≤ p r₁ * |freeS l (k * r₁)| + u r₁ * (k * |freeS' l (k * r₁)|) := by
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos p1.1, abs_of_pos u1.1, abs_of_pos hk]
      _ ≤ v / r₁ * ε + v * (k * ε) := by
          gcongr
          exacts [p1.2, u1.2]
      _ = β * k := by rw [hβ]; field_simp
  -- the factors against their values far away
  have bB : ∀ r, r₁ ≤ r → |cFactor l k u p r| ≤ δ + β := fun r hr => by
    have h1 := (h.factor_change_le hA hB hn hn2 hr).1 hr₁
    rw [← hδ] at h1
    have h3 := abs_sub_abs_le_abs_sub (cFactor l k u p r) (cFactor l k u p r₁)
    linarith
  have bBfar : |B| ≤ δ + β := by
    refine le_of_tendsto hB.abs ?_
    filter_upwards [eventually_ge_atTop r₁] with y hy using bB y hy
  have bA : ∀ r, σ ^ 2 / k ≤ r → |sFactor l k u p r - A| ≤ δ := fun r hr => by
    refine le_of_tendsto (hA.const_sub (sFactor l k u p r)).abs ?_
    filter_upwards [eventually_ge_atTop r] with y hy
    have h1 := (h.factor_change_le hA hB hn hn2 hy).2 hr
    rwa [← hδ, abs_sub_comm] at h1
  have hS : ∀ r, r₁ ≤ r → |freeS l (k * r)| ≤ 2 * σ := fun r hr =>
    h.abs_freeS_le (mul_pos hk (hr₀.trans_le hr))
  have hnε : 0 ≤ n * ε := by positivity
  have hrt : r₁ ≤ σ ^ 2 / k := by have := h.half_le_turn; linarith
  -- beyond the turning point
  have far : ∀ r, σ ^ 2 / k ≤ r → |u r - A * freeS l (k * r)| ≤ 2 * σ * (2 * δ + β) := fun r hr => by
    have hr0 : 0 < r := (by positivity : 0 < σ ^ 2 / k).trans_le hr
    have e := (eq_freeMix l hk.ne' hr0.ne' u p).1
    have hx : σ ^ 2 ≤ k * r := by rwa [div_le_iff₀ hk, mul_comm] at hr
    have h1 : u r - A * freeS l (k * r) =
        (sFactor l k u p r - A) * freeS l (k * r) + cFactor l k u p r * freeC l (k * r) := by
      rw [freeMix] at e
      linear_combination e
    rw [h1]
    calc |(sFactor l k u p r - A) * freeS l (k * r) + cFactor l k u p r * freeC l (k * r)|
        ≤ |sFactor l k u p r - A| * |freeS l (k * r)| + |cFactor l k u p r| * |freeC l (k * r)| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul]
      _ ≤ δ * (2 * σ) + (δ + β) * (2 * σ) := by
          gcongr
          exacts [bA r hr, hS r (hrt.trans hr), bB r (hrt.trans hr), (h.abs_free_le hx).2]
      _ = _ := by ring
  constructor
  swap
  · rw [abs_mul]
    calc |B| * |freeS l (k * r)| ≤ (δ + β) * (2 * σ) := by gcongr; exact hS r hr
      _ ≤ _ := by nlinarith [mul_nonneg hσ.le hδ0]
  rcases le_total (σ ^ 2 / k) r with h1 | h1
  · refine (far r h1).trans ?_
    nlinarith [mul_nonneg hσ.le hδ0]
  -- below it, by the maximum principle
  have hT := h.tail r₁ hr₁
  have hMP := hT.abs_sub_free_le hk hr₀ hrt (by rw [mul_div_cancel₀ _ hk.ne', h.hσ]) A
    (M := v + n * ε + 2 * σ * (2 * δ + β))
    (m := D / (σ ^ 2 / (2 * k)) ^ 6 * (3 * σ * n)) (by positivity) (by positivity)
    (fun x hx => (h.force_le hA hB hn hn2 (hr₁.trans hx.1)).1)
    (by
      calc |u r₁ - A * freeS l (k * r₁)| ≤ u r₁ + |A| * |freeS l (k * r₁)| := by
            refine (abs_sub _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_of_pos u1.1]
        _ ≤ v + n * ε := by gcongr; exact u1.2
        _ ≤ _ := le_add_of_nonneg_right (by positivity))
    ((far _ le_rfl).trans (le_add_of_nonneg_left (by positivity))) r ⟨hr, h1⟩
  refine hMP.trans ?_
  have h3 : D / (σ ^ 2 / (2 * k)) ^ 6 * (3 * σ * n) * (σ ^ 2 / k - r₁) ^ 2 / 2 ≤ 2 * σ * δ := by
    have h4 : (σ ^ 2 / k - r₁) ^ 2 ≤ (σ ^ 2 / k) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.2 hrt) (by linarith) 2
    calc D / (σ ^ 2 / (2 * k)) ^ 6 * (3 * σ * n) * (σ ^ 2 / k - r₁) ^ 2 / 2
        ≤ D / (σ ^ 2 / (2 * k)) ^ 6 * (3 * σ * n) * (σ ^ 2 / k) ^ 2 / 2 := by gcongr
      _ = 2 * σ * δ / 8 := by rw [hδ]; field_simp; ring
      _ ≤ _ := by have : 0 ≤ 2 * σ * δ := by positivity
                  linarith
  linarith

end Far

end HighWave

end PhyslibColdAtoms.Scattering
