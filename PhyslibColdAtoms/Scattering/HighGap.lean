/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HighSlopes

/-!
# What the potential does to a wave below the turning point

## Overview

For large angular momentum the wave `u` with the potential and the free wave `v` both rise up to the turning point `b`. The
difference of `u'/u` and `v'/v` there is `∫ U(s) u(s)v(s)/(u(b)v(b)) ds`, up to what comes from the core, and that is tiny. With the
slopes of `HighSlopes` this difference and its two slopes in the wave number are small too.

## Key results

* `gap_eq` : the difference as an integral over the potential.
* `gap_slopes` : **the bounds of the difference and its two slopes**.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

variable {U U' : ℝ → ℝ} {l : ℕ} {c c' b κ S D : ℝ} {g : ℝ → ℝ} {J : Set ℝ} {u p v q : ℝ → ℝ → ℝ}
  (h : Rising U l c b κ S g J u p) (h' : Rising (fun _ => 0) l c' b κ S g J v q) {k k₀ s r a : ℝ}
include h h'

/-- The product of the two ratios. -/
noncomputable def pairRatio (u v : ℝ → ℝ → ℝ) (k s r : ℝ) : ℝ := ratio u k s r * ratio v k s r

/-- The difference of `u'/u` and `v'/v`. -/
noncomputable def gap (u p v q : ℝ → ℝ → ℝ) (k r : ℝ) : ℝ := logSlope u p k r - logSlope v q k r

lemma pairRatio_mem (hk : k ∈ J) (hs : c < s) (hs' : c' < s) (hsr : s ≤ r) (hr : r ≤ b) : pairRatio u v k s r ∈ Ioc 0 1 := by
  have h1 := h.ratio_mem hk hs hsr hr
  have h2 := h'.ratio_mem hk hs' hsr hr
  exact ⟨mul_pos h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1.le zero_le_one).trans (one_mul _).le⟩

lemma continuousOn_pairRatio (hk : k ∈ J) (ha : c < a) (ha' : c' < a) (r : ℝ) : ContinuousOn (fun s => pairRatio u v k s r) (Ici a) :=
  ((h.continuousOn_ratio hk r).mono fun _ hs => ha.trans_le hs).mul ((h'.continuousOn_ratio hk r).mono fun _ hs => ha'.trans_le hs)

/-- **The difference as an integral over the potential.** -/
theorem gap_eq (hk : k ∈ J) (ha : c < a) (ha' : c' < a) (har : a ≤ r) (hr : r ≤ b) :
    gap u p v q k r = gap u p v q k a * pairRatio u v k a r + ∫ s in a..r, U s * pairRatio u v k s r := by
  have u1 := h.pos k hk r ⟨ha.trans_le har, hr⟩
  have u2 := h.pos k hk a ⟨ha, har.trans hr⟩
  have v1 := h'.pos k hk r ⟨ha'.trans_le har, hr⟩
  have v2 := h'.pos k hk a ⟨ha', har.trans hr⟩
  have t1 := h.tail k hk a ha
  have t2 := h'.tail k hk a ha'
  set F : ℝ → ℝ := fun s => (p k s * v k s - u k s * q k s) / (u k r * v k r) with hF
  have ac : AbsolutelyContinuousOnInterval F a r := by
    have := (((t1.ac_slope le_rfl har).mul (t2.ac_value le_rfl har)).sub ((t1.ac_value le_rfl har).mul (t2.ac_slope le_rfl har))).const_mul
      (u k r * v k r)⁻¹
    refine this.congr fun s _ => ?_
    simp only [hF, Pi.sub_apply, Pi.mul_apply]
    rw [div_eq_inv_mul]
  have e1 : ∫ s in a..r, U s * pairRatio u v k s r = F r - F a := by
    rw [← ac.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [t1.eq, t2.eq] with s e1 e2 hs
    rw [uIoc_of_le har] at hs
    have d5 : HasDerivAt F _ s := (((e1 hs.1).mul (t2.hasDerivAt s hs.1.le)).sub ((t1.hasDerivAt s hs.1.le).mul (e2 hs.1))).div_const (u k r * v k r)
    rw [d5.deriv, pairRatio, ratio, ratio]
    field_simp
    ring
  rw [e1]
  simp only [hF, gap, logSlope, pairRatio, ratio]
  field_simp
  ring

lemma contDiffAt_gap (hk : k ∈ J) (hr : r ∈ Ioc c b) (hr' : r ∈ Ioc c' b) : ContDiffAt ℝ 2 (fun k => gap u p v q k r) k :=
  ((h.smooth k hk r hr).2.div (h.smooth k hk r hr).1 (h.pos k hk r hr).ne').sub
    ((h'.smooth k hk r hr').2.div (h'.smooth k hk r hr').1 (h'.pos k hk r hr').ne')

lemma contDiffAt_pairRatio (hk : k ∈ J) (hs : c < s) (hs' : c' < s) (hsr : s ≤ r) (hr : r ≤ b) :
    ContDiffAt ℝ 2 (fun k => pairRatio u v k s r) k :=
  ((h.smooth k hk s ⟨hs, hsr.trans hr⟩).1.div (h.smooth k hk r ⟨hs.trans_le hsr, hr⟩).1 (h.pos k hk r ⟨hs.trans_le hsr, hr⟩).ne').mul
    ((h'.smooth k hk s ⟨hs', hsr.trans hr⟩).1.div (h'.smooth k hk r ⟨hs'.trans_le hsr, hr⟩).1 (h'.pos k hk r ⟨hs'.trans_le hsr, hr⟩).ne')

/-- The sum of the two drifts. -/
noncomputable def pairDrift (u v : ℝ → ℝ → ℝ) (c c' k s r : ℝ) : ℝ := drift u c k s r + drift v c' k s r

/-- Its slope. -/
noncomputable def pairDriftSlope (u v : ℝ → ℝ → ℝ) (c c' k s r : ℝ) : ℝ := driftSlope u c k s r + driftSlope v c' k s r

lemma hasDerivAt_pairRatio (hk : k ∈ J) (hs : c < s) (hs' : c' < s) (hsr : s ≤ r) (hr : r ≤ b) :
    HasDerivAt (fun k => pairRatio u v k s r) (pairRatio u v k s r * pairDrift u v c c' k s r) k ∧
    HasDerivAt (fun k => pairRatio u v k s r * pairDrift u v c c' k s r)
      (pairRatio u v k s r * (pairDrift u v c c' k s r ^ 2 + pairDriftSlope u v c c' k s r)) k := by
  have h1 : HasDerivAt (fun k => pairRatio u v k s r) (pairRatio u v k s r * pairDrift u v c c' k s r) k := by
    refine ((h.hasDerivAt_ratio hk hs hsr hr).mul (h'.hasDerivAt_ratio hk hs' hsr hr)).congr_deriv ?_
    rw [pairRatio, pairDrift]; ring
  refine ⟨h1, (h1.mul ((h.hasDerivAt_drift hk hs hsr hr).add (h'.hasDerivAt_drift hk hs' hsr hr))).congr_deriv ?_⟩
  change _ * _ * pairDrift u v c c' k s r + _ * (driftSlope u c k s r + driftSlope v c' k s r) = _
  rw [pairDriftSlope]; ring

lemma pairDrift_mem (hκ : 1 ≤ κ * S) (hk : k ∈ J) (hs : c < s) (hs' : c' < s) (hsr : s ≤ r) (hr : r ≤ b) :
    pairDrift u v c c' k s r ∈ Icc 0 (2 * S) ∧ pairDrift u v c c' k s r ^ 2 + pairDriftSlope u v c c' k s r ∈ Icc 0 (10 * S ^ 2) := by
  obtain ⟨a1, a2⟩ := h.drift_mem hk hs hsr hr
  obtain ⟨b1, b2⟩ := h'.drift_mem hk hs' hsr hr
  obtain ⟨c1, c2⟩ := h.driftSlope_mem hκ hk hs hsr hr
  obtain ⟨d1, d2⟩ := h'.driftSlope_mem hκ hk hs' hsr hr
  have e1 : 0 ≤ pairDrift u v c c' k s r := add_nonneg a1 b1
  have e2 : pairDrift u v c c' k s r ≤ 2 * S := by rw [pairDrift]; linarith
  refine ⟨⟨e1, e2⟩, by rw [pairDriftSlope]; positivity, ?_⟩
  have := pow_le_pow_left₀ e1 e2 2
  rw [pairDriftSlope]
  nlinarith

/-- **The ratio and its slopes.** -/
lemma pairRatio_slopes (hκ : 1 ≤ κ * S) (hk : k₀ ∈ J) (hs : c < s) (hs' : c' < s) (hsr : s ≤ r) (hr : r ≤ b) :
    SlopesLe (fun k => pairRatio u v k s r) k₀ (10 * pairRatio u v k₀ s r) S := by
  have hS := h.S_nonneg hk ⟨hs.trans_le hsr, hr⟩
  obtain ⟨p1, -⟩ := pairRatio_mem h h' hk hs hs' hsr hr
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := pairDrift_mem h h' hκ hk hs hs' hsr hr
  refine SlopesLe.of_hasDerivAt (contDiffAt_pairRatio h h' hk hs hs' hsr hr) ?_ (hasDerivAt_pairRatio h h' hk hs hs' hsr hr).2 ?_ ?_ ?_
  · filter_upwards [h.isOpen.mem_nhds hk] with k hk using (hasDerivAt_pairRatio h h' hk hs hs' hsr hr).1
  · rw [Real.norm_of_nonneg p1.le]; linarith
  · rw [Real.norm_of_nonneg (mul_nonneg p1.le d1)]
    calc pairRatio u v k₀ s r * pairDrift u v c c' k₀ s r ≤ pairRatio u v k₀ s r * (2 * S) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg p1.le hS]
  · rw [Real.norm_of_nonneg (mul_nonneg p1.le d3)]
    calc _ ≤ pairRatio u v k₀ s r * (10 * S ^ 2) := by gcongr
      _ = _ := by ring

/-- The difference near the core. -/
lemma gap_near_slopes (hκ : 1 ≤ κ * S) (hS1 : 1 ≤ S) (hk : k₀ ∈ J) (ha : a ∈ Ioc c b) (ha' : a ∈ Ioc c' b) {Y : ℝ}
    (hY : |gap u p v q k₀ a| ≤ Y) : SlopesLe (fun k => gap u p v q k a) k₀ (Y + 3 * κ / g a) S := by
  have hY0 := (abs_nonneg _).trans hY
  have g1 := h.g_pos a ha
  obtain ⟨r1, r2⟩ := h.range k₀ hk
  have hκ0 : 0 < κ := r1.trans_le r2
  obtain ⟨a1, a2⟩ := h.rate_mem hk ha
  obtain ⟨b1, b2⟩ := h'.rate_mem hk ha'
  obtain ⟨a3, a4⟩ := h.share_mem hk ha
  obtain ⟨b3, b4⟩ := h'.share_mem hk ha'
  obtain ⟨a5, a6⟩ := h.shareSlope_mem hk ha
  obtain ⟨b5, b6⟩ := h'.shareSlope_mem hk ha'
  have hG : 0 < κ / g a := by positivity
  have e3 : 3 * κ / g a = 3 * (κ / g a) := by ring
  refine SlopesLe.of_hasDerivAt (h := fun k => -(2 * k * share u c k a) - -(2 * k * share v c' k a))
    (h' := -(2 * share u c k₀ a + 2 * k₀ * shareSlope u c k₀ a) - -(2 * share v c' k₀ a + 2 * k₀ * shareSlope v c' k₀ a))
    (contDiffAt_gap h h' hk ha ha') ?_ ?_ ?_ ?_ ?_
  · filter_upwards [h.isOpen.mem_nhds hk] with k hk using (h.hasDerivAt_logSlope hk ha).sub (h'.hasDerivAt_logSlope hk ha')
  · have dd : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' k₀ → HasDerivAt (fun k => -(2 * k * f k)) (-(2 * f k₀ + 2 * k₀ * f')) k₀ :=
      fun hf => ((((hasDerivAt_id' k₀).const_mul 2).mul hf).neg).congr_deriv (by ring)
    exact (dd (h.hasDerivAt_share hk ha)).sub (dd (h'.hasDerivAt_share hk ha'))
  · rw [Real.norm_eq_abs, e3]; linarith
  · rw [Real.norm_eq_abs, e3]
    have h1 : |-(2 * k₀ * share u c k₀ a) - -(2 * k₀ * share v c' k₀ a)| ≤ κ / g a := by rw [abs_le]; constructor <;> linarith
    nlinarith [mul_nonneg hY0 (zero_le_one.trans hS1)]
  · rw [Real.norm_eq_abs, e3]
    have one : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 / (2 * g a) → 0 ≤ y → y ≤ 2 * S * x → 0 ≤ 2 * x + 2 * k₀ * y ∧ 2 * x + 2 * k₀ * y ≤ 3 * (κ / g a) * S :=
      fun {x y} x0 x1 y0 y1 => by
      refine ⟨by positivity, ?_⟩
      calc 2 * x + 2 * k₀ * y ≤ 2 * (1 / (2 * g a)) + 2 * κ * (2 * S * (1 / (2 * g a))) := by
            gcongr
            exact y1.trans (by gcongr)
        _ = 1 / g a + 2 * (κ / g a) * S := by field_simp
        _ ≤ κ * S / g a + 2 * (κ / g a) * S := by gcongr
        _ = _ := by ring
    obtain ⟨m1, m2⟩ := one a3 a4 a5 a6
    obtain ⟨m3, m4⟩ := one b3 b4 b5 b6
    have h1 : |-(2 * share u c k₀ a + 2 * k₀ * shareSlope u c k₀ a) - -(2 * share v c' k₀ a + 2 * k₀ * shareSlope v c' k₀ a)| ≤
        3 * (κ / g a) * S := by rw [abs_le]; constructor <;> linarith
    refine h1.trans ?_
    have h2 : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
    calc 3 * (κ / g a) * S ≤ 3 * (κ / g a) * S ^ 2 := by gcongr
      _ ≤ _ := by gcongr; linarith

/-- **The difference at the distance `b` and its two slopes in the wave number.** `W` bounds the potential times the ratio of the
waves, and `Y` the difference near the core. -/
theorem gap_slopes (hU : Measurable U) (hD : ∀ s, a < s → |U s| ≤ D) (hκ : 1 ≤ κ * S) (hS1 : 1 ≤ S) (hk : k₀ ∈ J) (ha : c < a) (ha' : c' < a)
    (hab : a ≤ b) {Y A : ℝ} (hY : |gap u p v q k₀ a| ≤ Y) {W : ℝ → ℝ} (hW : IntervalIntegrable W volume a b)
    (hUW : ∀ s ∈ Ioc a b, |U s| * pairRatio u v k₀ s b ≤ W s) (hA : ∫ s in a..b, W s ≤ A) :
    SlopesLe (fun k => gap u p v q k b) k₀ (4 * ((Y + 3 * κ / g a) * (10 * pairRatio u v k₀ a b)) + 10 * A) S := by
  have hS : 0 ≤ S := zero_le_one.trans hS1
  have hJ := h.isOpen.mem_nhds hk
  have s1 := (gap_near_slopes h h' hκ hS1 hk ⟨ha, hab⟩ ⟨ha', hab⟩ hY).mul hS (pairRatio_slopes h h' hκ hk ha ha' hab le_rfl)
  -- the integral over the potential
  have hI : Ι a b = Ioc a b := uIoc_of_le hab
  have hD0 : ∀ s ∈ Ioc a b, 0 ≤ D := fun s hs => (abs_nonneg _).trans (hD s hs.1)
  have m0 : ∀ {k}, k ∈ J → AEStronglyMeasurable (fun s => U s * pairRatio u v k s b) (volume.restrict (Ioc a b)) := fun hk =>
    hU.aestronglyMeasurable.mul (((continuousOn_pairRatio h h' hk ha ha' b).mono fun (s : ℝ) (hs : s ∈ Ioc a b) => mem_Ici.2 hs.1.le).aestronglyMeasurable measurableSet_Ioc)
  have m1 : ∀ {k}, k ∈ J → AEStronglyMeasurable (fun s => pairDrift u v c c' k s b) (volume.restrict (Ioc a b)) := fun hk =>
    (((h.continuousOn_drift hk ⟨ha.trans_le hab, le_rfl⟩).mono (Ioc_subset_Ioc_left ha.le)).add
      ((h'.continuousOn_drift hk ⟨ha'.trans_le hab, le_rfl⟩).mono (Ioc_subset_Ioc_left ha'.le))).aestronglyMeasurable measurableSet_Ioc
  have dmem := fun {k s} (hk : k ∈ J) (hs : s ∈ Ioc a b) => pairDrift_mem h h' hκ hk (ha.trans hs.1) (ha'.trans hs.1) hs.2 le_rfl
  have pmem := fun {k s} (hk : k ∈ J) (hs : s ∈ Ioc a b) => pairRatio_mem h h' hk (ha.trans hs.1) (ha'.trans hs.1) hs.2 le_rfl
  have dv := fun {k s} (hk : k ∈ J) (hs : s ∈ Ioc a b) => hasDerivAt_pairRatio h h' hk (ha.trans hs.1) (ha'.trans hs.1) hs.2 le_rfl
  have bd : ∀ {k s y C}, k ∈ J → s ∈ Ioc a b → y ∈ Icc 0 C → ‖U s * (pairRatio u v k s b * y)‖ ≤ D * C := fun {k s y C} hk hs hy => by
    obtain ⟨p1, p2⟩ := pmem hk hs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg p1.le hy.1)]
    calc _ ≤ D * (1 * C) := mul_le_mul (hD s hs.1) (mul_le_mul p2 hy.2 hy.1 zero_le_one) (mul_nonneg p1.le hy.1) (hD0 s hs)
      _ = _ := by ring
  have i0 : ∀ {k}, k ∈ J → IntervalIntegrable (fun s => U s * pairRatio u v k s b) volume a b := fun {k} hk => by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (Integrable.mono' (g := fun _ => D * 1) (integrableOn_const (by simp)) (m0 hk) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simpa using bd (y := 1) (C := 1) hk hs ⟨zero_le_one, le_rfl⟩
  have d1 : ∀ k ∈ J, IntervalIntegrable (fun s => U s * (pairRatio u v k s b * pairDrift u v c c' k s b)) volume a b ∧
      HasDerivAt (fun k => ∫ s in a..b, U s * pairRatio u v k s b)
      (∫ s in a..b, U s * (pairRatio u v k s b * pairDrift u v c c' k s b)) k := fun k hk => by
    refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun k s => U s * pairRatio u v k s b) (F' := fun k s => U s * (pairRatio u v k s b * pairDrift u v c c' k s b))
      (bound := fun _ => D * (2 * S)) (h.isOpen.mem_nhds hk)
      ?_ (i0 hk) ?_ ?_ (by simp) ?_
    · filter_upwards [h.isOpen.mem_nhds hk] with k hk
      rw [hI]; exact m0 hk
    · rw [hI]
      exact ((m0 hk).mul (m1 hk)).congr (ae_of_all _ fun s => mul_assoc _ _ _)
    · refine ae_of_all _ fun s hs k hk => ?_
      rw [hI] at hs
      exact bd hk hs (dmem hk hs).1
    · refine ae_of_all _ fun s hs k hk => ?_
      rw [hI] at hs
      exact (dv hk hs).1.const_mul _
  have m2 : AEStronglyMeasurable (fun s => U s * (pairRatio u v k₀ s b * (pairDrift u v c c' k₀ s b ^ 2 + pairDriftSlope u v c c' k₀ s b)))
      (volume.restrict (Ioc a b)) := by
    -- a limit of difference quotients
    classical
    have hseq : Tendsto (fun n : ℕ => k₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 k₀) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add k₀
    have m3 : ∀ {k}, k ∈ J → AEStronglyMeasurable (fun s => U s * (pairRatio u v k s b * pairDrift u v c c' k s b)) (volume.restrict (Ioc a b)) :=
      fun hk => ((m0 hk).mul (m1 hk)).congr (ae_of_all _ fun s => mul_assoc _ _ _)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) s => if k₀ + 1 / ((n : ℝ) + 1) ∈ J then
      (1 / ((n : ℝ) + 1))⁻¹ * (U s * (pairRatio u v (k₀ + 1 / ((n : ℝ) + 1)) s b * pairDrift u v c c' (k₀ + 1 / ((n : ℝ) + 1)) s b) -
        U s * (pairRatio u v k₀ s b * pairDrift u v c c' k₀ s b)) else 0) (fun n => ?_) ?_
    · by_cases hn : k₀ + 1 / ((n : ℝ) + 1) ∈ J
      · simp only [ite_eq_left hn]
        exact ((m3 hn).sub (m3 hk)).const_mul _
      · simp only [ite_eq_right hn]; exact aestronglyMeasurable_const
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h1 := (hasDerivAt_iff_tendsto_slope.1 ((dv hk hs).2.const_mul (U s))).comp (tendsto_nhdsWithin_iff.2 ⟨hseq,
        Eventually.of_forall fun n => by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact ne_of_gt (by linarith)⟩)
      refine h1.congr' ?_
      filter_upwards [hseq hJ] with n hn
      have hn' : k₀ + 1 / ((n : ℝ) + 1) ∈ J := hn
      rw [ite_eq_left hn', Function.comp, slope_def_field, add_sub_cancel_left, div_eq_inv_mul]
  have d2 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := a) (b := b) (x₀ := k₀)
    (F := fun k s => U s * (pairRatio u v k s b * pairDrift u v c c' k s b))
    (F' := fun k s => U s * (pairRatio u v k s b * (pairDrift u v c c' k s b ^ 2 + pairDriftSlope u v c c' k s b)))
    (bound := fun _ => D * (10 * S ^ 2)) hJ (by
      filter_upwards [hJ] with k hk
      rw [hI]
      exact ((m0 hk).mul (m1 hk)).congr (ae_of_all _ fun s => mul_assoc _ _ _)) (d1 k₀ hk).1 (by rw [hI]; exact m2)
    (ae_of_all _ fun s hs k hk => by
      rw [hI] at hs
      exact bd hk hs (dmem hk hs).2) (by simp)
    (ae_of_all _ fun s hs k hk => by
      rw [hI] at hs
      exact (dv hk hs).2.const_mul _)
  have hA0 : 0 ≤ A := le_trans (intervalIntegral.integral_nonneg_of_ae_restrict hab (by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have ne1 : ∀ᵐ y : ℝ, y ≠ a := by simp [ae_iff]
    filter_upwards [ne1] with s hs hs'
    have hs2 : s ∈ Ioc a b := ⟨lt_of_le_of_ne hs'.1 hs.symm, hs'.2⟩
    exact (mul_nonneg (abs_nonneg _) (pmem hk hs2).1.le).trans (hUW s hs2))) hA
  have sz : ∀ {f : ℝ → ℝ} {C : ℝ}, 0 ≤ C → (∀ s ∈ Ioc a b, f s ∈ Icc 0 C) → ‖∫ s in a..b, U s * (pairRatio u v k₀ s b * f s)‖ ≤ A * C :=
    fun {f C} hC hf => by
    refine (intervalIntegral.norm_integral_le_of_norm_le hab (g := fun s => W s * C) (ae_of_all _ fun s hs => ?_) (hW.mul_const C)).trans ?_
    · obtain ⟨p1, -⟩ := pmem hk hs
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg p1.le (hf s hs).1), ← mul_assoc]
      exact mul_le_mul (hUW s hs) (hf s hs).2 (hf s hs).1 ((mul_nonneg (abs_nonneg _) p1.le).trans (hUW s hs))
    · rw [intervalIntegral.integral_mul_const]; gcongr
  have s2 : SlopesLe (fun k => ∫ s in a..b, U s * pairRatio u v k s b) k₀ (10 * A) S := by
    refine SlopesLe.of_hasDerivAt ?_ (by filter_upwards [hJ] with k hk using (d1 k hk).2) d2.2 ?_ ?_ ?_
    · refine ((contDiffAt_gap h h' hk ⟨ha.trans_le hab, le_rfl⟩ ⟨ha'.trans_le hab, le_rfl⟩).sub
        ((contDiffAt_gap h h' hk ⟨ha, hab⟩ ⟨ha', hab⟩).mul (contDiffAt_pairRatio h h' hk ha ha' hab le_rfl))).congr_of_eventuallyEq ?_
      filter_upwards [hJ] with k hk
      rw [gap_eq h h' hk ha ha' hab le_rfl]
      ring
    · have := sz (f := fun _ => 1) zero_le_one fun _ _ => ⟨zero_le_one, le_rfl⟩
      simp only [mul_one] at this
      linarith
    · refine (sz (by positivity) fun s hs => (dmem hk hs).1).trans ?_
      nlinarith [mul_nonneg hA0 hS]
    · refine (sz (by positivity) fun s hs => (dmem hk hs).2).trans (le_of_eq ?_)
      ring
  refine (s1.add s2).congr ?_
  filter_upwards [hJ] with k hk using gap_eq h h' hk ha ha' hab le_rfl

end PhyslibColdAtoms.Scattering
