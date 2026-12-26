/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FarSlopes

/-!
# Waves below the turning point as functions of the energy

## Overview

Up to the turning point a wave `u` of large angular momentum rises, `u'/u ≥ g`. How `u'/u` depends on the wave number `k` is then
simple: `∂(u'/u)/∂k = -2k ∫ u²/u(r)²`, and the integral is at most `1/(2g)`. The ratio of the wave at two distances follows, and
its slopes too. All of them are bounded by powers of one length, `S = ∫ k/g`, which is about the turning point itself.

## Key results

* `Rising` : a family of rising waves.
* `Rising.hasDerivAt_logSlope` : **the slope of `u'/u` in the wave number**.
* `Rising.hasDerivAt_ratio`, `Rising.hasDerivAt_share`, `Rising.hasDerivAt_drift` : the ratio of two values, and its slopes.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-- **A family of rising waves** between the core `c` and a distance `b`, one for each wave number in `J`. `g` bounds `u'/u` from
below, and `S` bounds `∫ κ/g`. -/
structure Rising (U : ℝ → ℝ) (l : ℕ) (c b κ S : ℝ) (g : ℝ → ℝ) (J : Set ℝ) (u p : ℝ → ℝ → ℝ) : Prop where
  c_nonneg : 0 ≤ c
  isOpen : IsOpen J
  range : ∀ k ∈ J, 0 < k ∧ k ≤ κ
  tail : ∀ k ∈ J, ∀ ρ, c < ρ → TailWave U l k ρ (u k) (p k)
  g_pos : ∀ r ∈ Ioc c b, 0 < g r
  g_anti : AntitoneOn g (Ioc c b)
  g_int : IntegrableOn (fun r => κ / g r) (Ioc c b)
  g_le : ∫ r in Ioc c b, κ / g r ≤ S
  pos : ∀ k ∈ J, ∀ r ∈ Ioc c b, 0 < u k r
  rises : ∀ k ∈ J, ∀ r ∈ Ioc c b, g r * u k r ≤ p k r
  wronskian : ∀ k ∈ J, ∀ k' ∈ J, Tendsto (fun r => p k r * u k' r - u k r * p k' r) (𝓝[>] c) (𝓝 0)
  smooth : ∀ k ∈ J, ∀ r ∈ Ioc c b, ContDiffAt ℝ 2 (fun k => u k r) k ∧ ContDiffAt ℝ 2 (fun k => p k r) k

namespace Rising

variable {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ} {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : Rising U l c b κ S g J u p)
  {k k' s r : ℝ}
include h

/-! ## A. The wave as a function of the distance -/

lemma hasDerivAt (hk : k ∈ J) (hr : c < r) : HasDerivAt (u k) (p k r) r := (h.tail k hk r hr).hasDerivAt r le_rfl

lemma continuousOn_u (hk : k ∈ J) : ContinuousOn (u k) (Ioi c) := fun _ hr => (h.hasDerivAt hk hr).continuousAt.continuousWithinAt

lemma continuousOn_p (hk : k ∈ J) : ContinuousOn (p k) (Ioi c) := fun r hr => by
  have hr : c < r := hr
  have h1 : c < (c + r) / 2 := by linarith
  have h2 : (c + r) / 2 < r := by linarith
  have h3 := ((h.tail k hk _ h1).ac_slope le_rfl (by linarith : (c + r) / 2 ≤ r + 1)).continuousOn
  rw [uIcc_of_le (by linarith)] at h3
  exact (h3.continuousAt (Icc_mem_nhds h2 (by linarith))).continuousWithinAt

lemma p_nonneg (hk : k ∈ J) (hr : r ∈ Ioc c b) : 0 ≤ p k r :=
  (mul_nonneg (h.g_pos r hr).le (h.pos k hk r hr).le).trans (h.rises k hk r hr)

lemma mono (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) : u k s ≤ u k r := by
  have hsub : Icc s r ⊆ Ioc c b := fun x hx => ⟨hs.trans_le hx.1, hx.2.trans hr⟩
  refine monotoneOn_of_deriv_nonneg (convex_Icc s r) ((h.continuousOn_u hk).mono fun x hx => (hsub hx).1)
    (fun x hx => (h.hasDerivAt hk (hsub (interior_subset hx)).1).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    (left_mem_Icc.2 hsr) (right_mem_Icc.2 hsr) hsr
  rw [(h.hasDerivAt hk (hsub (interior_subset hx)).1).deriv]
  exact h.p_nonneg hk (hsub (interior_subset hx))

/-- `u'/u`. -/
noncomputable def _root_.PhyslibColdAtoms.Scattering.logSlope (u p : ℝ → ℝ → ℝ) (k r : ℝ) : ℝ := p k r / u k r

/-- The ratio `u(s)/u(r)`. -/
noncomputable def _root_.PhyslibColdAtoms.Scattering.ratio (u : ℝ → ℝ → ℝ) (k s r : ℝ) : ℝ := u k s / u k r

/-- `∫ u²/u(r)²`, from the core to `r`. -/
noncomputable def _root_.PhyslibColdAtoms.Scattering.share (u : ℝ → ℝ → ℝ) (c k r : ℝ) : ℝ := ∫ s in c..r, ratio u k s r ^ 2

lemma ratio_mem (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) : ratio u k s r ∈ Ioc 0 1 := by
  have h1 := h.pos k hk s ⟨hs, hsr.trans hr⟩
  have h2 := h.pos k hk r ⟨hs.trans_le hsr, hr⟩
  exact ⟨div_pos h1 h2, (div_le_one h2).2 (h.mono hk hs hsr hr)⟩

lemma continuousOn_ratio (hk : k ∈ J) (r : ℝ) : ContinuousOn (fun s => ratio u k s r) (Ioi c) := (h.continuousOn_u hk).div_const _

/-- Products of ratios can be integrated from the core on. -/
lemma integrableOn_ratio_mul (hk : k ∈ J) (hk' : k' ∈ J) (hr : r ∈ Ioc c b) :
    IntegrableOn (fun s => ratio u k s r * ratio u k' s r) (Ioc c r) := by
  refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const (by simp)) ?_ ?_
  · have c1 : ContinuousOn (fun s => ratio u k s r * ratio u k' s r) (Ioi c) := (h.continuousOn_ratio hk r).mul (h.continuousOn_ratio hk' r)
    exact (c1.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h1 := h.ratio_mem hk hs.1 hs.2 hr.2
    have h2 := h.ratio_mem hk' hs.1 hs.2 hr.2
    rw [Real.norm_of_nonneg (mul_nonneg h1.1.le h2.1.le)]
    exact (mul_le_mul h1.2 h2.2 h2.1.le zero_le_one).trans (one_mul _).le

/-- **The Wronskian** of the waves of two wave numbers, divided by both waves. -/
lemma logSlope_sub (hk : k ∈ J) (hk' : k' ∈ J) (hr : r ∈ Ioc c b) :
    logSlope u p k r - logSlope u p k' r = (k' ^ 2 - k ^ 2) * ∫ s in c..r, ratio u k s r * ratio u k' s r := by
  have p1 := h.pos k hk r hr
  have p2 := h.pos k' hk' r hr
  set F : ℝ → ℝ := fun s => (p k s * u k' s - u k s * p k' s) / (u k r * u k' r) with hF
  have i1 := h.integrableOn_ratio_mul hk hk' hr
  have hinc : ∀ ρ, c < ρ → ρ ≤ r → F r - F ρ = (k' ^ 2 - k ^ 2) * ∫ s in ρ..r, ratio u k s r * ratio u k' s r := fun ρ hρ hρr => by
    have t1 := h.tail k hk ρ hρ
    have t2 := h.tail k' hk' ρ hρ
    have ac : AbsolutelyContinuousOnInterval F ρ r := by
      have := (((t1.ac_slope le_rfl hρr).mul (t2.ac_value le_rfl hρr)).sub ((t1.ac_value le_rfl hρr).mul (t2.ac_slope le_rfl hρr))).const_mul
        (u k r * u k' r)⁻¹
      refine this.congr fun s _ => ?_
      simp only [hF, Pi.sub_apply, Pi.mul_apply]
      rw [div_eq_inv_mul]
    rw [← ac.integral_deriv_eq_sub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [t1.eq, t2.eq] with s e1 e2 hs
    rw [uIoc_of_le hρr] at hs
    have d1 := e1 hs.1
    have d2 := e2 hs.1
    have d3 := t1.hasDerivAt s hs.1.le
    have d4 := t2.hasDerivAt s hs.1.le
    have d5 : HasDerivAt F _ s := ((d1.mul d4).sub (d3.mul d2)).div_const (u k r * u k' r)
    rw [d5.deriv, ratio, ratio]
    field_simp
    ring
  have l1 : Tendsto (fun ρ => F r - F ρ) (𝓝[>] c) (𝓝 (F r - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have := (h.wronskian k hk k' hk').div_const (u k r * u k' r)
    rwa [zero_div] at this
  have l2 : Tendsto (fun ρ => (k' ^ 2 - k ^ 2) * ∫ s in ρ..r, ratio u k s r * ratio u k' s r) (𝓝[>] c)
      (𝓝 ((k' ^ 2 - k ^ 2) * ∫ s in c..r, ratio u k s r * ratio u k' s r)) := by
    refine Tendsto.const_mul _ ?_
    have h3 : IntervalIntegrable (fun s => ratio u k s r * ratio u k' s r) volume c r := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).2 i1
    have h4 := (intervalIntegral.continuousOn_primitive_interval_left (a := c) (b := r)
      (f := fun s => ratio u k s r * ratio u k' s r) (μ := volume) (by
        rw [uIcc_of_le hr.1.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact i1)) c left_mem_uIcc
    refine h4.tendsto.mono_left ?_
    rw [uIcc_of_le hr.1.le]
    exact nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT hr.1) Ioc_subset_Icc_self)
  have e : F r = logSlope u p k r - logSlope u p k' r := by
    simp only [hF, logSlope]
    field_simp
  rw [← e]
  have := tendsto_nhds_unique (l1.congr' (by
    filter_upwards [Ioc_mem_nhdsGT hr.1] with ρ hρ using hinc ρ hρ.1 hρ.2)) l2
  rwa [sub_zero] at this

/-- **The share is small**: `∫ u²/u(r)² ≤ 1/(2g(r))`. -/
lemma share_mem (hk : k ∈ J) (hr : r ∈ Ioc c b) : share u c k r ∈ Icc 0 (1 / (2 * g r)) := by
  have p1 := h.pos k hk r hr
  have g1 := h.g_pos r hr
  refine ⟨intervalIntegral.integral_nonneg hr.1.le fun s _ => sq_nonneg _, ?_⟩
  have i1 : IntegrableOn (fun s => ratio u k s r ^ 2) (Ioc c r) := by
    simpa only [sq] using h.integrableOn_ratio_mul hk hk hr
  have step : ∀ ρ, c < ρ → ρ ≤ r → ∫ s in ρ..r, ratio u k s r ^ 2 ≤ 1 / (2 * g r) := fun ρ hρ hρr => by
    have hsub : uIcc ρ r ⊆ Ioi c := by rw [uIcc_of_le hρr]; exact fun s hs => hρ.trans_le hs.1
    have cu := (h.continuousOn_u hk).mono hsub
    have cp := (h.continuousOn_p hk).mono hsub
    have e1 : ∫ s in ρ..r, 2 * u k s * p k s = u k r ^ 2 - u k ρ ^ 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => u k s ^ 2) (fun s hs => ?_)
        ((continuousOn_const.mul cu).mul cp).intervalIntegrable
      refine ((h.hasDerivAt hk (hsub hs)).fun_pow 2).congr_deriv ?_
      norm_num
    have h1 : ∫ s in ρ..r, ratio u k s r ^ 2 ≤ ∫ s in ρ..r, (2 * g r * u k r ^ 2)⁻¹ * (2 * u k s * p k s) := by
      refine intervalIntegral.integral_mono_on hρr ((cu.div_const _).pow 2).intervalIntegrable
        (continuousOn_const.mul ((continuousOn_const.mul cu).mul cp)).intervalIntegrable fun s hs => ?_
      have hs' : s ∈ Ioc c b := ⟨hρ.trans_le hs.1, hs.2.trans hr.2⟩
      have g2 := h.g_anti hs' hr hs.2
      have h2 := h.rises k hk s hs'
      have h3 := h.pos k hk s hs'
      have h4 : g r * u k s ≤ p k s := (mul_le_mul_of_nonneg_right g2 h3.le).trans h2
      rw [ratio, div_pow, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * u k s * u k r ^ 2)
      nlinarith
    refine h1.trans ?_
    rw [intervalIntegral.integral_const_mul, e1, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg g1.le (sq_nonneg (u k ρ))]
  have h4 := (intervalIntegral.continuousOn_primitive_interval_left (a := c) (b := r)
      (f := fun s => ratio u k s r ^ 2) (μ := volume) (by
        rw [uIcc_of_le hr.1.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact i1)) c left_mem_uIcc
  have h5 : Tendsto (fun ρ => ∫ s in ρ..r, ratio u k s r ^ 2) (𝓝[>] c) (𝓝 (share u c k r)) := by
    refine h4.tendsto.mono_left ?_
    rw [uIcc_of_le hr.1.le]
    exact nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT hr.1) Ioc_subset_Icc_self)
  refine le_of_tendsto h5 ?_
  filter_upwards [Ioc_mem_nhdsGT hr.1] with ρ hρ using step ρ hρ.1 hρ.2

/-! ## B. The slopes in the wave number -/

lemma continuousAt_ratio (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) : ContinuousAt (fun k => ratio u k s r) k :=
  (h.smooth k hk s ⟨hs, hsr.trans hr⟩).1.continuousAt.div (h.smooth k hk r ⟨hs.trans_le hsr, hr⟩).1.continuousAt
    (h.pos k hk r ⟨hs.trans_le hsr, hr⟩).ne'

/-- **The slope of `u'/u` in the wave number.** -/
theorem hasDerivAt_logSlope (hk : k ∈ J) (hr : r ∈ Ioc c b) :
    HasDerivAt (fun k => logSlope u p k r) (-(2 * k * share u c k r)) k := by
  have hJ := h.isOpen.mem_nhds hk
  have hlim : Tendsto (fun k' => ∫ s in c..r, ratio u k s r * ratio u k' s r) (𝓝 k) (𝓝 (share u c k r)) := by
    have e : share u c k r = ∫ s in c..r, ratio u k s r * ratio u k s r := by simp only [share, sq]
    rw [e]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (by simp) ?_
    · filter_upwards [hJ] with k' hk'
      rw [uIoc_of_le hr.1.le]
      exact (h.integrableOn_ratio_mul hk hk' hr).aestronglyMeasurable
    · filter_upwards [hJ] with k' hk'
      refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le hr.1.le] at hs
      have h1 := h.ratio_mem hk hs.1 hs.2 hr.2
      have h2 := h.ratio_mem hk' hs.1 hs.2 hr.2
      rw [Real.norm_of_nonneg (mul_nonneg h1.1.le h2.1.le)]
      exact (mul_le_mul h1.2 h2.2 h2.1.le zero_le_one).trans (one_mul _).le
    · refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le hr.1.le] at hs
      exact tendsto_const_nhds.mul (h.continuousAt_ratio hk hs.1 hs.2 hr.2)
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun k' => -((k' + k) * ∫ s in c..r, ratio u k s r * ratio u k' s r)) (𝓝[≠] k) (𝓝 (-(2 * k * share u c k r))) := by
    have h2 : Tendsto (fun k' : ℝ => k' + k) (𝓝 k) (𝓝 (2 * k)) := by
      have := (tendsto_id (x := 𝓝 k)).add_const k
      rw [← two_mul] at this
      exact this
    exact ((h2.mul hlim).neg).mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hJ] with k' hne hk'
  have hne' : k' - k ≠ 0 := sub_ne_zero.2 hne
  have h3 := h.logSlope_sub hk hk' hr
  rw [slope_def_field, show logSlope u p k' r - logSlope u p k r = -(logSlope u p k r - logSlope u p k' r) by ring, h3]
  field_simp
  ring

/-- The slope of `log(u(s)/u(r))`. -/
noncomputable def _root_.PhyslibColdAtoms.Scattering.drift (u : ℝ → ℝ → ℝ) (c k s r : ℝ) : ℝ := ∫ t in s..r, 2 * k * share u c k t

/-- The slope of the share. -/
noncomputable def _root_.PhyslibColdAtoms.Scattering.shareSlope (u : ℝ → ℝ → ℝ) (c k r : ℝ) : ℝ :=
  ∫ s in c..r, 2 * ratio u k s r ^ 2 * drift u c k s r

/-- The slope of the drift. -/
noncomputable def _root_.PhyslibColdAtoms.Scattering.driftSlope (u : ℝ → ℝ → ℝ) (c k s r : ℝ) : ℝ :=
  ∫ t in s..r, (2 * share u c k t + 2 * k * shareSlope u c k t)

lemma continuousOn_logSlope (hk : k ∈ J) : ContinuousOn (logSlope u p k) (Ioc c b) :=
  ((h.continuousOn_p hk).mono Ioc_subset_Ioi_self).div ((h.continuousOn_u hk).mono Ioc_subset_Ioi_self)
    fun r hr => (h.pos k hk r hr).ne'

lemma continuousOn_share (hk : k ∈ J) : ContinuousOn (share u c k) (Ioc c b) := by
  rcases le_or_gt b c with hbc | hbc
  · rw [Ioc_eq_empty (not_lt.2 hbc)]; exact continuousOn_empty _
  have hb : b ∈ Ioc c b := ⟨hbc, le_rfl⟩
  have i1 : IntegrableOn (fun s => ratio u k s b ^ 2) (Ioc c b) := by simpa only [sq] using h.integrableOn_ratio_mul hk hk hb
  have c1 := (intervalIntegral.continuousOn_primitive_interval (a := c) (b := b) (μ := volume) (f := fun s => ratio u k s b ^ 2) (by
    rw [uIcc_of_le hbc.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact i1)).mono (s := uIcc c b) (t := Ioc c b) (by
      rw [uIcc_of_le hbc.le]; exact Ioc_subset_Icc_self)
  have c2 : ContinuousOn (fun t => u k b ^ 2 / u k t ^ 2) (Ioc c b) := continuousOn_const.div
    (((h.continuousOn_u hk).mono Ioc_subset_Ioi_self).pow 2) fun t ht => (pow_pos (h.pos k hk t ht) 2).ne'
  refine (c2.mul c1).congr fun t ht => ?_
  change share u c k t = u k b ^ 2 / u k t ^ 2 * ∫ s in c..t, ratio u k s b ^ 2
  rw [share, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have := (h.pos k hk t ht).ne'
  have := (h.pos k hk b hb).ne'
  simp only [ratio]
  field_simp

lemma rate_mem (hk : k ∈ J) (hr : r ∈ Ioc c b) : 2 * k * share u c k r ∈ Icc 0 (κ / g r) := by
  obtain ⟨h1, h2⟩ := h.share_mem hk hr
  obtain ⟨h3, h4⟩ := h.range k hk
  have g1 := h.g_pos r hr
  have hκ0 : 0 ≤ κ := h3.le.trans h4
  refine ⟨by positivity, ?_⟩
  calc 2 * k * share u c k r ≤ 2 * κ * (1 / (2 * g r)) := by gcongr
    _ = _ := by field_simp

lemma integrable_rate (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) : IntervalIntegrable (fun t => κ / g t) volume s r :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hsr).2 (h.g_int.mono_set (Ioc_subset_Ioc hs.le hr))

lemma integral_rate_le (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) : ∫ t in s..r, κ / g t ≤ S := by
  rw [intervalIntegral.integral_of_le hsr]
  refine (setIntegral_mono_set h.g_int ?_ (ae_of_all _ (Ioc_subset_Ioc hs.le hr))).trans h.g_le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have := h.g_pos t ht
  have := h.range k hk
  exact div_nonneg (this.1.le.trans this.2) (h.g_pos t ht).le

omit h in
lemma uIcc_sub (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) : uIcc s r ⊆ Ioc c b := by
  rw [uIcc_of_le hsr]; exact fun x hx => ⟨hs.trans_le hx.1, hx.2.trans hr⟩

lemma S_nonneg (hk : k ∈ J) (hr : r ∈ Ioc c b) : 0 ≤ S := by
  simpa using h.integral_rate_le hk hr.1 le_rfl hr.2

lemma drift_mem (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) : drift u c k s r ∈ Icc 0 S := by
  have hsub := uIcc_sub (c := c) hs hsr hr
  have hsub' : ∀ t ∈ Icc s r, t ∈ Ioc c b := fun t ht => hsub (by rwa [uIcc_of_le hsr])
  refine ⟨intervalIntegral.integral_nonneg hsr fun t ht => (h.rate_mem hk (hsub' t ht)).1, le_trans ?_ (h.integral_rate_le hk hs hsr hr)⟩
  exact intervalIntegral.integral_mono_on hsr (continuousOn_const.mul ((h.continuousOn_share hk).mono hsub)).intervalIntegrable
    (h.integrable_rate hs hsr hr) fun t ht => (h.rate_mem hk (hsub' t ht)).2

/-- The ratio of two values from `u'/u` in between. -/
lemma ratio_eq_exp (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) :
    ratio u k s r = Real.exp (-∫ t in s..r, logSlope u p k t) := by
  have hsub := uIcc_sub (c := c) hs hsr hr
  have h1 := h.pos k hk s ⟨hs, hsr.trans hr⟩
  have h2 := h.pos k hk r ⟨hs.trans_le hsr, hr⟩
  have h3 : ∫ t in s..r, logSlope u p k t = Real.log (u k r) - Real.log (u k s) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (u k t)) (fun t ht =>
      (h.hasDerivAt hk (hsub ht).1).log (h.pos k hk t (hsub ht)).ne') ((h.continuousOn_logSlope hk).mono hsub).intervalIntegrable
  rw [h3, neg_sub, Real.exp_sub, Real.exp_log h1, Real.exp_log h2, ratio]

/-- **The slope of the ratio of two values.** -/
theorem hasDerivAt_ratio (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) :
    HasDerivAt (fun k => ratio u k s r) (ratio u k s r * drift u c k s r) k := by
  have hsub := uIcc_sub (c := c) hs hsr hr
  have hJ := h.isOpen.mem_nhds hk
  have h1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := s) (b := r)
    (F := fun k t => logSlope u p k t) (F' := fun k t => -(2 * k * share u c k t)) (bound := fun t => κ / g t) hJ
    (by filter_upwards [hJ] with k hk using
      ((h.continuousOn_logSlope hk).mono (uIoc_subset_uIcc.trans hsub)).aestronglyMeasurable measurableSet_uIoc)
    ((h.continuousOn_logSlope hk).mono hsub).intervalIntegrable
    ((continuousOn_const.mul ((h.continuousOn_share hk).mono (uIoc_subset_uIcc.trans hsub))).neg.aestronglyMeasurable measurableSet_uIoc)
    (ae_of_all _ fun t ht k hk => by
      have := h.rate_mem hk (hsub (uIoc_subset_uIcc ht))
      rw [norm_neg, Real.norm_of_nonneg this.1]; exact this.2)
    (h.integrable_rate hs hsr hr) (ae_of_all _ fun t ht k hk => h.hasDerivAt_logSlope hk (hsub (uIoc_subset_uIcc ht)))).2
  have h2 := (h1.neg).exp
  have h3 : HasDerivAt (fun k => ratio u k s r) _ k := h2.congr_of_eventuallyEq (by
    filter_upwards [hJ] with k hk using h.ratio_eq_exp hk hs hsr hr)
  refine h3.congr_deriv ?_
  rw [h.ratio_eq_exp hk hs hsr hr, drift, intervalIntegral.integral_neg, neg_neg]
  rfl

lemma continuousOn_drift (hk : k ∈ J) (hr : r ∈ Ioc c b) : ContinuousOn (fun s => drift u c k s r) (Ioc c r) := by
  intro s hs
  have h1 : c < (c + s) / 2 := by linarith [hs.1]
  have h2 : (c + s) / 2 < s := by linarith [hs.1]
  have hle : (c + s) / 2 ≤ r := h2.le.trans hs.2
  have hsub := uIcc_sub (c := c) h1 hle hr.2
  have h3 := (intervalIntegral.continuousOn_primitive_interval_left (a := (c + s) / 2) (b := r) (f := fun t => 2 * k * share u c k t)
    (μ := volume) ((continuousOn_const.mul ((h.continuousOn_share hk).mono hsub)).integrableOn_uIcc)) s (by
      rw [uIcc_of_le hle]; exact ⟨h2.le, hs.2⟩)
  refine h3.mono_of_mem_nhdsWithin ?_
  rw [uIcc_of_le hle]
  exact mem_nhdsWithin.2 ⟨Ioi ((c + s) / 2), isOpen_Ioi, h2, fun x hx => ⟨le_of_lt hx.1, hx.2.2⟩⟩

/-- **The slope of the share.** -/
theorem hasDerivAt_share (hk : k ∈ J) (hr : r ∈ Ioc c b) : HasDerivAt (fun k => share u c k r) (shareSlope u c k r) k := by
  have hJ := h.isOpen.mem_nhds hk
  have hS := h.S_nonneg hk hr
  have hI : Ι c r = Ioc c r := uIoc_of_le hr.1.le
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := c) (b := r)
    (F := fun k s => ratio u k s r ^ 2) (F' := fun k s => 2 * ratio u k s r ^ 2 * drift u c k s r) (bound := fun _ => 2 * S) hJ
    ?_ ?_ ?_ ?_ (by simp) ?_).2
  · filter_upwards [hJ] with k hk
    rw [hI]
    exact (((h.continuousOn_ratio hk r).pow 2).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).2 ?_
    simpa only [sq] using h.integrableOn_ratio_mul hk hk hr
  · rw [hI]
    exact ((continuousOn_const.mul (((h.continuousOn_ratio hk r).pow 2).mono Ioc_subset_Ioi_self)).mul
      (h.continuousOn_drift hk hr)).aestronglyMeasurable measurableSet_Ioc
  · refine ae_of_all _ fun s hs k hk => ?_
    rw [hI] at hs
    obtain ⟨h1, h2⟩ := h.ratio_mem hk hs.1 hs.2 hr.2
    obtain ⟨h3, h4⟩ := h.drift_mem hk hs.1 hs.2 hr.2
    have h5 : ratio u k s r ^ 2 ≤ 1 := pow_le_one₀ h1.le h2
    rw [Real.norm_of_nonneg (by positivity)]
    calc 2 * ratio u k s r ^ 2 * drift u c k s r ≤ 2 * 1 * S := by gcongr
      _ = _ := by ring
  · refine ae_of_all _ fun s hs k hk => ?_
    rw [hI] at hs
    refine ((h.hasDerivAt_ratio hk hs.1 hs.2 hr.2).fun_pow 2).congr_deriv ?_
    norm_num
    ring

lemma shareSlope_mem (hk : k ∈ J) (hr : r ∈ Ioc c b) : shareSlope u c k r ∈ Icc 0 (2 * S * share u c k r) := by
  have hS := h.S_nonneg hk hr
  have i1 : IntegrableOn (fun s => ratio u k s r ^ 2) (Ioc c r) := by simpa only [sq] using h.integrableOn_ratio_mul hk hk hr
  have b1 : ∀ s ∈ Ioc c r, 0 ≤ 2 * ratio u k s r ^ 2 * drift u c k s r ∧
      2 * ratio u k s r ^ 2 * drift u c k s r ≤ 2 * S * ratio u k s r ^ 2 := fun s hs => by
    obtain ⟨h3, h4⟩ := h.drift_mem hk hs.1 hs.2 hr.2
    refine ⟨by positivity, ?_⟩
    calc 2 * ratio u k s r ^ 2 * drift u c k s r ≤ 2 * ratio u k s r ^ 2 * S := by gcongr
      _ = _ := by ring
  rw [shareSlope, share, intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le, ← integral_const_mul]
  refine ⟨setIntegral_nonneg measurableSet_Ioc fun s hs => (b1 s hs).1, ?_⟩
  refine setIntegral_mono_on ?_ (i1.const_mul _) measurableSet_Ioc fun s hs => (b1 s hs).2
  refine Integrable.mono' (i1.const_mul (2 * S)) ?_ ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
    rw [Real.norm_of_nonneg (b1 s hs).1]; exact (b1 s hs).2)
  exact ((continuousOn_const.mul (((h.continuousOn_ratio hk r).pow 2).mono Ioc_subset_Ioi_self)).mul
      (h.continuousOn_drift hk hr)).aestronglyMeasurable measurableSet_Ioc

lemma aestronglyMeasurable_shareSlope (hk : k ∈ J) : AEStronglyMeasurable (shareSlope u c k) (volume.restrict (Ioc c b)) := by
  classical
  have hJ := h.isOpen.mem_nhds hk
  have hseq : Tendsto (fun n : ℕ => k + 1 / ((n : ℝ) + 1)) atTop (𝓝 k) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add k
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) r => if k + 1 / ((n : ℝ) + 1) ∈ J then
    (1 / ((n : ℝ) + 1))⁻¹ * (share u c (k + 1 / ((n : ℝ) + 1)) r - share u c k r) else 0) (fun n => ?_) ?_
  · by_cases hn : k + 1 / ((n : ℝ) + 1) ∈ J
    · simp only [ite_eq_left hn]
      exact (continuousOn_const.mul ((h.continuousOn_share hn).sub (h.continuousOn_share hk))).aestronglyMeasurable measurableSet_Ioc
    · simp only [ite_eq_right hn]; exact aestronglyMeasurable_const
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h1 := (hasDerivAt_iff_tendsto_slope.1 (h.hasDerivAt_share hk hr)).comp (tendsto_nhdsWithin_iff.2 ⟨hseq,
      Eventually.of_forall fun n => by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ne_of_gt (by linarith)⟩)
    refine h1.congr' ?_
    filter_upwards [hseq hJ] with n hn
    have hn' : k + 1 / ((n : ℝ) + 1) ∈ J := hn
    rw [ite_eq_left hn', Function.comp, slope_def_field, add_sub_cancel_left, div_eq_inv_mul]

/-- **The slope of the drift.** -/
theorem hasDerivAt_drift (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) :
    HasDerivAt (fun k => drift u c k s r) (driftSlope u c k s r) k := by
  have hsub := uIcc_sub (c := c) hs hsr hr
  have hsub' : Ι s r ⊆ Ioc c b := uIoc_subset_uIcc.trans hsub
  have hJ := h.isOpen.mem_nhds hk
  have hS := h.S_nonneg hk ⟨hs.trans_le hsr, hr⟩
  have g1 := h.g_pos r ⟨hs.trans_le hsr, hr⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := s) (b := r)
    (F := fun k t => 2 * k * share u c k t) (F' := fun k t => 2 * share u c k t + 2 * k * shareSlope u c k t)
    (bound := fun _ => 1 / g r + 2 * κ * (2 * S * (1 / (2 * g r)))) hJ ?_ ?_ ?_ ?_ (by simp) ?_).2
  · filter_upwards [hJ] with k hk
    exact (continuousOn_const.mul ((h.continuousOn_share hk).mono hsub')).aestronglyMeasurable measurableSet_uIoc
  · exact (continuousOn_const.mul ((h.continuousOn_share hk).mono hsub)).intervalIntegrable
  · refine ((continuousOn_const.mul ((h.continuousOn_share hk).mono hsub')).aestronglyMeasurable measurableSet_uIoc).add ?_
    exact ((h.aestronglyMeasurable_shareSlope hk).mono_measure (Measure.restrict_mono hsub' le_rfl)).const_mul (2 * k)
  · refine ae_of_all _ fun t ht k hk => ?_
    have ht' := hsub' ht
    obtain ⟨h1, h2⟩ := h.share_mem hk ht'
    obtain ⟨h3, h4⟩ := h.shareSlope_mem hk ht'
    obtain ⟨h5, h6⟩ := h.range k hk
    rw [uIoc_of_le hsr] at ht
    have g2 := h.g_anti ht' ⟨hs.trans_le hsr, hr⟩ ht.2
    have h7 : 1 / (2 * g t) ≤ 1 / (2 * g r) := by gcongr
    have h8 := h2.trans h7
    rw [Real.norm_of_nonneg (by positivity)]
    refine add_le_add ?_ ?_
    · calc 2 * share u c k t ≤ 2 * (1 / (2 * g r)) := by gcongr
        _ = _ := by field_simp
    · have : 0 ≤ κ := h5.le.trans h6
      have h9 := h4.trans (mul_le_mul_of_nonneg_left h8 (by positivity))
      gcongr
  · refine ae_of_all _ fun t ht k hk => ?_
    refine (((hasDerivAt_id' k).const_mul 2).mul (h.hasDerivAt_share hk (hsub' ht))).congr_deriv ?_
    ring

lemma driftSlope_mem (hκ : 1 ≤ κ * S) (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) : driftSlope u c k s r ∈ Icc 0 (3 * S ^ 2) := by
  have hsub := uIcc_sub (c := c) hs hsr hr
  have hsub' : Ioc s r ⊆ Ioc c b := fun t ht => ⟨hs.trans ht.1, ht.2.trans hr⟩
  have hS := h.S_nonneg hk ⟨hs.trans_le hsr, hr⟩
  obtain ⟨h5, h6⟩ := h.range k hk
  have hκ0 : 0 < κ := h5.trans_le h6
  have b1 : ∀ t ∈ Ioc s r, 0 ≤ 2 * share u c k t + 2 * k * shareSlope u c k t ∧
      2 * share u c k t + 2 * k * shareSlope u c k t ≤ (1 / κ + 2 * S) * (κ / g t) := fun t ht => by
    obtain ⟨h1, h2⟩ := h.share_mem hk (hsub' ht)
    obtain ⟨h3, h4⟩ := h.shareSlope_mem hk (hsub' ht)
    have g1 := h.g_pos t (hsub' ht)
    refine ⟨by positivity, ?_⟩
    have h7 := (h.rate_mem hk (hsub' ht)).2
    calc 2 * share u c k t + 2 * k * shareSlope u c k t ≤ 2 * (1 / (2 * g t)) + 2 * k * (2 * S * share u c k t) := by gcongr
      _ = 1 / κ * (κ / g t) + 2 * S * (2 * k * share u c k t) := by field_simp
      _ ≤ 1 / κ * (κ / g t) + 2 * S * (κ / g t) := by gcongr
      _ = _ := by ring
  have i1 := (h.integrable_rate hs hsr hr).const_mul (1 / κ + 2 * S)
  rw [driftSlope, intervalIntegral.integral_of_le hsr]
  refine ⟨setIntegral_nonneg measurableSet_Ioc fun t ht => (b1 t ht).1, ?_⟩
  have i2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hsr).1 i1
  have m1 : AEStronglyMeasurable (fun t => 2 * share u c k t + 2 * k * shareSlope u c k t) (volume.restrict (Ioc s r)) :=
    ((continuousOn_const.mul ((h.continuousOn_share hk).mono hsub')).aestronglyMeasurable measurableSet_Ioc).add
      (((h.aestronglyMeasurable_shareSlope hk).mono_measure (Measure.restrict_mono hsub' le_rfl)).const_mul (2 * k))
  have h8 := setIntegral_mono_on (Integrable.mono' i2 m1 ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
    rw [Real.norm_of_nonneg (b1 t ht).1]; exact (b1 t ht).2)) i2 measurableSet_Ioc fun t ht => (b1 t ht).2
  refine h8.trans ?_
  rw [← intervalIntegral.integral_of_le hsr, intervalIntegral.integral_const_mul]
  have h9 := h.integral_rate_le hk hs hsr hr
  have h10 : 1 / κ ≤ S := by rw [div_le_iff₀ hκ0]; linarith
  have h11 : 0 ≤ ∫ t in s..r, κ / g t := intervalIntegral.integral_nonneg hsr fun t ht =>
    div_nonneg hκ0.le (h.g_pos t (hsub (by rwa [uIcc_of_le hsr]))).le
  calc (1 / κ + 2 * S) * ∫ t in s..r, κ / g t ≤ (S + 2 * S) * S := by gcongr
    _ = _ := by ring

end Rising

end PhyslibColdAtoms.Scattering
