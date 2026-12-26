/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HighGap
import PhyslibColdAtoms.Scattering.HighWaveSeries

/-!
# The partial waves of large angular momentum rise up to the turning point

## Overview

`HighWaves` shows that a partial wave of large angular momentum has no turn before `kr = √(l(l+1))`. With the potential taken off the
centrifugal term, `Λ = l(l+1) - B`, it rises there at least as fast as `u'/u = √(Λ/r² - κ²)`. This makes the waves of a range of
wave numbers a family as in `HighSlopes`, with the length `√Λ/κ`.

## Key results

* `riseRate` : the lower bound of `u'/u`; `integral_riseRate` : its integral.
* `HighWave.rate_le` : **`u'/u ≥ √(Λ/r² - κ²)`**.
* `LongTail.rising` : the partial waves of a potential as such a family.
* `noPotential`, `noPotential_radial` : the free waves as the partial waves without a potential.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ## A. The rate -/

/-- The lower bound of `u'/u`. -/
noncomputable def riseRate (Λ κ r : ℝ) : ℝ := Real.sqrt (Λ / r ^ 2 - κ ^ 2)

section Rate

variable {Λ κ b c r : ℝ} (hκ : 0 < κ) (hb : κ ^ 2 * b ^ 2 < Λ)
include hκ hb

lemma riseRate_sq_pos (hr : 0 < r) (hrb : r ≤ b) : 0 < Λ / r ^ 2 - κ ^ 2 := by
  rw [sub_pos, lt_div_iff₀ (by positivity)]
  exact lt_of_le_of_lt (by gcongr) hb

lemma riseRate_pos (hr : 0 < r) (hrb : r ≤ b) : 0 < riseRate Λ κ r := Real.sqrt_pos.2 (riseRate_sq_pos hκ hb hr hrb)

omit hκ in
lemma Λ_pos : 0 < Λ := lt_of_le_of_lt (by positivity) hb

omit hκ in
lemma riseRate_anti (hc : 0 ≤ c) : AntitoneOn (riseRate Λ κ) (Ioc c b) := fun r hr s hs hrs => by
  have hr0 : 0 < r := hc.trans_lt hr.1
  have := Λ_pos hb
  exact Real.sqrt_le_sqrt (by gcongr)

/-- **The length of the rise**: `∫ κ/g ≤ √Λ/κ`. -/
lemma integral_riseRate (hc : 0 ≤ c) : IntegrableOn (fun r => κ / riseRate Λ κ r) (Ioc c b) ∧
    ∫ r in Ioc c b, κ / riseRate Λ κ r ≤ Real.sqrt Λ / κ := by
  rcases lt_or_ge b c with hbc | hcb
  · rw [Ioc_eq_empty (not_lt.2 hbc.le)]
    exact ⟨integrableOn_empty, by rw [setIntegral_empty]; exact div_nonneg (Real.sqrt_nonneg _) hκ.le⟩
  have hb0 : 0 ≤ b := hc.trans hcb
  have pos : ∀ r ∈ Icc c b, 0 < Λ - κ ^ 2 * r ^ 2 := fun r hr => by
    have h1 := hc.trans hr.1
    rw [sub_pos]
    exact lt_of_le_of_lt (by gcongr; exact hr.2) hb
  have hd : ∀ r ∈ uIcc c b, HasDerivAt (fun r => -(Real.sqrt (Λ - κ ^ 2 * r ^ 2) / κ)) (κ * r / Real.sqrt (Λ - κ ^ 2 * r ^ 2)) r := fun r hr => by
    rw [uIcc_of_le hcb] at hr
    have h1 := pos r hr
    have h2 := (((hasDerivAt_pow 2 r).const_mul (κ ^ 2)).const_sub Λ).sqrt h1.ne'
    refine ((h2.div_const κ).neg).congr_deriv ?_
    have h3 := Real.sqrt_pos.2 h1
    field_simp
    norm_num
  have hcont : ContinuousOn (fun r => κ * r / Real.sqrt (Λ - κ ^ 2 * r ^ 2)) (uIcc c b) := by
    rw [uIcc_of_le hcb]
    have c1 : Continuous fun r : ℝ => κ * r := continuous_const.mul continuous_id
    have c2 : Continuous fun r : ℝ => Real.sqrt (Λ - κ ^ 2 * r ^ 2) := (continuous_const.sub (continuous_const.mul (continuous_pow 2))).sqrt
    exact c1.continuousOn.div c2.continuousOn fun r hr => (Real.sqrt_pos.2 (pos r hr)).ne'
  have hi := hcont.intervalIntegrable (μ := volume)
  have e : ∀ r ∈ Ioc c b, κ * r / Real.sqrt (Λ - κ ^ 2 * r ^ 2) = κ / riseRate Λ κ r := fun r hr => by
    have hr0 : 0 < r := hc.trans_lt hr.1
    have h1 : Λ / r ^ 2 - κ ^ 2 = (Λ - κ ^ 2 * r ^ 2) / r ^ 2 := by field_simp
    rw [riseRate, h1, Real.sqrt_div (pos r ⟨hr.1.le, hr.2⟩).le, Real.sqrt_sq hr0.le]
    field_simp
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hcb).1 hi).congr_fun e measurableSet_Ioc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc e, ← intervalIntegral.integral_of_le hcb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, neg_sub_neg, ← sub_div]
  have h1 : Real.sqrt (Λ - κ ^ 2 * c ^ 2) ≤ Real.sqrt Λ := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg κ) (sq_nonneg c)])
  have h2 := Real.sqrt_nonneg (Λ - κ ^ 2 * b ^ 2)
  gcongr
  linarith

end Rate

/-! ## B. High waves rise at this rate -/

namespace HighWave

variable {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ} (h : HighWave U l k c D B₀ σ u p)
include h

/-- **`u'/u ≥ √(Λ/r² - κ²)`** up to the turning point. -/
theorem rate_le {Λ κ b : ℝ} (hkκ : k ≤ κ) (hb : κ ^ 2 * b ^ 2 < Λ) (hbt : b ≤ σ ^ 2 / k) (hΛ : Λ + B₀ ≤ l * (l + 1))
    (h0 : Tendsto (fun r => u r / r) (𝓝[>] c) (𝓝 0)) {r : ℝ} (hr : r ∈ Ioc c b) : riseRate Λ κ r * u r ≤ p r := by
  have hc := h.c_nonneg
  have hk := h.k_pos
  have hκ : 0 < κ := hk.trans_le hkκ
  have hr0 : 0 < r := hc.trans_lt hr.1
  have hΛ0 := Λ_pos hb
  obtain ⟨u1, p1⟩ := h.rises ⟨hr.1, hr.2.trans hbt⟩
  set F : ℝ → ℝ := fun s => p s ^ 2 - (Λ / s ^ 2 - κ ^ 2) * u s ^ 2 with hF
  have step : ∀ ρ, c < ρ → ρ ≤ r → F ρ ≤ F r := fun ρ hρ hρr => by
    have hT := h.tail ρ hρ
    have hρ0 : 0 < ρ := hc.trans_lt hρ
    have hne : ∀ s ∈ uIcc ρ r, s ≠ 0 := fun s hs => by rw [uIcc_of_le hρr] at hs; exact (hρ0.trans_le hs.1).ne'
    have dq : ∀ s : ℝ, s ≠ 0 → HasDerivAt (fun s : ℝ => Λ / s ^ 2 - κ ^ 2) (-(2 * Λ / s ^ 3)) s := fun s hs => by
      have h1 := (((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs)).const_mul Λ).sub_const (κ ^ 2)
      refine h1.congr_deriv ?_
      field_simp
      norm_num
      ring
    have acq : AbsolutelyContinuousOnInterval (fun s : ℝ => Λ / s ^ 2 - κ ^ 2) ρ r :=
      absolutelyContinuous_of_hasDerivAt (fun s hs => dq s (hne s hs))
        (by
          have : ∀ s ∈ uIcc ρ r, s ^ 3 ≠ 0 := fun s hs => pow_ne_zero 3 (hne s hs)
          exact (continuousOn_const.div (by fun_prop) this).neg)
    have a1 := hT.ac_slope le_rfl hρr
    have a2 := hT.ac_value le_rfl hρr
    have ac : AbsolutelyContinuousOnInterval F ρ r := by
      refine ((a1.mul a1).sub (acq.mul (a2.mul a2))).congr fun s _ => ?_
      simp only [hF, Pi.sub_apply, Pi.mul_apply]
      ring
    refine le_of_ac hρr ac (f' := fun s => 2 * p s * u s * ((l * (l + 1) / s ^ 2 + (U s - k ^ 2)) - (Λ / s ^ 2 - κ ^ 2)) +
      2 * Λ / s ^ 3 * u s ^ 2) ?_
    filter_upwards [hT.eq] with s hs hsr
    have hs0 : 0 < s := hρ0.trans hsr.1
    have d1 := hs hsr.1
    have d2 := hT.hasDerivAt s hsr.1.le
    have d3 := dq s hs0.ne'
    constructor
    · refine ((d1.fun_pow 2).sub (d3.mul (d2.fun_pow 2))).congr_deriv ?_
      norm_num
      ring
    · obtain ⟨u2, p2⟩ := h.rises ⟨hρ.trans hsr.1, (hsr.2.le.trans hr.2).trans hbt⟩
      have h1 := h.low s (hρ.trans hsr.1)
      have h2 : 0 ≤ (l * (l + 1) / s ^ 2 + (U s - k ^ 2)) - (Λ / s ^ 2 - κ ^ 2) := by
        have h3 : k ^ 2 ≤ κ ^ 2 := by gcongr
        have h4 : 0 ≤ (l * (l + 1) - Λ + s ^ 2 * U s) / s ^ 2 := by
          refine div_nonneg ?_ (by positivity)
          have h5 : -(s ^ 2 * |U s|) ≤ s ^ 2 * U s := by
            rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) (by positivity)
          linarith
        have h5 : (l * (l + 1) - Λ + s ^ 2 * U s) / s ^ 2 = l * (l + 1) / s ^ 2 - Λ / s ^ 2 + U s := by field_simp
        rw [h5] at h4
        linarith
      positivity
  have low : ∀ ρ, c < ρ → ρ ≤ r → -(Λ * (u ρ / ρ) ^ 2) ≤ F ρ := fun ρ hρ hρr => by
    have hρ0 : 0 < ρ := hc.trans_lt hρ
    have e : F ρ = p ρ ^ 2 - Λ * (u ρ / ρ) ^ 2 + κ ^ 2 * u ρ ^ 2 := by simp only [hF]; field_simp; ring
    rw [e]
    nlinarith [sq_nonneg (p ρ), mul_nonneg (sq_nonneg κ) (sq_nonneg (u ρ))]
  have hF0 : 0 ≤ F r := by
    have l1 : Tendsto (fun ρ => -(Λ * (u ρ / ρ) ^ 2)) (𝓝[>] c) (𝓝 0) := by
      have := ((h0.pow 2).const_mul Λ).neg
      simpa using this
    refine le_of_tendsto l1 ?_
    filter_upwards [Ioc_mem_nhdsGT hr.1] with ρ hρ using (low ρ hρ.1 hρ.2).trans (step ρ hρ.1 hρ.2)
  have g0 := (riseRate_sq_pos hκ hb hr0 hr.2).le
  refine le_of_sq_le_sq ?_ p1
  rw [mul_pow, riseRate, Real.sq_sqrt g0]
  linarith

/-- The wave grows at least as `r¹⁰` up to half of `b`. -/
lemma ratio_le_pow {b : ℝ} (hbt : b ≤ σ ^ 2 / k) {s : ℝ} (hs : s ∈ Ioc c b) : u s / u b ≤ (2 * s / b) ^ 10 := by
  have hc := h.c_nonneg
  have hs0 : 0 < s := hc.trans_lt hs.1
  have hb0 : 0 < b := hs0.trans_le hs.2
  have mono : ∀ {x y : ℝ}, c < x → x ≤ y → y ≤ b → u x ≤ u y := fun {x y} hx hxy hy =>
    le_of_ac (f' := p) hxy ((h.tail x hx).ac_value le_rfl hxy) (ae_of_all _ fun r hr =>
      ⟨(h.tail x hx).hasDerivAt r hr.1.le, (h.rises ⟨hx.trans hr.1, (hr.2.le.trans hy).trans hbt⟩).2⟩)
  have ub := (h.rises ⟨hs.1.trans_le hs.2, hbt⟩).1
  rw [div_le_iff₀ ub]
  rcases le_total s (b / 2) with h1 | h1
  · have h2 : b / 2 ≤ σ ^ 2 / (2 * k) := by
      calc b / 2 ≤ σ ^ 2 / k / 2 := by gcongr
        _ = _ := by field_simp
    have hbig := (h.rises ⟨hs.1.trans_le h1, (by linarith : b / 2 ≤ b).trans hbt⟩).1
    have h3 : u s / s ^ 10 ≤ u (b / 2) / (b / 2) ^ 10 := by
      have hT := h.tail s hs.1
      have hne : ∀ x ∈ uIcc s (b / 2), x ≠ 0 := fun x hx => by rw [uIcc_of_le h1] at hx; exact (hs0.trans_le hx.1).ne'
      have dq : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x : ℝ => (x ^ 10)⁻¹) (-(10 / x ^ 11)) x := fun x hx => by
        refine ((hasDerivAt_pow 10 x).inv (pow_ne_zero 10 hx)).congr_deriv ?_
        field_simp
        norm_num
        ring
      have acq : AbsolutelyContinuousOnInterval (fun x : ℝ => (x ^ 10)⁻¹) s (b / 2) :=
        absolutelyContinuous_of_hasDerivAt (fun x hx => dq x (hne x hx))
          (continuousOn_const.div (by fun_prop) fun x hx => pow_ne_zero 11 (hne x hx)).neg
      have := le_of_ac h1 ((hT.ac_value le_rfl h1).mul acq) (f' := fun x => p x * (x ^ 10)⁻¹ + u x * -(10 / x ^ 11))
        (ae_of_all _ fun x hx => ⟨(hT.hasDerivAt x hx.1.le).mul (dq x (hs0.trans hx.1).ne'), by
          have hx0 := hs0.trans hx.1
          have h4 := (h.grows ⟨hs.1.trans hx.1, hx.2.le.trans h2⟩).2
          have e : p x * (x ^ 10)⁻¹ + u x * -(10 / x ^ 11) = (x * p x - 10 * u x) / x ^ 11 := by field_simp; ring
          rw [e]
          exact div_nonneg (by linarith) (by positivity)⟩)
      simpa only [Pi.mul_apply, div_eq_mul_inv] using this
    have h4 := mono (hs.1.trans_le h1) (by linarith : b / 2 ≤ b) le_rfl
    calc u s = u s / s ^ 10 * s ^ 10 := by field_simp
      _ ≤ u (b / 2) / (b / 2) ^ 10 * s ^ 10 := by gcongr
      _ = (2 * s / b) ^ 10 * u (b / 2) := by field_simp
      _ ≤ _ := by gcongr
  · have h2 : 1 ≤ 2 * s / b := by rw [le_div_iff₀ hb0]; linarith
    calc u s ≤ u b := mono hs.1 hs.2 le_rfl
      _ = 1 * u b := (one_mul _).symm
      _ ≤ _ := by gcongr; exact one_le_pow₀ h2

/-- A bound of `u'/u` at the distance `a`, from the size of the equation just below it. -/
lemma logSlope_le {a δ Q : ℝ} (hδ : 0 < δ) (ha : c < a - δ) (ha2 : a ≤ σ ^ 2 / (2 * k)) (hQ0 : 0 ≤ Q)
    (hQ : ∀ s, a - δ < s → s ≤ a → l * (l + 1) / s ^ 2 + (U s - k ^ 2) ≤ Q) : p a / u a ∈ Icc 0 (1 / δ + δ * Q) := by
  have hle : a - δ ≤ a := by linarith
  have hat : a ≤ σ ^ 2 / k := ha2.trans h.half_le_turn
  obtain ⟨u1, p1⟩ := h.rises ⟨ha.trans_le hle, hat⟩
  have hT := h.tail (a - δ) ha
  have mono : ∀ s ∈ Icc (a - δ) a, u s ≤ u a := fun s hs =>
    le_of_ac (f' := p) hs.2 ((h.tail s (ha.trans_le hs.1)).ac_value le_rfl hs.2) (ae_of_all _ fun r hr =>
      ⟨(h.tail s (ha.trans_le hs.1)).hasDerivAt r hr.1.le, (h.rises ⟨(ha.trans_le hs.1).trans hr.1, hr.2.le.trans hat⟩).2⟩)
  refine ⟨div_nonneg p1 u1.le, ?_⟩
  -- the slope changes little
  have s1 : p a - Q * u a * a ≤ p (a - δ) - Q * u a * (a - δ) := by
    have acl : AbsolutelyContinuousOnInterval (fun s : ℝ => Q * u a * s) (a - δ) a :=
      absolutelyContinuous_of_hasDerivAt (fun s _ => by simpa using (hasDerivAt_id' s).const_mul (Q * u a)) continuousOn_const
    have := le_of_ac hle (acl.sub (hT.ac_slope le_rfl hle)) (f' := fun s => Q * u a - (l * (l + 1) / s ^ 2 + (U s - k ^ 2)) * u s) (by
      filter_upwards [hT.eq] with s hs hsr
      refine ⟨(by simpa using (hasDerivAt_id' s).const_mul (Q * u a) : HasDerivAt (fun s : ℝ => Q * u a * s) (Q * u a) s).sub (hs hsr.1), ?_⟩
      have h1 := hQ s hsr.1 hsr.2.le
      have h2 := mono s ⟨hsr.1.le, hsr.2.le⟩
      have h3 := (h.rises ⟨ha.trans hsr.1, hsr.2.le.trans hat⟩).1
      have h4 := mul_le_mul_of_nonneg_right h1 h3.le
      have h5 := mul_le_mul_of_nonneg_left h2 hQ0
      linarith)
    simp only [Pi.sub_apply] at this
    linarith
  -- the wave gains at least the first slope
  have s2 : δ * p (a - δ) ≤ u a := by
    have acl : AbsolutelyContinuousOnInterval (fun s : ℝ => p (a - δ) * s) (a - δ) a :=
      absolutelyContinuous_of_hasDerivAt (fun s _ => by simpa using (hasDerivAt_id' s).const_mul (p (a - δ))) continuousOn_const
    have := le_of_ac hle ((hT.ac_value le_rfl hle).sub acl) (f' := fun s => p s - p (a - δ)) (ae_of_all _ fun s hs =>
      ⟨(hT.hasDerivAt s hs.1.le).sub (by simpa using (hasDerivAt_id' s).const_mul (p (a - δ))), by
        linarith [h.slope_mono ha hs.1.le (hs.2.le.trans ha2)]⟩)
    simp only [Pi.sub_apply] at this
    have u0 := (h.rises ⟨ha, hle.trans hat⟩).1
    linarith
  rw [div_le_iff₀ u1]
  have s3 : p (a - δ) ≤ 1 / δ * u a := by rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
  linarith

end HighWave

/-! ## C. The partial waves as a family -/

namespace LongTail

variable (L : LongTail)

lemma tendsto_radial_div {l : ℕ} (hl : 1 ≤ l) (k : ℝ) : Tendsto (fun r => L.radial l k r / r) (𝓝[>] L.core) (𝓝 0) := by
  have h1 : Tendsto (fun r => r ^ l * L.regular (2 * l + 2) k r) (𝓝 L.core) (𝓝 (L.core ^ l * L.regular (2 * l + 2) k L.core)) :=
    ((continuous_pow l).mul (continuous_regWave (L.coeff_boundedBy k) ((L.cut L.core le_rfl).continuous_regStart _) L.core_nonneg)).tendsto _
  have h2 : L.core ^ l * L.regular (2 * l + 2) k L.core = 0 := by
    by_cases h : L.core = 0
    · rw [h, zero_pow (by lia), zero_mul]
    · have := (L.cut L.core le_rfl).regular_core (2 * l + 2) k h
      have e : L.regular (2 * l + 2) k L.core = 0 := by
        rw [regular, regWave_eq (L.coeff_boundedBy k) ((L.cut L.core le_rfl).continuous_regStart _) L.core_nonneg,
          intervalIntegral.integral_same, add_zero]
        have h3 : (L.cut L.core le_rfl).core ≠ 0 := h
        rw [ShortRange.regStart, ite_eq_right h3]
        exact intervalIntegral.integral_same
      rw [e, mul_zero]
  rw [h2] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := (L.core_nonneg.trans_lt hr).ne'
  rw [radial, pow_succ]
  field_simp

/-- **The partial waves of a range of wave numbers rise** up to the turning point. -/
theorem rising {l : ℕ} (hl : 1 ≤ l) {D B₀ σ Λ κ b k₁ : ℝ} (hk₁ : 0 ≤ k₁) (hκ : 0 < κ)
    (hw : ∀ k ∈ Ioo k₁ κ, HighWave L.U l k L.core D B₀ σ (L.radial l k) (L.radialSlope l k))
    (hb : κ ^ 2 * b ^ 2 < Λ) (hbt : b ≤ σ ^ 2 / κ) (hΛ : Λ + B₀ ≤ l * (l + 1)) :
    Rising L.U l L.core b κ (Real.sqrt Λ / κ) (riseRate Λ κ) (Ioo k₁ κ) (fun k => L.radial l k) fun k => L.radialSlope l k where
  c_nonneg := L.core_nonneg
  isOpen := isOpen_Ioo
  range := fun k hk => ⟨hk₁.trans_lt hk.1, hk.2.le⟩
  tail := fun k _ ρ hρ => L.tailWave l k hρ
  g_pos := fun r hr => riseRate_pos hκ hb (L.core_nonneg.trans_lt hr.1) hr.2
  g_anti := riseRate_anti hb L.core_nonneg
  g_int := (integral_riseRate hκ hb L.core_nonneg).1
  g_le := (integral_riseRate hκ hb L.core_nonneg).2
  pos := fun k hk r hr => ((hw k hk).rises ⟨hr.1, hr.2.trans (hbt.trans (div_le_div_of_nonneg_left (sq_nonneg σ) (hk₁.trans_lt hk.1) hk.2.le))⟩).1
  rises := fun k hk r hr => (hw k hk).rate_le hk.2.le hb (hbt.trans (div_le_div_of_nonneg_left (sq_nonneg σ) (hk₁.trans_lt hk.1) hk.2.le)) hΛ
    (L.tendsto_radial_div hl k) hr
  wronskian := fun k hk k' hk' => by
    have key : ∀ k ∈ Ioo k₁ κ, ∀ k' ∈ Ioo k₁ κ, Tendsto (fun r => L.radialSlope l k r * L.radial l k' r) (𝓝[>] L.core) (𝓝 0) :=
      fun k hk k' _ => by
      have h1 := hw k hk
      have hm := h1.core_lt
      have h2 : Tendsto (fun r => L.radial l k' r / r * (r * L.radialSlope l k (σ ^ 2 / (2 * k)))) (𝓝[>] L.core) (𝓝 0) := by
        have h3 : Tendsto (fun r : ℝ => r * L.radialSlope l k (σ ^ 2 / (2 * k))) (𝓝[>] L.core) (𝓝 (L.core * L.radialSlope l k (σ ^ 2 / (2 * k)))) :=
          ((continuous_id.mul continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
        simpa using (L.tendsto_radial_div hl k').mul h3
      have h4 := h2.norm
      rw [norm_zero] at h4
      refine squeeze_zero_norm' ?_ h4
      filter_upwards [Ioo_mem_nhdsGT hm] with r hr
      have hr0 : 0 < r := L.core_nonneg.trans_lt hr.1
      obtain ⟨-, p1⟩ := h1.rises ⟨hr.1, hr.2.le.trans h1.half_le_turn⟩
      have p2 := h1.slope_mono hr.1 hr.2.le le_rfl
      have e : L.radial l k' r / r * (r * L.radialSlope l k (σ ^ 2 / (2 * k))) = L.radialSlope l k (σ ^ 2 / (2 * k)) * L.radial l k' r := by
        field_simp
      rw [e, norm_mul, norm_mul, Real.norm_of_nonneg p1, Real.norm_of_nonneg (p1.trans p2)]
      gcongr
    have := (key k hk k' hk').sub (key k' hk' k hk)
    rw [sub_zero] at this
    exact this.congr fun r => by ring
  smooth := fun k _ r hr => ⟨(L.contDiff_radial l hr.1.le).1.contDiffAt, (L.contDiff_radial l hr.1.le).2.contDiffAt⟩

end LongTail

/-! ## D. No potential -/

/-- The case without a potential and without a core. -/
noncomputable def noPotential : LongTail where
  U := fun _ => 0
  core := 0
  bound := 0
  core_nonneg := le_rfl
  boundedBy := ⟨measurable_const, fun _ => by simp⟩
  integrable := by simp

/-- **Without a potential the partial waves are the free waves.** -/
theorem noPotential_radial {l : ℕ} (hl : 1 ≤ l) {k : ℝ} (hk : 0 < k) : ∃ A, ∀ r, 0 < r →
    noPotential.radial l k r = A * freeS l (k * r) ∧ noPotential.radialSlope l k r = A * (k * freeS' l (k * r)) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set L := noPotential with hL
  have hc : L.core = 0 := rfl
  -- the two factors do not change
  have same : ∀ {a b : ℝ}, 0 < a → a ≤ b → L.sineFactor l k a = L.sineFactor l k b ∧ L.cosineFactor l k a = L.cosineFactor l k b :=
    fun {a b} ha hab => by
    obtain ⟨⟨a1, a2⟩, hd⟩ := (L.tailWave l k (R := a) ha).factors_deriv hk ha le_rfl hab
    have zero : ∀ {F F' : ℝ → ℝ}, AbsolutelyContinuousOnInterval F a b → (∀ᵐ r, r ∈ Ioo a b → HasDerivAt F (F' r) r) → (∀ r, F' r = 0) →
        F a = F b := fun {F F'} hF hd h0 =>
      le_antisymm (le_of_ac hab hF (f' := F') (hd.mono fun r hr hrI => ⟨hr hrI, (h0 r).ge⟩)) (by
        have := le_of_ac hab hF.neg (f' := fun r => -F' r) (hd.mono fun r hr hrI => ⟨(hr hrI).neg, by rw [h0, neg_zero]⟩)
        exact neg_le_neg_iff.1 this)
    refine ⟨zero a1 (hd.mono fun r hr hrI => (hr hrI).1) fun r => ?_, zero a2 (hd.mono fun r hr hrI => (hr hrI).2) fun r => ?_⟩
    · change (0 : ℝ) * _ * _ / k = 0; simp
    · change -((0 : ℝ) * _ * _ / k) = 0; simp
  have all : ∀ r, 0 < r → L.sineFactor l k r = L.sineFactor l k 1 ∧ L.cosineFactor l k r = L.cosineFactor l k 1 := fun r hr => by
    rcases le_total r 1 with h1 | h1
    · exact same hr h1
    · obtain ⟨h2, h3⟩ := same one_pos h1; exact ⟨h2.symm, h3.symm⟩
  -- the second one is zero at the centre
  have hB : L.cosineFactor l k 1 = 0 := by
    have cr : Tendsto (fun r => L.radial l k r) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (L.tendsto_radial_div hl k).mul ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      rw [zero_mul] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_mul_cancel₀ _ (ne_of_gt hr)
    have cf : Tendsto (fun r => L.flux (2 * l + 2) k r) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous (L.flux (2 * l + 2) k) := continuous_const.add (continuous_gained (L.coeff_boundedBy k)
        (continuous_regWave (L.coeff_boundedBy k) ((L.cut L.core le_rfl).continuous_regStart _) L.core_nonneg) _)
      have h2 : L.flux (2 * l + 2) k 0 = 0 := by
        have e1 : gained (2 * l + 2) (L.coeff k) (L.regular (2 * l + 2) k) L.core 0 = 0 := by rw [hc]; exact intervalIntegral.integral_same
        have e2 : (L.cut L.core le_rfl).slopeStart = 0 := ite_eq_left rfl
        rw [LongTail.flux, e1, e2, add_zero]
      have := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [h2] at this
    have cv : Tendsto (fun r => ((l : ℝ) + 1) * (L.radial l k r / r)) (𝓝[>] 0) (𝓝 0) := by
      have := (L.tendsto_radial_div hl k).const_mul ((l : ℝ) + 1)
      rwa [mul_zero] at this
    have lim : Tendsto (L.cosineFactor l k) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun r => (|((l : ℝ) + 1) * (L.radial l k r / r)| * 1 + |L.flux (2 * l + 2) k r| * k ^ (l + 1) +
          |L.radial l k r| * (k * (l + 2))) / k) (𝓝[>] 0) (𝓝 0) := by
        have := (((cv.abs.mul_const 1).add (cf.abs.mul_const (k ^ (l + 1)))).add (cr.abs.mul_const (k * (l + 2)))).div_const k
        simpa using this
      refine squeeze_zero_norm' ?_ h3
      have hk1 : 0 < 1 / k := by positivity
      filter_upwards [Ioo_mem_nhdsGT hk1] with r hr
      have hr0 : 0 < r := hr.1
      have hx : 0 < k * r := by positivity
      have hx1 : k * r ≤ 1 := by
        have := hr.2.le
        rw [le_div_iff₀ hk] at this
        linarith
      have fb : ∀ l, 0 ≤ freeS l (k * r) ∧ freeS l (k * r) ≤ (k * r) ^ (l + 1) := fun l => by
        refine ⟨freeS_nonneg hx hx1 l, (freeS_le hx hx1 l).trans (div_le_self (by positivity) ?_)⟩
        exact_mod_cast Nat.doubleFactorial_pos _
      obtain ⟨s1, s2⟩ := fb l
      obtain ⟨s3, s4⟩ := fb (l + 1)
      have s5 : freeS l (k * r) ≤ 1 := s2.trans (pow_le_one₀ hx.le hx1)
      have s6 : |freeS' l (k * r)| ≤ l + 2 := by
        have h4 := freeS'_nonneg hx hx1 l
        rw [abs_of_nonneg h4, freeS'_eq l hx.ne']
        have h5 : (l + 1) / (k * r) * freeS l (k * r) ≤ l + 1 := by
          calc (l + 1) / (k * r) * freeS l (k * r) ≤ (l + 1) / (k * r) * (k * r) ^ (l + 1) := by gcongr
            _ = (l + 1) * (k * r) ^ l := by rw [pow_succ]; field_simp
            _ ≤ (l + 1) * 1 := by gcongr; exact pow_le_one₀ hx.le hx1
            _ = _ := mul_one _
        linarith
      have ep : L.radialSlope l k r * freeS l (k * r) = ((l : ℝ) + 1) * (L.radial l k r / r) * freeS l (k * r) +
          L.flux (2 * l + 2) k r * (freeS l (k * r) / r ^ (l + 1)) := by
        rw [LongTail.radialSlope, LongTail.radial, pow_succ]
        field_simp
      have s7 : freeS l (k * r) / r ^ (l + 1) ≤ k ^ (l + 1) := by
        rw [div_le_iff₀ (by positivity), ← mul_pow]; exact s2
      have s8 : 0 ≤ freeS l (k * r) / r ^ (l + 1) := by positivity
      change ‖-((L.radialSlope l k r * freeS l (k * r) - L.radial l k r * (k * freeS' l (k * r))) / k)‖ ≤ _
      rw [norm_neg, norm_div, Real.norm_of_nonneg hk.le, ep]
      gcongr
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg s1]; gcongr
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg s8]; gcongr
      · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (freeS' l (k * r)), Real.norm_of_nonneg hk.le]; gcongr
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) lim
    filter_upwards [self_mem_nhdsWithin] with r hr using (all r hr).2.symm
  refine ⟨L.sineFactor l k 1, fun r hr => ?_⟩
  obtain ⟨e1, e2⟩ := eq_freeMix l hk.ne' hr.ne' (L.radial l k) (L.radialSlope l k)
  obtain ⟨f1, f2⟩ := all r hr
  change L.radial l k r = L.sineFactor l k r * freeS l (k * r) + L.cosineFactor l k r * freeC l (k * r) at e1
  change L.radialSlope l k r = k * (L.sineFactor l k r * freeS' l (k * r) + L.cosineFactor l k r * freeC' l (k * r)) at e2
  rw [f1, f2, hB] at e1 e2
  exact ⟨by rw [e1]; ring, by rw [e2]; ring⟩

end PhyslibColdAtoms.Scattering
