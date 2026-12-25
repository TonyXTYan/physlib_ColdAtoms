/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import PhyslibColdAtoms.Scattering.NoFlow

/-!
# One partial wave in time is fixed by its start

## Overview

A partial wave `u(t, r)` solves `i ∂u/∂t = c (-u'' + q u)` on average over the distance. Its integral over a
stretch of time has a slope in time, so it solves the equation with the change of `u` as a source, and
`NoFlow` shows that its number of atoms stays the same. If `u` is zero at one time, the integral from that
time on holds no atoms, and `u` is zero at all times. If `u` holds as few atoms as you like at some times, the
integrals over short stretches hold none either.

## Key results

* `integral_sq_eq_of_solves` : the number of atoms of a solution with a slope in time stays the same.
* `IsRadialFlight` : a partial wave in time.
* `IsRadialFlight.eq_zero_of_start` : **a partial wave that starts at zero stays zero**.
* `IsRadialFlight.lintegral_sq_le` : a partial wave never holds more atoms than over some stretch of time.
* `IsRadialFlight.eq_zero_of_small` : one that holds as few atoms as you like at some times is zero.

## Hypotheses

`q` is locally integrable beyond `κ` and bounded from below. The wave is continuous, vanishes at `κ` evenly
over any stretch of time, and holds a bounded number of atoms over any stretch of time.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval ComplexConjugate ENNReal

/-! ## A. The space of square integrable functions of the time -/

section Time

variable {s T : ℝ}

/-- The length of a set of times between `s` and `T`. -/
private noncomputable abbrev timeMeasure (s T : ℝ) : Measure (Icc s T) := Measure.comap Subtype.val volume

private instance : IsFiniteMeasure (timeMeasure s T) := by
  refine ⟨?_⟩
  rw [comap_subtype_coe_apply measurableSet_Icc, image_univ, Subtype.range_coe]
  exact measure_Icc_lt_top

/-- Continuous functions of the time as square integrable ones. -/
private noncomputable def toSq (s T : ℝ) : C(Icc s T, ℂ) →L[ℝ] Lp ℂ 2 (timeMeasure s T) :=
  (ContinuousMap.toLp (E := ℂ) 2 (timeMeasure s T) ℂ).restrictScalars ℝ

/-- Multiplication by `i`. -/
private noncomputable def byI (s T : ℝ) :
    Lp ℂ 2 (timeMeasure s T) →L[ℝ] Lp ℂ 2 (timeMeasure s T) :=
  (Complex.I • ContinuousLinearMap.id ℂ (Lp ℂ 2 (timeMeasure s T))).restrictScalars ℝ

private lemma inner_toSq (f g : C(Icc s T, ℂ)) : inner ℝ (toSq s T f) (toSq s T g) = ∫ t, inner ℝ (f t) (g t) ∂timeMeasure s T := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (timeMeasure s T) f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (timeMeasure s T) g] with t h1 h2
  change inner ℝ (ContinuousMap.toLp (E := ℂ) 2 (timeMeasure s T) ℂ f t)
    (ContinuousMap.toLp (E := ℂ) 2 (timeMeasure s T) ℂ g t) = _
  rw [h1, h2]

private lemma byI_apply (v : Lp ℂ 2 (timeMeasure s T)) : byI s T v = Complex.I • v := rfl

private lemma byI_toSq (f : C(Icc s T, ℂ)) : byI s T (toSq s T f) = toSq s T (Complex.I • f) := by
  rw [byI_apply]
  exact (map_smul (ContinuousMap.toLp (E := ℂ) 2 (timeMeasure s T) ℂ) Complex.I f).symm

private lemma inner_byI (v : Lp ℂ 2 (timeMeasure s T)) : inner ℝ v (byI s T v) = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_smul Complex.I v] with t h1
  rw [byI_apply, h1]
  simp [Complex.inner]
  ring

private lemma byI_byI (v : Lp ℂ 2 (timeMeasure s T)) : byI s T (byI s T v) = -v := by
  rw [byI_apply, byI_apply, smul_smul, Complex.I_mul_I, neg_one_smul]

private lemma norm_byI (v : Lp ℂ 2 (timeMeasure s T)) : ‖byI s T v‖ = ‖v‖ := by
  rw [byI_apply, norm_smul, Complex.norm_I, one_mul]

end Time

/-! ## B. The number of atoms in one partial wave -/

variable {κ : ℝ}

/-- The squares are integrable over the time and the distance together. -/
lemma integrable_sq_prod {V : ℝ → ℝ → ℂ} {s T M : ℝ}
    (cV : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (univ ×ˢ Ioi κ))
    (hV : ∀ t ∈ Icc s T, IntegrableOn (fun r => ‖V t r‖ ^ 2) (Ioi κ) ∧ ∫ r in Ioi κ, ‖V t r‖ ^ 2 ≤ M) :
    Integrable (fun p : ℝ × ℝ => ‖V p.1 p.2‖ ^ 2) ((volume.restrict (Icc s T)).prod (volume.restrict (Ioi κ))) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => ‖V p.1 p.2‖ ^ 2)
      ((volume.restrict (Icc s T)).prod (volume.restrict (Ioi κ))) := by
    rw [Measure.prod_restrict]
    exact ((cV.norm.pow 2).mono (prod_mono_left (subset_univ _))).aestronglyMeasurable
      (measurableSet_Icc.prod measurableSet_Ioi)
  refine (integrable_prod_iff hm).2 ⟨(ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun t ht => (hV t ht).1), ?_⟩
  refine Integrable.mono' (g := fun _ => M) (integrable_const _) hm.norm.integral_prod_right' ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun t ht => ?_)
  have e : ∀ r, ‖‖V t r‖ ^ 2‖ = ‖V t r‖ ^ 2 := fun r => Real.norm_of_nonneg (sq_nonneg _)
  simp only [e]
  rw [Real.norm_of_nonneg (integral_nonneg fun r => sq_nonneg _)]
  exact (hV t ht).2

/-- **The number of atoms in one partial wave stays the same.** Here `V` solves
`-V'' + q V = (i/c) D` with the rate of change `D = ∂V/∂t`, on average over the distance. -/
theorem integral_sq_eq_of_solves {V D : ℝ → ℝ → ℂ} {s T c B M : ℝ} (hsT : s ≤ T) (hc : c ≠ 0) {q : ℝ → ℝ}
    (hq : LocallyIntegrableOn q (Ioi κ)) (hB : ∀ r, κ < r → -B ≤ q r)
    (cV : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (univ ×ˢ Ioi κ))
    (cD : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (univ ×ˢ Ioi κ))
    (hVD : ∀ r, κ < r → ∀ t, HasDerivAt (fun t => V t r) (D t r) t)
    (h0 : ∀ ε, 0 < ε → ∀ᶠ r in 𝓝[>] κ, ∀ t ∈ Icc s T, ‖V t r‖ ≤ ε)
    (hV2 : ∀ t ∈ Icc s T, IntegrableOn (fun r => ‖V t r‖ ^ 2) (Ioi κ) ∧ ∫ r in Ioi κ, ‖V t r‖ ^ 2 ≤ M)
    (hD2 : ∀ t ∈ Icc s T, IntegrableOn (fun r => ‖D t r‖ ^ 2) (Ioi κ) ∧ ∫ r in Ioi κ, ‖D t r‖ ^ 2 ≤ M)
    (he : ∀ t ∈ Icc s T, ∀ τ, IsTest κ τ → ∫ r, deriv (deriv τ) r • V t r =
      ∫ r, τ r • (q r • V t r - (c⁻¹ : ℝ) • (Complex.I * D t r))) :
    ∫ r in Ioi κ, ‖V T r‖ ^ 2 = ∫ r in Ioi κ, ‖V s r‖ ^ 2 := by
  -- a function of the distance with values in the functions of the time
  have cr : ∀ {F : ℝ → ℝ → ℂ}, ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ Ioi κ) → ∀ r,
      Continuous fun t : Icc s T => (Ioi κ).indicator (F t) r := fun {F} hF r => by
    by_cases hr : r ∈ Ioi κ
    · simp only [indicator_of_mem hr]
      exact hF.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun t => ⟨mem_univ _, hr⟩
    · simp only [indicator_of_notMem hr]; exact continuous_const
  obtain ⟨X, hX⟩ : ∃ X : ℝ → C(Icc s T, ℂ), ∀ r t, X r t = (Ioi κ).indicator (V t) r :=
    ⟨fun r => ⟨_, cr cV r⟩, fun _ _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → C(Icc s T, ℂ), ∀ r t, Y r t = (Ioi κ).indicator (D t) r :=
    ⟨fun r => ⟨_, cr cD r⟩, fun _ _ => rfl⟩
  have hXr : ∀ r, κ < r → ∀ t, X r t = V t r := fun r hr t => by rw [hX, indicator_of_mem (mem_Ioi.2 hr)]
  have hYr : ∀ r, κ < r → ∀ t, Y r t = D t r := fun r hr t => by rw [hY, indicator_of_mem (mem_Ioi.2 hr)]
  have cc : ∀ {F : ℝ → ℝ → ℂ} {Z : ℝ → C(Icc s T, ℂ)}, ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ Ioi κ) →
      (∀ r, κ < r → ∀ t, Z r t = F t r) → ContinuousOn Z (Ioi κ) := fun {F Z} hF hZ => by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous fun p : Ioi κ × Icc s T => F p.2 p.1 :=
      hF.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst)) fun p => ⟨mem_univ _, p.1.2⟩
    exact h1.congr fun p => (hZ p.1 p.1.2 p.2).symm
  have cX := cc cV hXr
  have cY := cc cD hYr
  have hint : ∀ {F : ℝ → ℝ → ℂ} {Z : ℝ → C(Icc s T, ℂ)}, ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ Ioi κ) →
      (∀ r, κ < r → ∀ t, Z r t = F t r) →
      (∀ t ∈ Icc s T, IntegrableOn (fun r => ‖F t r‖ ^ 2) (Ioi κ) ∧ ∫ r in Ioi κ, ‖F t r‖ ^ 2 ≤ M) →
      IntegrableOn (fun r => ‖toSq s T (Z r)‖ ^ 2) (Ioi κ) := fun {F Z} hF hZ h2 => by
    refine ((integrable_sq_prod hF h2).integral_prod_right).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
    dsimp only
    rw [← real_inner_self_eq_norm_sq, inner_toSq, ← integral_subtype_comap measurableSet_Icc fun t => ‖F t r‖ ^ 2]
    exact integral_congr_ae (ae_of_all _ fun t => by
      dsimp only; rw [real_inner_self_eq_norm_sq, hZ r hr])
  have key := integral_inner_eq_zero (inv_ne_zero hc) hq hB (J := byI s T) inner_byI byI_byI norm_byI
    (V := fun r => toSq s T (X r)) (D := fun r => toSq s T (Y r))
    ((toSq s T).continuous.comp_continuousOn cX) ((toSq s T).continuous.comp_continuousOn cY) ?_
    (hint cV hXr hV2) (hint cD hYr hD2) ?_
  · have h1 : ∀ r ∈ Ioi κ, inner ℝ (toSq s T (X r)) (toSq s T (Y r)) = 2⁻¹ * (‖V T r‖ ^ 2 - ‖V s r‖ ^ 2) := fun r hr => by
      rw [inner_toSq]
      have e1 : ∫ t : Icc s T, inner ℝ (X r t) (Y r t) ∂timeMeasure s T = ∫ t in s..T, inner ℝ (V t r) (D t r) := by
        rw [intervalIntegral.integral_of_le hsT, ← integral_Icc_eq_integral_Ioc,
          ← integral_subtype_comap measurableSet_Icc fun t => inner ℝ (V t r) (D t r)]
        exact integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [hXr r hr, hYr r hr])
      have c1 : ∀ {F : ℝ → ℝ → ℂ}, ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ Ioi κ) →
          Continuous fun t => F t r := fun hF =>
        hF.comp_continuous (continuous_id.prodMk continuous_const) fun t => ⟨mem_univ _, hr⟩
      have c2 : Continuous fun t => inner ℝ (V t r) (D t r) := (c1 cV).inner (c1 cD)
      have e2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := T)
        (fun t _ => (hVD r hr t).norm_sq) ((continuous_const.mul c2).intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul] at e2
      rw [e1, ← e2]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
      integral_sub (hV2 T (right_mem_Icc.2 hsT)).1 (hV2 s (left_mem_Icc.2 hsT)).1] at key
    linarith
  · refine ((toSq s T).continuous.tendsto' 0 0 (map_zero _)).comp ?_
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h0 (ε / 2) (by positivity), self_mem_nhdsWithin] with r hr hκ
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_) (half_lt_self hε)
    rw [hXr r hκ]
    exact hr t t.2
  · intro τ hτ
    have l1 : LocallyIntegrableOn X (Ioi κ) := cX.locallyIntegrableOn measurableSet_Ioi
    have l2 : LocallyIntegrableOn (fun r => q r • X r - (c⁻¹ : ℝ) • (Complex.I • Y r)) (Ioi κ) :=
      (LocallyIntegrableOn.smul_continuousOn isOpen_Ioi.isLocallyClosed hq cX).sub
        ((show ContinuousOn (fun r => (c⁻¹ : ℝ) • (Complex.I • Y r)) (Ioi κ) from
          (cY.const_smul Complex.I).const_smul c⁻¹).locallyIntegrableOn measurableSet_Ioi)
    have e1 : ∫ r, deriv (deriv τ) r • X r = ∫ r, τ r • (q r • X r - (c⁻¹ : ℝ) • (Complex.I • Y r)) := by
      ext t
      have h1 := (ContinuousMap.evalCLM ℝ t).integral_comp_comm (hτ.derivative.derivative.integrable_smul l1)
      have h2 := (ContinuousMap.evalCLM ℝ t).integral_comp_comm (hτ.integrable_smul l2)
      simp only [ContinuousMap.evalCLM_apply] at h1 h2
      rw [← h1, ← h2]
      refine (integral_congr_ae (ae_of_all _ fun r => ?_)).trans ((he t t.2 τ hτ).trans
        (integral_congr_ae (ae_of_all _ fun r => ?_)))
      · by_cases hr : κ < r
        · simp only [ContinuousMap.smul_apply, hXr r hr]
        · have h3 : r ∉ tsupport (deriv (deriv τ)) := fun h => hr (hτ.derivative.derivative.beyond h)
          simp only [ContinuousMap.smul_apply, image_eq_zero_of_notMem_tsupport h3, zero_smul]
      · by_cases hr : κ < r
        · simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, hXr r hr, hYr r hr, smul_eq_mul]
        · have h3 : r ∉ tsupport τ := fun h => hr (hτ.beyond h)
          simp only [ContinuousMap.smul_apply, image_eq_zero_of_notMem_tsupport h3, zero_smul]
    have h1 := congrArg (toSq s T) e1
    rw [← ContinuousLinearMap.integral_comp_comm _ (hτ.derivative.derivative.integrable_smul l1),
      ← ContinuousLinearMap.integral_comp_comm _ (hτ.integrable_smul l2)] at h1
    simpa only [map_smul, map_sub, byI_toSq] using h1

/-! ## C. A partial wave in time -/

/-- **One partial wave in time.** Beyond `κ` it is continuous, it vanishes at `κ`, it holds a bounded
number of atoms over any stretch of time, and `i ∂u/∂t = c (-u'' + q u)` on average over the distance. -/
structure IsRadialFlight (q : ℝ → ℝ) (κ c : ℝ) (u : ℝ → ℝ → ℂ) : Prop where
  continuousOn : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (univ ×ˢ Ioi κ)
  core : ∀ s T ε, 0 < ε → ∀ᶠ r in 𝓝[>] κ, ∀ t ∈ Icc s T, ‖u t r‖ ≤ ε
  atoms : ∀ s T, ∃ M, ∀ t ∈ Icc s T, IntegrableOn (fun r => ‖u t r‖ ^ 2) (Ioi κ) ∧ ∫ r in Ioi κ, ‖u t r‖ ^ 2 ≤ M
  equation : ∀ τ, IsTest κ τ → ∀ t, HasDerivAt (fun t => ∫ r, τ r • u t r)
    (-(Complex.I * c) * ∫ r, (q r * τ r - deriv (deriv τ) r) • u t r) t

/-- The integral of a partial wave over a stretch of time. -/
private noncomputable def stretch (u : ℝ → ℝ → ℂ) (a b r : ℝ) : ℂ := ∫ x in a..b, u x r

/-- The mean of a square is at least the square of the mean. -/
private lemma sq_integral_le {f : ℝ → ℂ} (hf : Continuous f) {S T a b : ℝ} (ha : a ∈ Icc S T) (hb : b ∈ Icc S T) :
    ‖∫ x in a..b, f x‖ ^ 2 ≤ (T - S) * ∫ x in Icc S T, ‖f x‖ ^ 2 := by
  have hST : S ≤ T := ha.1.trans ha.2
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x in S..T, ‖f x‖ := ⟨_, rfl⟩
  have h1 : ‖∫ x in a..b, f x‖ ≤ m := by
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    rw [hm, intervalIntegral.integral_of_le hST]
    refine setIntegral_mono_set ((hf.norm.intervalIntegrable S T).1) (ae_of_all _ fun x => norm_nonneg _)
      (ae_of_all _ fun x (hx : x ∈ uIoc a b) => ?_)
    exact ⟨(le_min ha.1 hb.1).trans_lt hx.1, hx.2.trans (max_le ha.2 hb.2)⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hST]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  rcases eq_or_lt_of_le hST with rfl | hlt
  · rw [hm]; simp
  have hδ : 0 < T - S := sub_pos.2 hlt
  have h2 : 0 ≤ ∫ x in S..T, (‖f x‖ - m / (T - S)) ^ 2 := intervalIntegral.integral_nonneg hST fun x _ => sq_nonneg _
  have e : ∀ x, (‖f x‖ - m / (T - S)) ^ 2 = ‖f x‖ ^ 2 - 2 * (m / (T - S)) * ‖f x‖ + (m / (T - S)) ^ 2 := fun x => by ring
  have i1 : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume S T := (hf.norm.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => 2 * (m / (T - S)) * ‖f x‖) volume S T :=
    (continuous_const.mul hf.norm).intervalIntegrable _ _
  simp only [e] at h2
  rw [intervalIntegral.integral_add (i1.sub i2) (by simp), intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, ← hm, intervalIntegral.integral_const, smul_eq_mul] at h2
  have h3 : (T - S) * (∫ x in S..T, ‖f x‖ ^ 2) - m ^ 2 =
      (T - S) * ((∫ x in S..T, ‖f x‖ ^ 2) - 2 * (m / (T - S)) * m + (T - S) * (m / (T - S)) ^ 2) := by
    field_simp; ring
  linarith [mul_nonneg hδ.le h2]

/-- A continuous function whose square has no integral is zero. -/
private lemma eq_zero_of_integral_sq {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi κ))
    (hi : IntegrableOn (fun r => ‖f r‖ ^ 2) (Ioi κ)) (h0 : ∫ r in Ioi κ, ‖f r‖ ^ 2 ≤ 0) : ∀ r, κ < r → f r = 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg (fun r => sq_nonneg _) hi).1
    (le_antisymm h0 (integral_nonneg fun r => sq_nonneg _))
  have h2 : f =ᵐ[volume.restrict (Ioi κ)] fun _ => 0 := by
    filter_upwards [h1] with r hr
    simpa using hr
  exact fun r hr => Measure.eqOn_open_of_ae_eq h2 isOpen_Ioi hf continuousOn_const hr

/-- A limit has at most the mean square of the functions that approach it. -/
lemma lintegral_sq_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : ℕ → α → ℂ} {f : α → ℂ} {C : ℝ≥0∞}
    (hg : ∀ n, AEStronglyMeasurable (g n) μ) (hb : ∀ n, ∫⁻ r, ‖g n r‖ₑ ^ 2 ∂μ ≤ C)
    (hl : ∀ᵐ r ∂μ, Tendsto (fun n => g n r) atTop (𝓝 (f r))) : ∫⁻ r, ‖f r‖ₑ ^ 2 ∂μ ≤ C := by
  have hp : ∀ᵐ r ∂μ, ‖f r‖ₑ ^ 2 = liminf (fun n => ‖g n r‖ₑ ^ 2) atTop := by
    filter_upwards [hl] with r hr
    exact (((ENNReal.continuous_pow 2).tendsto _).comp hr.eNorm).liminf_eq.symm
  rw [lintegral_congr_ae hp]
  refine (lintegral_liminf_le' fun n => (hg n).eNorm.pow_const 2).trans (liminf_le_of_le (by isBoundedDefault) fun b hb' => ?_)
  obtain ⟨n, hn⟩ := hb'.exists
  exact hn.trans (hb n)

namespace IsRadialFlight

variable {q : ℝ → ℝ} {c B : ℝ} {u : ℝ → ℝ → ℂ} (h : IsRadialFlight q κ c u)
include h

lemma continuous_time {r : ℝ} (hr : κ < r) : Continuous fun t => u t r :=
  h.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, hr⟩

/-- The integral over a stretch of time is continuous. -/
private lemma continuousOn_window {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β) :
    ContinuousOn (fun p : ℝ × ℝ => stretch u (α p.1) (β p.1) p.2) (univ ×ˢ Ioi κ) := by
  have key : ∀ γ : ℝ → ℝ, Continuous γ →
      Continuous fun p : ((univ ×ˢ Ioi κ : Set (ℝ × ℝ))) => ∫ x in (0 : ℝ)..γ (p : ℝ × ℝ).1, u x (p : ℝ × ℝ).2 := fun γ hγ => by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ((univ ×ˢ Ioi κ : Set (ℝ × ℝ)))) x => u x (p : ℝ × ℝ).2) ?_ (hγ.comp (continuous_fst.comp continuous_subtype_val))
    exact h.continuousOn.comp_continuous (continuous_snd.prodMk (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst))) fun p => ⟨mem_univ _, p.1.2.2⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((key β hβ).sub (key α hα)).congr fun p => ?_
  exact intervalIntegral.integral_interval_sub_left ((h.continuous_time p.2.2).intervalIntegrable _ _)
    ((h.continuous_time p.2.2).intervalIntegrable _ _)

private lemma continuousOn_stretch (a b : ℝ) : ContinuousOn (stretch u a b) (Ioi κ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun z : Ioi κ × ℝ => u z.2 z.1 :=
    h.continuousOn.comp_continuous (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      fun z => ⟨mem_univ _, z.1.2⟩
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (r : Ioi κ) x => u x r) h1 a b

lemma continuousOn_place (t : ℝ) : ContinuousOn (u t) (Ioi κ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.continuousOn.comp_continuous (f := fun r : Ioi κ => (t, (r : ℝ))) (continuous_const.prodMk continuous_subtype_val)
    fun r => ⟨mem_univ _, r.2⟩

/-- The integral over a stretch of time holds a bounded number of atoms. -/
private lemma atoms_window {S T M a b : ℝ} (ha : a ∈ Icc S T) (hb : b ∈ Icc S T)
    (hM : ∀ t ∈ Icc S T, IntegrableOn (fun r => ‖u t r‖ ^ 2) (Ioi κ) ∧ ∫ r in Ioi κ, ‖u t r‖ ^ 2 ≤ M) :
    IntegrableOn (fun r => ‖stretch u a b r‖ ^ 2) (Ioi κ) ∧
      ∫ r in Ioi κ, ‖stretch u a b r‖ ^ 2 ≤ (T - S) ^ 2 * M := by
  have hST : S ≤ T := ha.1.trans ha.2
  have hp := integrable_sq_prod h.continuousOn hM
  have hle : ∀ r ∈ Ioi κ, ‖stretch u a b r‖ ^ 2 ≤ (T - S) * ∫ t in Icc S T, ‖u t r‖ ^ 2 := fun r hr =>
    sq_integral_le (h.continuous_time hr) ha hb
  have hi2 : IntegrableOn (fun r => (T - S) * ∫ t in Icc S T, ‖u t r‖ ^ 2) (Ioi κ) := hp.integral_prod_right.const_mul _
  have cw : ContinuousOn (fun r => ‖stretch u a b r‖ ^ 2) (Ioi κ) :=
    (h.continuousOn_stretch a b).norm.pow 2
  have hi1 : IntegrableOn (fun r => ‖stretch u a b r‖ ^ 2) (Ioi κ) := by
    refine Integrable.mono' hi2 (cw.aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun r hr => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle r hr
  refine ⟨hi1, (setIntegral_mono_on hi1 hi2 measurableSet_Ioi hle).trans ?_⟩
  rw [integral_const_mul, ← integral_integral_swap hp, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hST)
  refine (setIntegral_mono_on hp.integral_prod_left (integrable_const M) measurableSet_Icc fun t ht => (hM t ht).2).trans ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hST]

/-- The change of an average is the integral of its slope. -/
private lemma change_window (hq : LocallyIntegrableOn q (Ioi κ)) {a b : ℝ} {τ : ℝ → ℝ} (hτ : IsTest κ τ) :
    (∫ r, τ r • u b r) - ∫ r, τ r • u a r =
      -(Complex.I * c) * ∫ r, (q r * τ r - deriv (deriv τ) r) • stretch u a b r := by
  obtain ⟨p, q', hp, hpq, hz⟩ := hτ.exists_range
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun r => q r * τ r - deriv (deriv τ) r := ⟨_, rfl⟩
  have hz2 : ∀ r, r ∉ Icc p q' → deriv (deriv τ) r = 0 := fun r hr => by
    have h1 : tsupport (deriv (deriv τ)) ⊆ tsupport τ := (tsupport_deriv_subset (𝕜 := ℝ)).trans (tsupport_deriv_subset (𝕜 := ℝ))
    have h2 : tsupport τ ⊆ Icc p q' := closure_minimal (fun x hx => by
      by_contra h3; exact hx (hz x fun h4 => h3 (Ioo_subset_Icc_self h4))) isClosed_Icc
    exact image_eq_zero_of_notMem_tsupport fun h3 => hr (h2 (h1 h3))
  have hk0 : ∀ r, r ∉ Icc p q' → k r = 0 := fun r hr => by
    rw [hk]; simp [hz r fun h1 => hr (Ioo_subset_Icc_self h1), hz2 r hr]
  have hsub : ∀ r ∈ Icc p q', κ < r := fun r hr => hp.trans_le hr.1
  have hki : IntegrableOn k (Icc p q') := by
    rw [hk]
    exact ((hq.integrableOn_compact_subset hsub isCompact_Icc).mul_continuousOn hτ.smooth.continuous.continuousOn
      isCompact_Icc).sub (hτ.derivative.derivative.smooth.continuous.continuousOn.integrableOn_compact isCompact_Icc)
  have hon : ∀ f : ℝ → ℂ, ∫ r, k r • f r = ∫ r in Icc p q', k r • f r := fun f =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by rw [hk0 r hr, zero_smul]).symm
  -- the time and the distance together
  have hprod : Integrable (fun z : ℝ × ℝ => k z.2 • u z.1 z.2) ((volume.restrict (uIoc a b)).prod (volume.restrict (Icc p q'))) := by
    have hcomp : IsCompact (uIcc a b ×ˢ Icc p q') := isCompact_uIcc.prod isCompact_Icc
    have cu : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) (uIcc a b ×ˢ Icc p q') :=
      h.continuousOn.mono fun z hz => ⟨mem_univ _, hsub _ hz.2⟩
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn cu
    have hfin : IsFiniteMeasure (volume.restrict (uIoc a b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have h1 : Integrable (fun z : ℝ × ℝ => k z.2) ((volume.restrict (uIoc a b)).prod (volume.restrict (Icc p q'))) :=
      hki.comp_snd _
    have hsub2 : uIoc a b ×ˢ Icc p q' ⊆ uIcc a b ×ˢ Icc p q' := prod_mono_left uIoc_subset_uIcc
    refine h1.smul_bdd (C := C) ?_ ?_
    · rw [Measure.prod_restrict]
      exact (cu.mono hsub2).aestronglyMeasurable (measurableSet_uIoc.prod measurableSet_Icc)
    · rw [Measure.prod_restrict]
      exact (ae_restrict_iff' (measurableSet_uIoc.prod measurableSet_Icc)).2 (ae_of_all _ fun z hz => hC z (hsub2 hz))
  have hG : IntervalIntegrable (fun t => ∫ r in Icc p q', k r • u t r) volume a b := by
    rw [intervalIntegrable_iff]; exact hprod.integral_prod_left
  have hk1 : ∀ t, ∫ r, (q r * τ r - deriv (deriv τ) r) • u t r = ∫ r in Icc p q', k r • u t r := fun t => by
    rw [← hon, hk]
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun t _ => h.equation τ hτ t) (by
    simp only [hk1]; exact hG.const_mul _)
  simp only [hk1] at hF
  have hswap : ∫ t in a..b, ∫ r in Icc p q', k r • u t r = ∫ r, k r • stretch u a b r := by
    rw [intervalIntegral_integral_swap hprod, hon]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
    exact intervalIntegral.integral_smul _ _
  rw [← hF, intervalIntegral.integral_const_mul, hswap, hk]

/-- The integral over a stretch of time solves the equation with the change of `u` as its source. -/
private lemma equation_window (hc : c ≠ 0) (hq : LocallyIntegrableOn q (Ioi κ)) {a b : ℝ} {τ : ℝ → ℝ} (hτ : IsTest κ τ) :
    ∫ r, deriv (deriv τ) r • stretch u a b r =
      ∫ r, τ r • (q r • stretch u a b r - (c⁻¹ : ℝ) • (Complex.I * (u b r - u a r))) := by
  have cr : ∀ t, LocallyIntegrableOn (u t) (Ioi κ) := fun t =>
    (h.continuousOn_place t).locallyIntegrableOn measurableSet_Ioi
  have cw := h.continuousOn_stretch a b
  have lq : LocallyIntegrableOn (fun r => q r • stretch u a b r) (Ioi κ) :=
    LocallyIntegrableOn.smul_continuousOn isOpen_Ioi.isLocallyClosed hq cw
  have j1 := hτ.integrable_smul lq
  have j2 := hτ.derivative.derivative.integrable_smul (cw.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
  have j3 : Integrable fun r => τ r • u b r - τ r • u a r := (hτ.integrable_smul (cr b)).sub (hτ.integrable_smul (cr a))
  have e1 : ∫ r, (q r * τ r - deriv (deriv τ) r) • stretch u a b r =
      (∫ r, τ r • (q r • stretch u a b r)) - ∫ r, deriv (deriv τ) r • stretch u a b r := by
    rw [← integral_sub j1 j2]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [sub_smul, smul_smul, mul_comm]
  have e2 := h.change_window hq (a := a) (b := b) hτ
  rw [e1] at e2
  have e3 : ∀ r, τ r • (q r • stretch u a b r - (c⁻¹ : ℝ) • (Complex.I * (u b r - u a r))) =
      τ r • (q r • stretch u a b r) - ((c : ℂ)⁻¹ * Complex.I) * (τ r • u b r - τ r • u a r) := fun r => by
    simp only [Complex.real_smul]; push_cast; ring
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  rw [integral_congr_ae (ae_of_all _ e3), integral_sub j1 (j3.const_mul _), integral_const_mul,
    integral_sub (hτ.integrable_smul (cr b)) (hτ.integrable_smul (cr a)), e2]
  generalize ∫ r, τ r • (q r • stretch u a b r) = P
  generalize ∫ r, deriv (deriv τ) r • stretch u a b r = Q
  field_simp
  linear_combination (Q - P) * Complex.I_sq

/-- The number of atoms in the integral over a moving stretch of time stays the same. -/
private lemma window_const (hc : c ≠ 0) (hq : LocallyIntegrableOn q (Ioi κ)) (hB : ∀ r, κ < r → -B ≤ q r)
    {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β)
    (hd : ∀ r, κ < r → ∀ t, HasDerivAt (fun t => stretch u (α t) (β t) r) (u (β t) r - u (α t) r) t)
    {s T : ℝ} (hsT : s ≤ T) :
    ∫ r in Ioi κ, ‖stretch u (α T) (β T) r‖ ^ 2 = ∫ r in Ioi κ, ‖stretch u (α s) (β s) r‖ ^ 2 := by
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := s) (b := T)).exists_bound_of_continuousOn hα.continuousOn
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc (a := s) (b := T)).exists_bound_of_continuousOn hβ.continuousOn
  obtain ⟨K, hK⟩ : ∃ K, K = max K₁ K₂ := ⟨_, rfl⟩
  have a1 : ∀ t ∈ Icc s T, α t ∈ Icc (-K) K := fun t ht =>
    abs_le.1 ((hK₁ t ht).trans (hK ▸ le_max_left _ _))
  have a2 : ∀ t ∈ Icc s T, β t ∈ Icc (-K) K := fun t ht =>
    abs_le.1 ((hK₂ t ht).trans (hK ▸ le_max_right _ _))
  have hK0 : 0 ≤ K := by have := a1 s (left_mem_Icc.2 hsT); linarith [this.1, this.2]
  obtain ⟨M, hM⟩ := h.atoms (-K) K
  have hM0 : 0 ≤ M := (integral_nonneg fun r => sq_nonneg _).trans (hM _ (a1 s (left_mem_Icc.2 hsT))).2
  have cs : ∀ {γ : ℝ → ℝ}, Continuous γ → ContinuousOn (fun p : ℝ × ℝ => u (γ p.1) p.2) (univ ×ˢ Ioi κ) := fun hγ =>
    h.continuousOn.comp ((hγ.comp continuous_fst).prodMk continuous_snd).continuousOn fun p hp => ⟨mem_univ _, hp.2⟩
  have cr := h.continuousOn_place
  refine integral_sq_eq_of_solves (V := fun t r => stretch u (α t) (β t) r) (D := fun t r => u (β t) r - u (α t) r)
    (M := max ((K - -K) ^ 2 * M) (4 * M)) hsT hc hq hB (h.continuousOn_window hα hβ) ((cs hβ).sub (cs hα)) hd ?_ ?_ ?_ ?_
  · intro ε hε
    filter_upwards [h.core (-K) K (ε / (2 * K + 1)) (by positivity)] with r hr t ht
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := α t) (b := β t) (f := fun x => u x r)
      (C := ε / (2 * K + 1)) fun x hx => hr x ⟨(le_min (a1 t ht).1 (a2 t ht).1).trans hx.1.le,
        hx.2.trans (max_le (a1 t ht).2 (a2 t ht).2)⟩
    refine h1.trans ?_
    have h2 : |β t - α t| ≤ 2 * K + 1 := abs_le.2 ⟨by linarith [(a1 t ht).2, (a2 t ht).1], by linarith [(a1 t ht).1, (a2 t ht).2]⟩
    calc ε / (2 * K + 1) * |β t - α t| ≤ ε / (2 * K + 1) * (2 * K + 1) := by gcongr
      _ = ε := by field_simp
  · intro t ht
    obtain ⟨h1, h2⟩ := h.atoms_window (a1 t ht) (a2 t ht) hM
    exact ⟨h1, h2.trans (le_max_left _ _)⟩
  · intro t ht
    obtain ⟨i1, l1⟩ := hM _ (a1 t ht)
    obtain ⟨i2, l2⟩ := hM _ (a2 t ht)
    have h1 : ∀ r, ‖u (β t) r - u (α t) r‖ ^ 2 ≤ 2 * ‖u (β t) r‖ ^ 2 + 2 * ‖u (α t) r‖ ^ 2 := fun r => by
      have := norm_sub_le (u (β t) r) (u (α t) r)
      nlinarith [sq_nonneg (‖u (β t) r‖ - ‖u (α t) r‖), norm_nonneg (u (β t) r - u (α t) r)]
    have i3 : IntegrableOn (fun r => 2 * ‖u (β t) r‖ ^ 2 + 2 * ‖u (α t) r‖ ^ 2) (Ioi κ) := (i2.const_mul 2).add (i1.const_mul 2)
    have i4 : IntegrableOn (fun r => ‖u (β t) r - u (α t) r‖ ^ 2) (Ioi κ) :=
      Integrable.mono' i3 ((((cr _).sub (cr _)).norm.pow 2).aestronglyMeasurable measurableSet_Ioi) (ae_of_all _ fun r => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h1 r)
    refine ⟨i4, (integral_mono i4 i3 h1).trans ?_⟩
    rw [integral_add (i2.const_mul 2) (i1.const_mul 2), integral_const_mul, integral_const_mul]
    exact le_trans (by linarith) (le_max_right _ _)
  · intro t _ τ hτ
    exact h.equation_window hc hq hτ

/-- A stretch of time without atoms is zero. -/
private lemma stretch_eq_zero {a b : ℝ} (h0 : ∫ r in Ioi κ, ‖stretch u a b r‖ ^ 2 ≤ 0) : ∀ r, κ < r → stretch u a b r = 0 := by
  obtain ⟨M, hM⟩ := h.atoms (min a b) (max a b)
  have h1 := (h.atoms_window (a := a) (b := b) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ hM).1
  have cw := h.continuousOn_stretch a b
  exact eq_zero_of_integral_sq cw h1 h0

/-- **A partial wave that starts at zero stays zero.** -/
theorem eq_zero_of_start (hc : c ≠ 0) (hq : LocallyIntegrableOn q (Ioi κ)) (hB : ∀ r, κ < r → -B ≤ q r) {a : ℝ}
    (h0 : ∀ r, κ < r → u a r = 0) (t : ℝ) {r : ℝ} (hr : κ < r) : u t r = 0 := by
  have hd : ∀ r, κ < r → ∀ t, HasDerivAt (fun t => stretch u a t r) (u t r - u a r) t := fun r hr t => by
    rw [h0 r hr, sub_zero]
    exact (h.continuous_time hr).integral_hasStrictDerivAt a t |>.hasDerivAt
  have key : ∀ t, ∀ r, κ < r → stretch u a t r = 0 := fun t => by
    have h1 : ∫ r in Ioi κ, ‖stretch u a t r‖ ^ 2 = ∫ r in Ioi κ, ‖stretch u a a r‖ ^ 2 := by
      rcases le_total a t with hat | hat
      · exact h.window_const hc hq hB (α := fun _ => a) (β := fun t => t) continuous_const continuous_id hd hat
      · exact (h.window_const hc hq hB (α := fun _ => a) (β := fun t => t) continuous_const continuous_id hd hat).symm
    exact h.stretch_eq_zero (by rw [h1]; simp [stretch])
  have h1 := hd r hr t
  rw [h0 r hr, sub_zero] at h1
  refine h1.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t => key t r hr))

/-- The number of atoms in the integral over the next stretch of time `ε` is the same at every time. -/
private lemma integral_sq_stretch_eq (hc : c ≠ 0) (hq : LocallyIntegrableOn q (Ioi κ)) (hB : ∀ r, κ < r → -B ≤ q r)
    (ε s t : ℝ) : ∫ r in Ioi κ, ‖stretch u t (t + ε) r‖ ^ 2 = ∫ r in Ioi κ, ‖stretch u s (s + ε) r‖ ^ 2 := by
  have hd : ∀ r, κ < r → ∀ t, HasDerivAt (fun t => stretch u t (t + ε) r) (u (t + ε) r - u t r) t := fun r hr t => by
    have c1 := h.continuous_time hr
    have h1 : ∀ t, HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, u x r) (u t r) t := fun t =>
      (c1.integral_hasStrictDerivAt 0 t).hasDerivAt
    refine (((h1 (t + ε)).comp_add_const t ε).sub (h1 t)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact (intervalIntegral.integral_interval_sub_left (c1.intervalIntegrable _ _) (c1.intervalIntegrable _ _)).symm
  rcases le_total s t with hst | hst
  · exact h.window_const hc hq hB (α := fun t => t) (β := fun t => t + ε) continuous_id (by fun_prop) hd hst
  · exact (h.window_const hc hq hB (α := fun t => t) (β := fun t => t + ε) continuous_id (by fun_prop) hd hst).symm

/-- **A partial wave never holds more atoms than it does over some stretch of time.** -/
theorem lintegral_sq_le (hc : c ≠ 0) (hq : LocallyIntegrableOn q (Ioi κ)) (hB : ∀ r, κ < r → -B ≤ q r) {η : ℝ}
    (hs : ∃ s, ∀ t ∈ Icc s (s + 1), ∫ r in Ioi κ, ‖u t r‖ ^ 2 ≤ η) (t : ℝ) :
    ∫⁻ r in Ioi κ, ‖u t r‖ₑ ^ 2 ≤ ENNReal.ofReal η := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨M', hM'⟩ := h.atoms s (s + 1)
  obtain ⟨M, hM⟩ := h.atoms t (t + 1)
  -- the mean over a short stretch of time
  have key : ∀ n : ℕ, ∫⁻ r in Ioi κ, ‖((1 / ((n : ℝ) + 1))⁻¹ : ℝ) • stretch u t (t + 1 / ((n : ℝ) + 1)) r‖ₑ ^ 2 ≤ ENNReal.ofReal η := by
    intro n
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have h0 : 0 < ε := by rw [hε]; positivity
    have h1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [← hε]
    have b1 := (h.atoms_window (S := s) (T := s + ε) (a := s) (b := s + ε) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      fun t ht => ⟨(hM' t ⟨ht.1, ht.2.trans (by linarith)⟩).1, hs t ⟨ht.1, ht.2.trans (by linarith)⟩⟩).2
    rw [← h.integral_sq_stretch_eq hc hq hB ε s t, add_sub_cancel_left] at b1
    have i1 := (h.atoms_window (S := t) (T := t + 1) (a := t) (b := t + ε) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ hM).1
    have e : ∀ r, ‖(ε⁻¹ : ℝ) • stretch u t (t + ε) r‖ₑ ^ 2 = ENNReal.ofReal ((ε⁻¹) ^ 2 * ‖stretch u t (t + ε) r‖ ^ 2) := fun r => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal (i1.const_mul _) (ae_of_all _ fun r => by positivity), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (ε⁻¹) ^ 2 * _ ≤ (ε⁻¹) ^ 2 * (ε ^ 2 * η) := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = η := by field_simp
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by
      change (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity⟩
  refine lintegral_sq_le_of_tendsto (g := fun (n : ℕ) r => ((1 / ((n : ℝ) + 1))⁻¹ : ℝ) • stretch u t (t + 1 / ((n : ℝ) + 1)) r)
    (fun n => ?_) key ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_))
  · have c1 := h.continuousOn_stretch t (t + 1 / ((n : ℝ) + 1))
    exact (c1.const_smul ((1 / ((n : ℝ) + 1))⁻¹ : ℝ)).aestronglyMeasurable measurableSet_Ioi
  · have h1 : HasDerivAt (fun x => stretch u t x r) (u t r) t :=
      ((h.continuous_time hr).integral_hasStrictDerivAt t t).hasDerivAt
    have h2 := h1.tendsto_slope_zero_right.comp hlim
    simpa only [Function.comp_def, stretch, intervalIntegral.integral_same, sub_zero] using h2

/-- **A partial wave that holds as few atoms as you like at some times is zero.** -/
theorem eq_zero_of_small (hc : c ≠ 0) (hq : LocallyIntegrableOn q (Ioi κ)) (hB : ∀ r, κ < r → -B ≤ q r)
    (hs : ∀ η, 0 < η → ∃ s, ∀ t ∈ Icc s (s + 1), ∫ r in Ioi κ, ‖u t r‖ ^ 2 ≤ η) (t : ℝ) {r : ℝ} (hr : κ < r) :
    u t r = 0 := by
  have key : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ t, ∀ r, κ < r → stretch u t (t + ε) r = 0 := fun ε hε t => by
    refine h.stretch_eq_zero (le_of_forall_pos_le_add fun η hη => ?_)
    obtain ⟨s, hs⟩ := hs η hη
    obtain ⟨M', hM'⟩ := h.atoms s (s + 1)
    rw [h.integral_sq_stretch_eq hc hq hB ε s t, zero_add]
    refine (h.atoms_window (S := s) (T := s + 1) (a := s) (b := s + ε) ⟨le_rfl, by linarith⟩
        ⟨by linarith [hε.1], by linarith [hε.2]⟩ fun t ht => ⟨(hM' t ht).1, hs t ht⟩).2.trans (le_of_eq (by ring))
  have c1 := h.continuous_time hr
  have h1 : HasDerivAt (fun x => ∫ y in (t - 1 / 2)..x, u y r) (u t r) t :=
    (c1.integral_hasStrictDerivAt (t - 1 / 2) t).hasDerivAt
  refine h1.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (by linarith : t - 1 / 2 < t) (by linarith : t < t + 1 / 2)] with x hx
  have h2 := key (x - (t - 1 / 2)) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (t - 1 / 2) r hr
  rwa [add_sub_cancel] at h2

end IsRadialFlight

end PhyslibColdAtoms.Scattering
