/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.EnergyRange
import PhyslibColdAtoms.Scattering.OutgoingRate

/-!
# How fast each partial wave takes its final form

## Overview

The scattered part `S` of a partial wave, the wave minus the free one, solves `S'' + k²S = Q` with a
source `Q` that falls as `1/r²`. So it reaches its final form `f_l e^{ikr}` at the rate `1/r`
(`OutgoingRate`). The bounds hold for all wave numbers of a range at once. For the high waves they
fall as `1/σ⁷` in size and as `1/σ³` in the rate, where `σ² ≈ l`.

## Key results

* `LongTail.outPart_solves` : the equation of the scattered part.
* `LongTail.scatteredPart_rate` : **the rate for one wave** from a bound on its source.
* `LongTail.exists_high_rate`, `LongTail.exists_high_near` : the high waves.
* `LongTail.exists_low_rate` : any one wave.

## Hypotheses

Those of `WaveFarAway`, for wave numbers `0 < k₁ ≤ k ≤ k₂`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

namespace LongTail

variable (L : LongTail)

/-- The scattered part of the wave `l`: the wave minus the free one. -/
noncomputable def outPart (l : ℕ) (k r : ℝ) : ℂ :=
  Complex.I ^ l * (L.radial l k r / L.farFactor l k - freeS l (k * r)) / k

/-- Its slope. -/
noncomputable def outSlope (l : ℕ) (k r : ℝ) : ℂ :=
  Complex.I ^ l * (L.radialSlope l k r / L.farFactor l k - k * freeS' l (k * r)) / k

/-- What drives it: the centrifugal term, and the potential times the whole wave. -/
noncomputable def outSource (l : ℕ) (k r : ℝ) : ℂ :=
  (l * (l + 1) / r ^ 2 : ℝ) * L.outPart l k r +
    Complex.I ^ l * ((L.U r * L.radial l k r : ℝ) : ℂ) / L.farFactor l k / k

lemma scatteredPart_eq (l : ℕ) (k r : ℝ) :
    L.scatteredPart l k r = L.outPart l k r * Complex.exp (-(Complex.I * (k * r : ℝ))) := by
  rw [scatteredPart, outPart]; ring

lemma norm_scatteredPart (l : ℕ) (k r : ℝ) : ‖L.scatteredPart l k r‖ = ‖L.outPart l k r‖ := by
  rw [scatteredPart_eq, norm_mul, norm_exp_neg, mul_one]

variable {L}

lemma ofReal_ac {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun r => (f r : ℂ)) a b :=
  Complex.isometry_ofReal.lipschitzWith.comp_absolutelyContinuousOnInterval hf

private lemma hasDerivAt_free (l : ℕ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (fun r => freeS l (k * r)) (k * freeS' l (k * r)) r ∧
      HasDerivAt (fun r => k * freeS' l (k * r)) ((l * (l + 1) / r ^ 2 - k ^ 2) * freeS l (k * r)) r := by
  have hm : HasDerivAt (fun r : ℝ => k * r) k r := by simpa using (hasDerivAt_id' r).const_mul k
  constructor
  · exact ((hasDerivAt_freeS l (mul_pos hk hr).ne').comp r hm).congr_deriv (by ring)
  · refine (((hasDerivAt_freeS' l (mul_pos hk hr).ne').comp r hm).const_mul k).congr_deriv ?_
    field_simp

private lemma ac_free (l : ℕ) {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun r => k * freeS' l (k * r)) a b := by
  have hge : ∀ x ∈ uIcc a b, 0 < x := fun x hx => by
    rw [uIcc_of_le hab] at hx; exact ha.trans_le hx.1
  have hc : ContinuousOn (fun r => (l * (l + 1) / r ^ 2 - k ^ 2) * freeS l (k * r)) (uIcc a b) := by
    have h1 : ContinuousOn (fun r : ℝ => (l * (l + 1) / r ^ 2 - k ^ 2 : ℝ)) (uIcc a b) :=
      (continuousOn_const.div (by fun_prop) fun x hx => pow_ne_zero 2 (hge x hx).ne').sub continuousOn_const
    exact h1.mul fun x hx => (hasDerivAt_free l hk (hge x hx)).1.continuousAt.continuousWithinAt
  exact absolutelyContinuous_of_hasDerivAt (fun x hx => (hasDerivAt_free l hk (hge x hx)).2) hc

/-- The scattered part solves `S'' + k²S = Q`. -/
lemma outPart_solves (l : ℕ) {k r₁ : ℝ} (hk : 0 < k) (hr₁ : L.core < r₁) :
    (∀ r, r₁ ≤ r → HasDerivAt (L.outPart l k) (L.outSlope l k r) r) ∧
      (∀ b, r₁ ≤ b → AbsolutelyContinuousOnInterval (L.outSlope l k) r₁ b) ∧
      ∀ᵐ r, r₁ < r → HasDerivAt (L.outSlope l k) (L.outSource l k r - k ^ 2 * L.outPart l k r) r := by
  have hr0 : 0 < r₁ := L.core_nonneg.trans_lt hr₁
  have hT := L.tailWave l k hr₁
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨fun r hr => ?_, fun b hb => ?_, ?_⟩
  · have hr' := hr0.trans_le hr
    exact ((((hT.hasDerivAt r hr).ofReal_comp.div_const (L.farFactor l k)).sub
      ((hasDerivAt_free l hk hr').1.ofReal_comp.congr_deriv (by push_cast; rfl))).const_mul (Complex.I ^ l)).div_const (k : ℂ)
  · have a1 := (ofReal_ac (hT.ac b hb)).const_smul (Complex.I ^ l / L.farFactor l k / k)
    have a2 := (ofReal_ac (ac_free l hk hr0 hb)).const_smul (Complex.I ^ l / k)
    refine (a1.sub a2).congr fun x _ => ?_
    simp only [Pi.sub_apply, smul_eq_mul, outSlope]
    push_cast
    ring
  · filter_upwards [hT.eq] with r hr hrr
    have hr' := hr0.trans hrr
    have h := (((((hr hrr).ofReal_comp.div_const (L.farFactor l k)).sub
      (hasDerivAt_free l hk hr').2.ofReal_comp).const_mul (Complex.I ^ l)).div_const (k : ℂ))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
    · simp only [Pi.sub_apply, outSlope]
      push_cast
      ring
    rw [outSource, outPart]
    push_cast
    ring

variable {D R k : ℝ}

/-- Far away the scattered part only goes out. -/
lemma tendsto_outSlope (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ) :
    Tendsto (fun r => L.outSlope l k r - Complex.I * k * L.outPart l k r) atTop (𝓝 0) := by
  have hZ := farFactor_ne_zero hR hD hk l
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkr : Tendsto (fun r => k * r) atTop atTop := tendsto_id.const_mul_atTop hk
  obtain ⟨tA, tB, -⟩ := tendsto_factors hR hD hk l
  have cA := (Complex.continuous_ofReal.tendsto _).comp tA
  have cB := (Complex.continuous_ofReal.tendsto _).comp tB
  have s1 := (Complex.continuous_ofReal.tendsto 0).comp ((tendsto_freeS l).comp hkr)
  have s2 := (Complex.continuous_ofReal.tendsto 0).comp ((tendsto_freeS' l).comp hkr)
  have c1 := (Complex.continuous_ofReal.tendsto 0).comp ((tendsto_freeC l).comp hkr)
  have c2 := (Complex.continuous_ofReal.tendsto 0).comp ((tendsto_freeC' l).comp hkr)
  simp only [Complex.ofReal_zero, Function.comp_def] at s1 s2 c1 c2 cA cB
  -- the incoming part of the factors
  have h1 : Tendsto (fun r => ((L.sineFactor l k r : ℂ) - Complex.I * L.cosineFactor l k r) / L.farFactor l k - 1)
      atTop (𝓝 0) := by
    have h := ((cA.sub (cB.const_mul Complex.I)).div_const (L.farFactor l k)).sub_const 1
    rwa [show ((L.farSin l k : ℂ) - Complex.I * L.farCos l k) = L.farFactor l k from rfl, div_self hZ,
      sub_self] at h
  have h2 : Tendsto (fun r => ((freeC' l (k * r) + freeS l (k * r) : ℝ) : ℂ) +
      Complex.I * ((freeS' l (k * r) - freeC l (k * r) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (c2.add s1).add ((s2.sub c1).const_mul Complex.I)
    simp only [add_zero, sub_zero, mul_zero] at h
    refine h.congr fun r => ?_
    push_cast
    ring
  have h3 : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun r => (freeS' l (k * r) : ℂ) - Complex.I * freeS l (k * r)) := by
    refine ⟨2 + 2, ?_⟩
    rw [eventually_map]
    have b1 := (s1.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < 1 by simp))
    have b2 := (s2.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < 1 by simp))
    filter_upwards [b1, b2] with r b1 b2
    rw [Complex.norm_real, Real.norm_eq_abs] at b1 b2
    have q1 := Real.abs_sin_le_one (k * r - l * (Real.pi / 2))
    have q2 := Real.abs_cos_le_one (k * r - l * (Real.pi / 2))
    have p1 := abs_sub_abs_le_abs_sub (freeS l (k * r)) (Real.sin (k * r - l * (Real.pi / 2)))
    have p2 := abs_sub_abs_le_abs_sub (freeS' l (k * r)) (Real.cos (k * r - l * (Real.pi / 2)))
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith
  have h4 := ((h1.zero_mul_isBoundedUnder_le h3).add ((cB.div_const (L.farFactor l k)).mul h2)).const_mul
    (Complex.I ^ l)
  simp only [mul_zero, add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  obtain ⟨e1, e2⟩ := eq_freeMix l hk.ne' hr.ne' (L.radial l k) (L.radialSlope l k)
  rw [← show L.sineFactor l k r = sFactor l k (L.radial l k) (L.radialSlope l k) r from rfl,
    ← show L.cosineFactor l k r = cFactor l k (L.radial l k) (L.radialSlope l k) r from rfl] at e1 e2
  rw [outSlope, outPart, e1, e2, freeMix, freeMix']
  push_cast
  field_simp
  linear_combination ((L.cosineFactor l k r : ℂ) * freeS l (k * r)) * Complex.I_sq

/-- **The rate for one wave**, from a bound on its source. -/
lemma scatteredPart_rate (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ)
    {r₁ M : ℝ} (hr₁ : L.core < r₁) (hM : ∀ r, r₁ < r → ‖L.outSource l k r‖ ≤ M / r ^ 2) {r : ℝ}
    (hr : r₁ ≤ r) : ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤ M / (k * r) := by
  obtain ⟨h1, h2, h3⟩ := L.outPart_solves l hk hr₁
  rw [scatteredPart_eq]
  refine outgoing_rate (L.core_nonneg.trans_lt hr₁) h1 h2 (Q := L.outSource l k) ?_ hk
    ((tendsto_scatteredPart hR hD hk l).congr fun r => scatteredPart_eq L l k r)
    (tendsto_outSlope hR hD hk l) hr
  filter_upwards [h3] with r h hr using ⟨h hr, hM r hr⟩

/-! ## B. The high waves, for all wave numbers of a range at once -/

private lemma norm_outPart_le {l : ℕ} (hn : 0 < L.farNorm l k) (hZ : L.farFactor l k ≠ 0) (hk : 0 < k) {r c : ℝ}
    (h1 : |L.radial l k r - L.farSin l k * freeS l (k * r)| ≤ c * L.farNorm l k)
    (h2 : |L.farCos l k * freeS l (k * r)| ≤ c * L.farNorm l k) : ‖L.outPart l k r‖ ≤ 2 * c / k := by
  have e : (L.radial l k r / L.farFactor l k - freeS l (k * r) : ℂ) =
      (((L.radial l k r - L.farSin l k * freeS l (k * r) : ℝ) : ℂ) +
        Complex.I * ((L.farCos l k * freeS l (k * r) : ℝ) : ℂ)) / L.farFactor l k := by
    field_simp
    rw [farFactor]
    push_cast
    ring
  rw [outPart, norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    e, norm_div, norm_farFactor, Complex.norm_real, Real.norm_of_nonneg hk.le]
  have h3 : ‖((L.radial l k r - L.farSin l k * freeS l (k * r) : ℝ) : ℂ) +
      Complex.I * ((L.farCos l k * freeS l (k * r) : ℝ) : ℂ)‖ ≤ 2 * c * L.farNorm l k := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith
  calc _ ≤ 2 * c * L.farNorm l k / L.farNorm l k / k := by gcongr
    _ = _ := by field_simp

variable {k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁)
  (hk₂ : k₁ ≤ k₂)
include hR hD hk₁ hk₂

/-- The high waves: their size and their distance to the final form. -/
theorem exists_high_rate {r₁ : ℝ} (hr₁ : L.core < r₁) : ∃ K, 0 ≤ K ∧ ∀ᶠ l : ℕ in atTop, ∀ k ∈ Icc k₁ k₂,
    ∀ r, r₁ ≤ r → ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤ K * (rootL l ^ 7)⁻¹ ∧
      ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤ K * (rootL l ^ 3)⁻¹ / r := by
  obtain ⟨D', hD'⟩ := exists_tail_const hR hD
  have hD0 : 0 ≤ D' := TailWave.tail_const_nonneg (L.core_nonneg.trans_lt hR) fun r hr => hD' r (hR.trans hr)
  have hk₂0 : 0 < k₂ := hk₁.trans_le hk₂
  obtain ⟨K, hK0, hK⟩ := exists_free_dist_range hD' hk₁ hk₂ hr₁
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = 2 * K / k₁ := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  refine ⟨2 * K₁ + (K₁ + 48 * D' * k₂ ^ 4 / k₁) / k₁, by positivity, ?_⟩
  filter_upwards [hK, eventually_highWave_le hD' k₂, eventually_ge_atTop 1] with l hl hh hl1 k hkI
  have hk : 0 < k := hk₁.trans_le hkI.1
  have hn := farNorm_pos hR hD hk l
  have hZ := farFactor_ne_zero hR hD hk l
  obtain ⟨g1, g2, g3, g4, -⟩ := rootL_facts hl1
  have hi : (rootL l ^ 7)⁻¹ ≤ (rootL l ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ g4 (by norm_num))
  -- the size
  have size : ∀ r, r₁ ≤ r → ‖L.outPart l k r‖ ≤ K₁ * (rootL l ^ 7)⁻¹ := fun r hr => by
    obtain ⟨h1, h2⟩ := hl k hkI r hr
    refine (norm_outPart_le hn hZ hk h1 h2).trans ?_
    rw [hK₁]
    calc 2 * (K * (rootL l ^ 7)⁻¹) / k ≤ 2 * (K * (rootL l ^ 7)⁻¹) / k₁ := by gcongr; exact hkI.1
      _ = _ := by ring
  have hlim : ‖L.partialAmplitude l k‖ ≤ K₁ * (rootL l ^ 7)⁻¹ := by
    refine le_of_tendsto (tendsto_scatteredPart hR hD hk l).norm ?_
    filter_upwards [eventually_ge_atTop r₁] with r hr
    rw [norm_scatteredPart]; exact size r hr
  -- the source
  have hsrc : ∀ r, r₁ < r → ‖L.outSource l k r‖ ≤
      (K₁ + 48 * D' * k₂ ^ 4 / k₁) * (rootL l ^ 3)⁻¹ / r ^ 2 := fun r hr => by
    have hrc := hr₁.trans hr
    have hr0 := L.core_nonneg.trans_lt hrc
    obtain ⟨tA, tB, -⟩ := tendsto_factors hR hD hk l
    obtain ⟨f1, f2⟩ := (hh k hk hkI.2).force_le tA tB hn.le (L.farNorm_sq l) hrc
    have f3 : |L.U r * L.radial l k r| ≤ 48 * D' * k ^ 4 * (rootL l ^ 7)⁻¹ * L.farNorm l k / r ^ 2 := by
      obtain ⟨b, hb⟩ : ∃ b, b = rootL l ^ 2 / (2 * k) := ⟨_, rfl⟩
      have hb0 : 0 < b := by rw [hb]; positivity
      rw [← hb] at f1
      have e : 48 * D' * k ^ 4 * (rootL l ^ 7)⁻¹ * L.farNorm l k / r ^ 2 =
          D' / (b ^ 4 * r ^ 2) * (3 * rootL l * L.farNorm l k) := by
        rw [hb]; field_simp; ring
      rw [e]
      rcases le_total r b with h | h
      · refine f1.trans ?_
        have : b ^ 4 * r ^ 2 ≤ b ^ 6 := by
          calc b ^ 4 * r ^ 2 ≤ b ^ 4 * b ^ 2 := by gcongr
            _ = _ := by ring
        gcongr
      · refine f2.trans ?_
        have : b ^ 4 * r ^ 2 ≤ r ^ 6 := by
          calc b ^ 4 * r ^ 2 ≤ r ^ 4 * r ^ 2 := by gcongr
            _ = _ := by ring
        gcongr
    have p1 : ‖((l * (l + 1) / r ^ 2 : ℝ) : ℂ) * L.outPart l k r‖ ≤ K₁ * (rootL l ^ 3)⁻¹ / r ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← g2]
      calc (rootL l ^ 2) ^ 2 / r ^ 2 * ‖L.outPart l k r‖ ≤ (rootL l ^ 2) ^ 2 / r ^ 2 * (K₁ * (rootL l ^ 7)⁻¹) := by
            gcongr; exact size r hr.le
        _ = _ := by field_simp
    have p2 : ‖Complex.I ^ l * ((L.U r * L.radial l k r : ℝ) : ℂ) / L.farFactor l k / k‖ ≤
        48 * D' * k₂ ^ 4 / k₁ * (rootL l ^ 3)⁻¹ / r ^ 2 := by
      rw [norm_div, norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_farFactor,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk.le, Real.norm_eq_abs]
      calc |L.U r * L.radial l k r| / L.farNorm l k / k
          ≤ 48 * D' * k ^ 4 * (rootL l ^ 7)⁻¹ * L.farNorm l k / r ^ 2 / L.farNorm l k / k := by gcongr
        _ = 48 * D' * k ^ 4 / k * (rootL l ^ 7)⁻¹ / r ^ 2 := by field_simp
        _ ≤ _ := by
          have h1 := hkI.1
          have h2 := hkI.2
          gcongr
    refine (norm_add_le _ _).trans ((add_le_add p1 p2).trans (le_of_eq ?_))
    ring
  intro r hr
  have hr0 := (L.core_nonneg.trans_lt hr₁).trans_le hr
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_scatteredPart]
    have h1 := size r hr
    have h2 : 0 ≤ (K₁ + 48 * D' * k₂ ^ 4 / k₁) / k₁ * (rootL l ^ 7)⁻¹ := by positivity
    linarith
  · refine (scatteredPart_rate hR hD hk l hr₁ hsrc hr).trans ?_
    calc (K₁ + 48 * D' * k₂ ^ 4 / k₁) * (rootL l ^ 3)⁻¹ / (k * r)
        ≤ (K₁ + 48 * D' * k₂ ^ 4 / k₁) * (rootL l ^ 3)⁻¹ / (k₁ * r) := by gcongr; exact hkI.1
      _ = (K₁ + 48 * D' * k₂ ^ 4 / k₁) / k₁ * (rootL l ^ 3)⁻¹ / r := by field_simp
      _ ≤ _ := by gcongr; linarith

/-- The high waves close to the core. -/
theorem exists_high_near {r₁ : ℝ} (hr₁ : L.core < r₁) : ∃ K, 0 ≤ K ∧ ∀ᶠ l : ℕ in atTop, ∀ k ∈ Icc k₁ k₂,
    ∀ r, L.core < r → r ≤ r₁ → ‖L.scatteredPart l k r‖ ≤ K * (((l : ℝ) + 1) ^ 9)⁻¹ := by
  obtain ⟨D', hD'⟩ := exists_tail_const hR hD
  have hk₂0 : 0 < k₂ := hk₁.trans_le hk₂
  have hr0 : 0 < r₁ := L.core_nonneg.trans_lt hr₁
  obtain ⟨E, hE0, hE⟩ := exists_freeS_bound (mul_pos hk₂0 hr0)
  refine ⟨(3 * (8 * k₂ * r₁) ^ 10 + E) / k₁, by positivity, ?_⟩
  filter_upwards [exists_value_bound_start_le hD' k₂ hr0] with l hl k hkI r hrc hr
  have hk : 0 < k := hk₁.trans_le hkI.1
  have hn := farNorm_pos hR hD hk l
  have hr' := L.core_nonneg.trans_lt hrc
  have h1 := hl k hk hkI.2 r hrc (by linarith)
  have h2 := (hE (k * r) (by positivity) (mul_le_mul hkI.2 hr hr'.le hk₂0.le) l).1
  rw [norm_scatteredPart, outPart, norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hk.le]
  have h3 : ‖(L.radial l k r / L.farFactor l k - freeS l (k * r) : ℂ)‖ ≤
      (3 * (8 * k₂ * r₁) ^ 10 + E) * (((l : ℝ) + 1) ^ 9)⁻¹ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_farFactor, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      add_mul]
    refine add_le_add ?_ h2
    rwa [div_le_iff₀ hn]
  calc _ ≤ (3 * (8 * k₂ * r₁) ^ 10 + E) * (((l : ℝ) + 1) ^ 9)⁻¹ / k₁ := by gcongr; exact hkI.1
    _ = _ := by ring

/-! ## C. Any one wave, for all wave numbers of a range at once -/

/-- One wave: its size and its distance to the final form. -/
theorem exists_low_rate (l : ℕ) {r₁ : ℝ} (hr₁ : L.core < r₁) : ∃ K, 0 ≤ K ∧ ∀ k ∈ Icc k₁ k₂,
    (∀ r, L.core < r → ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤ K) ∧
      ∀ r, r₁ ≤ r → ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤ K / r := by
  obtain ⟨D', hD'⟩ := exists_tail_const hR hD
  have hD0 : 0 ≤ D' := TailWave.tail_const_nonneg (L.core_nonneg.trans_lt hR) fun r hr => hD' r (hR.trans hr)
  have hk₂0 : 0 < k₂ := hk₁.trans_le hk₂
  have hr0 : 0 < r₁ := L.core_nonneg.trans_lt hr₁
  have hsub : Icc k₁ k₂ ⊆ Ioi 0 := fun k hk => hk₁.trans_le hk.1
  -- the amplitude far away stays away from zero
  obtain ⟨n₀, hn₀, hn⟩ : ∃ n₀, 0 < n₀ ∧ ∀ k ∈ Icc k₁ k₂, n₀ ≤ L.farNorm l k := by
    have hc : ContinuousOn (fun k => L.farNorm l k) (Icc k₁ k₂) :=
      ((continuousOn_farFactor hR hD l).norm.mono hsub).congr fun k _ => (norm_farFactor L l k).symm
    obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hk₂) hc
    exact ⟨_, farNorm_pos hR hD (hsub hz) l, fun k hk => hmin hk⟩
  obtain ⟨a₀, K, e1, e2, hK, hfar⟩ := exists_far_bound hR hD hk₁ l hk₂
  obtain ⟨B, hB0, hB⟩ := exists_radial_bound (L := L) l k₂ (hR.le.trans e1)
  have ha0 : 0 < a₀ := by linarith
  -- the free wave
  obtain ⟨E, hE0, hE⟩ := exists_freeS_bound (mul_pos hk₂0 ha0)
  have hu : ∀ k ∈ Icc k₁ k₂, ∀ r, L.core < r → |L.radial l k r| ≤ B + 2 * K := fun k hkI r hr => by
    have hk : 0 < k := hsub hkI
    rcases le_total r a₀ with h | h
    · have := hB k (by rw [abs_of_pos hk]; exact hkI.2) r ⟨hr.le, h⟩
      linarith
    · obtain ⟨-, h1, h2⟩ := hfar k hkI r h
      have hr' : 0 < r := by linarith
      obtain ⟨b1, b2⟩ := h2 (k * r) (mul_le_mul hkI.1 h ha0.le hk.le)
      have e := (eq_freeMix l hk.ne' hr'.ne' (L.radial l k) (L.radialSlope l k)).1
      rw [freeMix] at e
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have c1 : |L.sineFactor l k r| * |freeS l (k * r)| ≤ |L.sineFactor l k r| * 2 := by gcongr
      have c2 : |L.cosineFactor l k r| * |freeC l (k * r)| ≤ |L.cosineFactor l k r| * 2 := by gcongr
      change |L.sineFactor l k r| * |freeS l (k * r)| + |L.cosineFactor l k r| * |freeC l (k * r)| ≤ _
      linarith
  have hs : ∀ k ∈ Icc k₁ k₂, ∀ r, L.core < r → |freeS l (k * r)| ≤ E + 2 := fun k hkI r hr => by
    have hk : 0 < k := hsub hkI
    have hr' := L.core_nonneg.trans_lt hr
    rcases le_total r a₀ with h | h
    · refine ((hE (k * r) (by positivity) (mul_le_mul hkI.2 h hr'.le hk₂0.le) l).1).trans ?_
      have : E * (((l : ℝ) + 1) ^ 9)⁻¹ ≤ E * 1 := by
        gcongr
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]))
      linarith
    · have := ((hfar k hkI r h).2.2 (k * r) (mul_le_mul hkI.1 h ha0.le hk.le)).1
      linarith
  obtain ⟨S, hS⟩ : ∃ S, S = ((B + 2 * K) / n₀ + (E + 2)) / k₁ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have size : ∀ k ∈ Icc k₁ k₂, ∀ r, L.core < r → ‖L.outPart l k r‖ ≤ S := fun k hkI r hr => by
    have hk : 0 < k := hsub hkI
    rw [outPart, norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hk.le, hS]
    have h3 : ‖(L.radial l k r / L.farFactor l k - freeS l (k * r) : ℂ)‖ ≤ (B + 2 * K) / n₀ + (E + 2) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_farFactor, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have := hn k hkI
      have := hu k hkI r hr
      have := hs k hkI r hr
      gcongr
    gcongr
    exact hkI.1
  obtain ⟨M, hM⟩ : ∃ M, M = l * (l + 1) * S + D' / r₁ ^ 4 * (B + 2 * K) / n₀ / k₁ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨2 * S + M / k₁, by positivity, fun k hkI => ⟨fun r hr => ?_, fun r hr => ?_⟩⟩
  · have hk : 0 < k := hsub hkI
    have hlim : ‖L.partialAmplitude l k‖ ≤ S := by
      refine le_of_tendsto (tendsto_scatteredPart hR hD hk l).norm ?_
      filter_upwards [eventually_gt_atTop L.core] with r hr
      rw [norm_scatteredPart]; exact size k hkI r hr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_scatteredPart]
    have h1 := size k hkI r hr
    have : 0 ≤ M / k₁ := by positivity
    linarith
  · have hk : 0 < k := hsub hkI
    have hr' := hr0.trans_le hr
    refine (scatteredPart_rate hR hD hk l hr₁ (M := M) (fun s hs' => ?_) hr).trans ?_
    · have hsc := hr₁.trans hs'
      have hs0 := hr0.trans hs'
      have p1 : ‖((l * (l + 1) / s ^ 2 : ℝ) : ℂ) * L.outPart l k s‖ ≤ l * (l + 1) * S / s ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc l * (l + 1) / s ^ 2 * ‖L.outPart l k s‖ ≤ l * (l + 1) / s ^ 2 * S := by
              gcongr; exact size k hkI s hsc
          _ = _ := by ring
      have p2 : ‖Complex.I ^ l * ((L.U s * L.radial l k s : ℝ) : ℂ) / L.farFactor l k / k‖ ≤
          D' / r₁ ^ 4 * (B + 2 * K) / n₀ / k₁ / s ^ 2 := by
        rw [norm_div, norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_farFactor,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk.le, Real.norm_eq_abs, abs_mul]
        have q1 : |L.U s| ≤ D' / r₁ ^ 4 / s ^ 2 := by
          refine (hD' s hsc).trans ?_
          rw [div_div]
          gcongr
          calc r₁ ^ 4 * s ^ 2 ≤ s ^ 4 * s ^ 2 := by gcongr
            _ = _ := by ring
        calc |L.U s| * |L.radial l k s| / L.farNorm l k / k
            ≤ D' / r₁ ^ 4 / s ^ 2 * (B + 2 * K) / n₀ / k₁ := by
              have := hn k hkI
              have := hu k hkI s hsc
              have := hkI.1
              gcongr
          _ = _ := by ring
      refine (norm_add_le _ _).trans ((add_le_add p1 p2).trans (le_of_eq ?_))
      rw [hM]; ring
    · calc M / (k * r) ≤ M / (k₁ * r) := by gcongr; exact hkI.1
        _ = M / k₁ / r := by field_simp
        _ ≤ _ := by gcongr; linarith

end LongTail

end PhyslibColdAtoms.Scattering
