/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.WaveFarAway

/-!
# The partial waves as functions of the energy

## Overview

The regular partial waves and their limits far away depend continuously on the wave number `k`, and so
does the amplitude of each partial wave.

## Key results

* `LongTail.continuous_radial_energy` : the wave and its slope at a fixed distance.
* `LongTail.exists_far_bound` : the factors reach their limits at the rate `1/r`, for a range of `k`.
* `LongTail.continuousOn_partialAmplitude` : **`f_l(k)` is continuous** for `k > 0`.

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

namespace LongTail

variable {L : LongTail}

/-! ## A. Each partial wave depends continuously on the wave number -/

private lemma coeff_mono {k K : ℝ} (hk : |k| ≤ K) : BoundedBy (L.coeff k) (L.bound + K ^ 2) :=
  ⟨(L.coeff_boundedBy k).meas, fun r => ((L.coeff_boundedBy k).abs_le r).trans (by
    have := sq_le_sq' (abs_le.1 hk).1 (abs_le.1 hk).2
    linarith)⟩

private lemma coeff_sub (k k' s : ℝ) : |L.coeff k s - L.coeff k' s| ≤ |k ^ 2 - k' ^ 2| := by
  rw [coeff, coeff, show L.U s - k ^ 2 - (L.U s - k' ^ 2) = -(k ^ 2 - k' ^ 2) by ring, abs_neg]

lemma continuous_regular_flux (d : ℕ) {r : ℝ} (hr : L.core ≤ r) :
    Continuous (fun k => L.regular d k r) ∧ Continuous fun k => L.flux d k r := by
  have key : ∀ k₀, ∃ C, 0 ≤ C ∧ ∀ᶠ k in 𝓝 k₀, |L.regular d k r - L.regular d k₀ r| ≤ |k ^ 2 - k₀ ^ 2| * C ∧
      |L.flux d k r - L.flux d k₀ r| ≤ |k ^ 2 - k₀ ^ 2| * C := fun k₀ => by
    obtain ⟨C, hC, h⟩ := exists_regWave_sub_le (d := d) (coeff_mono (L := L) (K := |k₀| + 1) (k := k₀)
      (by linarith)) ((L.cut L.core le_rfl).continuous_regStart d) L.core_nonneg hr
    refine ⟨C, hC, ?_⟩
    have h1 : ∀ᶠ k in 𝓝 k₀, |k| < |k₀| + 1 :=
      continuous_abs.continuousAt.eventually_lt_const (lt_add_one _)
    filter_upwards [h1] with k hk
    obtain ⟨h2, h3⟩ := h (L.coeff k) _ (coeff_mono hk.le) (coeff_sub k k₀)
    refine ⟨h2, ?_⟩
    rw [flux, flux, add_sub_add_left_eq_sub]
    exact h3
  have lim : ∀ (k₀ C : ℝ), Tendsto (fun k => |k ^ 2 - k₀ ^ 2| * C) (𝓝 k₀) (𝓝 0) := fun k₀ C => by
    have h : Continuous fun k : ℝ => |k ^ 2 - k₀ ^ 2| * C := by fun_prop
    simpa using h.tendsto k₀
  constructor <;> refine continuous_iff_continuousAt.2 fun k₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  · obtain ⟨C, -, h⟩ := key k₀
    exact squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) (h.mono fun k hk => hk.1) (lim k₀ C)
  · obtain ⟨C, -, h⟩ := key k₀
    exact squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) (h.mono fun k hk => hk.2) (lim k₀ C)

lemma continuous_radial_energy (l : ℕ) {r : ℝ} (hr : L.core ≤ r) :
    Continuous (fun k => L.radial l k r) ∧ Continuous fun k => L.radialSlope l k r := by
  obtain ⟨h1, h2⟩ := continuous_regular_flux (L := L) (2 * l + 2) hr
  exact ⟨continuous_const.mul h1, (continuous_const.mul h1).add (h2.div_const _)⟩

/-- One bound for a partial wave up to a given distance, for a range of wave numbers. -/
lemma exists_radial_bound (l : ℕ) (K : ℝ) {b : ℝ} (hb : L.core ≤ b) : ∃ B, 0 ≤ B ∧
    ∀ k, |k| ≤ K → ∀ r ∈ Icc L.core b, |L.radial l k r| ≤ B := by
  rcases le_or_gt 0 K with hK | hK
  swap
  · exact ⟨0, le_rfl, fun k hk => absurd (hk.trans_lt hK) (not_lt.2 (abs_nonneg k))⟩
  set d := 2 * l + 2 with hd
  have hf := (L.cut L.core le_rfl).continuous_regStart d
  have h0 : BoundedBy (L.coeff 0) (L.bound + K ^ 2) := coeff_mono (by simpa using hK)
  have c0 := continuous_regWave (d := d) h0 hf L.core_nonneg
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := L.core) (b := b)).exists_bound_of_continuousOn c0.continuousOn
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN b (right_mem_Icc.2 hb))
  have hM := h0.nonneg
  have hbc : 0 ≤ b - L.core := sub_nonneg.2 hb
  have hb0 := L.core_nonneg.trans hb
  obtain ⟨E, hE⟩ : ∃ E, E = (b - L.core) ^ 2 * (K ^ 2 * N) *
      Real.exp ((b - L.core) * (L.bound + K ^ 2) * (b - L.core)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨b ^ (l + 1) * (E + N), by positivity, fun k hk r hr => ?_⟩
  have hη : ∀ s, |L.coeff k s - L.coeff 0 s| ≤ K ^ 2 := fun s => (coeff_sub k 0 s).trans (by
    have := sq_le_sq' (abs_le.1 hk).1 (abs_le.1 hk).2
    rw [zero_pow two_ne_zero, sub_zero, abs_of_nonneg (sq_nonneg k)]
    exact this)
  have h1 := abs_sub_le_of_regular (d := d) (coeff_mono hk) h0 hη
    (continuous_regWave (coeff_mono hk) hf L.core_nonneg) c0 L.core_nonneg
    (fun r _ => regWave_eq (coeff_mono hk) hf L.core_nonneg r)
    (fun r _ => regWave_eq h0 hf L.core_nonneg r) hN hr
  have h2 := hN r hr
  have hr0 := L.core_nonneg.trans hr.1
  have h3 : |L.regular d k r| ≤ E + N := by
    have h4 : |regWave d (L.coeff k) L.core ((L.cut L.core le_rfl).regStart d) r -
        regWave d (L.coeff 0) L.core ((L.cut L.core le_rfl).regStart d) r| ≤ E := by
      refine h1.trans ?_
      rw [hE]
      gcongr
      exact hr.2
    have h5 := abs_sub_abs_le_abs_sub (regWave d (L.coeff k) L.core ((L.cut L.core le_rfl).regStart d) r)
      (regWave d (L.coeff 0) L.core ((L.cut L.core le_rfl).regStart d) r)
    rw [Real.norm_eq_abs] at h2
    change |regWave d (L.coeff k) L.core ((L.cut L.core le_rfl).regStart d) r| ≤ _
    linarith
  rw [radial, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ (l + 1))]
  gcongr
  exact hr.2

lemma continuousOn_factors_energy (l : ℕ) {r : ℝ} (hr : L.core < r) :
    ContinuousOn (fun k => L.sineFactor l k r) (Ioi 0) ∧
      ContinuousOn (fun k => L.cosineFactor l k r) (Ioi 0) := by
  have hr0 := L.core_nonneg.trans_lt hr
  obtain ⟨c1, c2⟩ := continuous_radial_energy (L := L) l hr.le
  have hm : ∀ k : ℝ, 0 < k → k * r ≠ 0 := fun k hk => (mul_pos hk hr0).ne'
  have cS : ContinuousOn (fun k : ℝ => freeS l (k * r)) (Ioi 0) := fun k hk =>
    (ContinuousAt.comp (f := fun k : ℝ => k * r) (hasDerivAt_freeS l (hm k hk)).continuousAt
      (by fun_prop)).continuousWithinAt
  have cC : ContinuousOn (fun k : ℝ => freeC l (k * r)) (Ioi 0) := fun k hk =>
    (ContinuousAt.comp (f := fun k : ℝ => k * r) (hasDerivAt_freeC l (hm k hk)).continuousAt
      (by fun_prop)).continuousWithinAt
  have cS' : ContinuousOn (fun k : ℝ => freeS' l (k * r)) (Ioi 0) := fun k hk =>
    (ContinuousAt.comp (f := fun k : ℝ => k * r) (hasDerivAt_freeS' l (hm k hk)).continuousAt
      (by fun_prop)).continuousWithinAt
  have cC' : ContinuousOn (fun k : ℝ => freeC' l (k * r)) (Ioi 0) := fun k hk =>
    (ContinuousAt.comp (f := fun k : ℝ => k * r) (hasDerivAt_freeC' l (hm k hk)).continuousAt
      (by fun_prop)).continuousWithinAt
  have ci : ContinuousOn (fun k : ℝ => k) (Ioi 0) := continuousOn_id
  exact ⟨((c2.continuousOn.mul cC).sub (c1.continuousOn.mul (ci.mul cC'))).div ci fun k hk => ne_of_gt hk,
    (((c2.continuousOn.mul cS).sub (c1.continuousOn.mul (ci.mul cS'))).div ci fun k hk => ne_of_gt hk).neg⟩

/-! ## B. The amplitudes depend continuously on the wave number -/

variable {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁)
include hR hD hk₁

/-- The factors approach their limits at the same rate for a range of wave numbers. -/
lemma exists_far_bound (l : ℕ) (hk₂ : k₁ ≤ k₂) : ∃ a₀ K, R ≤ a₀ ∧ 1 ≤ a₀ ∧ 0 ≤ K ∧ ∀ k ∈ Icc k₁ k₂, ∀ a, a₀ ≤ a →
    |L.farSin l k - L.sineFactor l k a| + |L.farCos l k - L.cosineFactor l k a| ≤ K / a ∧
      |L.sineFactor l k a| + |L.cosineFactor l k a| ≤ K ∧ (∀ x, k₁ * a₀ ≤ x → |freeS l x| ≤ 2 ∧ |freeC l x| ≤ 2) := by
  have hD0 : 0 ≤ D := TailWave.tail_const_nonneg (L.core_nonneg.trans_lt hR) hD
  obtain ⟨x₀, hx₀, hb⟩ := exists_free_bound l
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = max (max R 1) (max (x₀ / k₁) (2 * (8 * D / k₁))) := ⟨_, rfl⟩
  have e1 : R ≤ a₀ := by rw [ha₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have e2 : 1 ≤ a₀ := by rw [ha₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have e3 : x₀ / k₁ ≤ a₀ := by rw [ha₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have e4 : 2 * (8 * D / k₁) ≤ a₀ := by rw [ha₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hca : L.core < a₀ := hR.trans_le e1
  -- the size at the start, for all wave numbers at once
  obtain ⟨c1, c2⟩ := continuousOn_factors_energy (L := L) l hca
  have hsub : Icc k₁ k₂ ⊆ Ioi 0 := fun k hk => hk₁.trans_le hk.1
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := k₁) (b := k₂)).exists_bound_of_continuousOn
    ((c1.abs.add c2.abs).mono hsub)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG k₁ (left_mem_Icc.2 hk₂))
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * (8 * D / k₁) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨a₀, (C + 1) * ((C + 1) * G), e1, e2, by positivity, fun k hk a ha => ?_⟩
  have hk0 := hsub hk
  have hk0' : 0 < k := hk0
  have hch : ∀ a b, a₀ ≤ a → a ≤ b →
      |L.sineFactor l k b - L.sineFactor l k a| + |L.cosineFactor l k b - L.cosineFactor l k a| ≤
        C / a * (|L.sineFactor l k a| + |L.cosineFactor l k a|) := fun a b ha hab => by
    refine (factor_change hR hD hk0' l hb e1 e2 ?_ ?_ ha hab).trans ?_
    · refine le_trans ?_ e3
      gcongr; exact hk.1
    · refine le_trans ?_ e4
      gcongr; exact hk.1
    · have : 0 < a := by linarith
      rw [hC]
      gcongr; exact hk.1
  have hGk : |L.sineFactor l k a₀| + |L.cosineFactor l k a₀| ≤ G := (le_abs_self _).trans (hG k hk)
  have ha0 : 0 < a := by linarith
  have hsize : |L.sineFactor l k a| + |L.cosineFactor l k a| ≤ (C + 1) * G := by
    have h1 := hch a₀ a le_rfl ha
    have h2 := abs_sub_abs_le_abs_sub (L.sineFactor l k a) (L.sineFactor l k a₀)
    have h3 := abs_sub_abs_le_abs_sub (L.cosineFactor l k a) (L.cosineFactor l k a₀)
    have h4 : C / a₀ * (|L.sineFactor l k a₀| + |L.cosineFactor l k a₀|) ≤ C * G := by
      have : C / a₀ ≤ C := div_le_self hC0 e2
      gcongr
    linarith
  have hCG : 0 ≤ (C + 1) * G := by positivity
  refine ⟨?_, hsize.trans (le_mul_of_one_le_left hCG (by linarith)), fun x hx => hb x ?_⟩
  · obtain ⟨tA, tB, -⟩ := tendsto_factors hR hD hk0' l
    have hl := ((tA.sub_const (L.sineFactor l k a)).abs).add ((tB.sub_const (L.cosineFactor l k a)).abs)
    refine le_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop a] with b hab
    refine (hch a b ha hab).trans ?_
    calc C / a * (|L.sineFactor l k a| + |L.cosineFactor l k a|) ≤ (C + 1) / a * ((C + 1) * G) := by
          gcongr; linarith
      _ = _ := by ring
  · rw [div_le_iff₀ hk₁] at e3
    linarith

omit hk₁ in
/-- The limits of the two factors are continuous functions of the wave number. -/
theorem continuousOn_far (l : ℕ) : ContinuousOn (L.farSin l) (Ioi 0) ∧ ContinuousOn (L.farCos l) (Ioi 0) := by
  have key : ∀ k₀ : ℝ, 0 < k₀ → ContinuousAt (L.farSin l) k₀ ∧ ContinuousAt (L.farCos l) k₀ := fun k₀ hk₀ => by
    have h1 : 0 < k₀ / 2 := by linarith
    have h2 : k₀ / 2 ≤ 2 * k₀ := by linarith
    obtain ⟨a₀, K, e1, e2, hK, h⟩ := exists_far_bound hR hD h1 l h2
    have hsub : Icc (k₀ / 2) (2 * k₀) ⊆ Ioi 0 := fun k hk => h1.trans_le hk.1
    have hn : Icc (k₀ / 2) (2 * k₀) ∈ 𝓝 k₀ := Icc_mem_nhds (by linarith) (by linarith)
    have hlim : Tendsto (fun a : ℝ => K / a) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    constructor
    · refine ContinuousOn.continuousAt (TendstoUniformlyOn.continuousOn (F := fun a k => L.sineFactor l k a)
        (p := atTop) ?_ (Eventually.frequently ?_)) hn
      · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
        filter_upwards [hlim.eventually_lt_const hε, eventually_ge_atTop a₀] with a h3 h4 k hk
        rw [Real.dist_eq]
        exact ((le_add_of_nonneg_right (abs_nonneg _)).trans (h k hk a h4).1).trans_lt h3
      · filter_upwards [eventually_gt_atTop L.core] with a ha
        exact (continuousOn_factors_energy l ha).1.mono hsub
    · refine ContinuousOn.continuousAt (TendstoUniformlyOn.continuousOn (F := fun a k => L.cosineFactor l k a)
        (p := atTop) ?_ (Eventually.frequently ?_)) hn
      · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
        filter_upwards [hlim.eventually_lt_const hε, eventually_ge_atTop a₀] with a h3 h4 k hk
        rw [Real.dist_eq]
        exact ((le_add_of_nonneg_left (abs_nonneg _)).trans (h k hk a h4).1).trans_lt h3
      · filter_upwards [eventually_gt_atTop L.core] with a ha
        exact (continuousOn_factors_energy l ha).2.mono hsub
  exact ⟨fun k hk => (key k hk).1.continuousWithinAt, fun k hk => (key k hk).2.continuousWithinAt⟩

omit hk₁ in
lemma continuousOn_farFactor (l : ℕ) : ContinuousOn (L.farFactor l) (Ioi 0) := by
  obtain ⟨h1, h2⟩ := continuousOn_far hR hD l
  exact (Complex.continuous_ofReal.comp_continuousOn h1).sub
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h2))

omit hk₁ in
/-- **The amplitude of each partial wave is a continuous function of the energy.** -/
theorem continuousOn_partialAmplitude (l : ℕ) : ContinuousOn (L.partialAmplitude l) (Ioi 0) := by
  obtain ⟨-, h2⟩ := continuousOn_far hR hD l
  exact (Complex.continuous_ofReal.comp_continuousOn (h2.div continuousOn_id fun k hk => ne_of_gt hk)).div
    (continuousOn_farFactor hR hD l) fun k hk => farFactor_ne_zero hR hD hk l

omit hk₁ in
lemma continuousOn_scatteredPart_energy (l : ℕ) {r : ℝ} (hr : L.core < r) :
    ContinuousOn (fun k => L.scatteredPart l k r) (Ioi 0) := by
  have hr0 := L.core_nonneg.trans_lt hr
  have cS : ContinuousOn (fun k : ℝ => freeS l (k * r)) (Ioi 0) := fun k hk =>
    (ContinuousAt.comp (f := fun k : ℝ => k * r) (hasDerivAt_freeS l (mul_pos hk hr0).ne').continuousAt
      (by fun_prop)).continuousWithinAt
  have c1 := (continuous_radial_energy (L := L) l hr.le).1
  have cE : Continuous fun k : ℝ => Complex.I ^ l * Complex.exp (-(Complex.I * (k * r : ℝ))) := by fun_prop
  refine (cE.continuousOn.mul (((Complex.continuous_ofReal.comp c1).continuousOn.div
    (continuousOn_farFactor hR hD l) fun k hk => farFactor_ne_zero hR hD hk l).sub
      (Complex.continuous_ofReal.comp_continuousOn cS))).div Complex.continuous_ofReal.continuousOn fun k hk => ?_
  exact Complex.ofReal_ne_zero.2 (ne_of_gt hk)

end LongTail

end PhyslibColdAtoms.Scattering
