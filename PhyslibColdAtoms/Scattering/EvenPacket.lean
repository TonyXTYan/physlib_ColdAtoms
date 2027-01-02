/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.AngularMomentum

/-!
# A packet of finite width scattered by a hard sphere

## Overview

A radial incoming packet has only the s-wave. For a hard sphere of radius `R` the outgoing
amplitude at wave number `k` is the incident one times `exp(-2ikR)`. The variation in this
phase across a packet matters. For an explicit packet of positive weight we prove that no
single complex multiple of the incoming packet can reproduce the outgoing one in L².

## Key results

* `LongTail.outMomenta_even` gives equal outgoing amplitudes at opposite momenta for every
  even incident beam.
* `LongTail.outMomenta_radial` computes the outgoing amplitude from the s-wave.
* `hardSphere_outMomenta_radial` evaluates this multiplier for a hard sphere.
* `shellBeam_isPacket` and `shellBeam_weight_lower` give a packet supported away from zero
  with squared L² norm at least `1/64`.
* `shellBeam_rayBounds` and `shellBeam_out_rayBounds` bound the amplitude and its first two
  radial derivatives by 400 before the collision and 484 afterwards.
* `shellBeam_no_constant_phase` and `shellBeam_scattered_pos` show that the collision
  changes this packet in L².

## Hypotheses

The s-wave projection uses a central potential bounded outside its core with a tail bounded
by `D/r⁶` at large radii. The example has a hard core of radius one, zero potential beyond
it, and a radial beam supported in `1/8 ≤ |K| ≤ 3/8`, inside the band used for the
settling estimate. Its unnormalised amplitude is twice continuously differentiable.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology

/-- Inversion preserves an even beam through a collision with a central potential. -/
theorem LongTail.outMomenta_even (L : LongTail) {θ : Space3 → ℂ}
    (he : ∀ K, θ (-K) = θ K) (K : Space3) :
    L.outMomenta θ (-K) = L.outMomenta θ K := by
  have h := L.outMomenta_turn (LinearIsometryEquiv.neg ℝ) θ K
  change L.outMomenta (fun K => θ (-K)) K = L.outMomenta θ (-K) at h
  rwa [funext he, eq_comm] at h

/-- For a radial beam only the s-wave contributes to the scattered part. -/
theorem LongTail.outMomenta_radial {L : LongTail} {D R k : ℝ} (hR : L.core < R)
    (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) {θ : Space3 → ℂ}
    (hrad : ∀ K K', ‖K‖ = ‖K'‖ → θ K = θ K') (hk : 0 < k) (n : Direction) :
    L.outMomenta θ (k • (n : Space3)) =
      (1 + 2 * Complex.I * k * L.amplitude k) * θ (k • (n : Space3)) := by
  have hi := integral_waveSum_mul_legendre (summable_partialAmplitude hR hD hk) 0 n n
  simp only [legendre_zero, Complex.ofReal_one, mul_one, partialAmplitude_zero hR hD hk] at hi
  have h : (fun e : Direction => θ (k • (e : Space3)) * L.fullAmplitude k e n) =
      fun e : Direction => θ (k • (n : Space3)) * waveSum (fun l => L.partialAmplitude l k) n e := by
    funext e
    rw [hrad (k • (e : Space3)) (k • (n : Space3)) (by rw [norm_ray hk, norm_ray hk]),
      waveSum_symm _ n e]
    rfl
  rw [outMomenta, scatteredMomenta_smul θ n hk, h, integral_const_mul, hi]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- The exact hard sphere multiplier of any radial packet at positive wave number. -/
theorem hardSphere_outMomenta_radial {R k : ℝ} (hR : 0 ≤ R) {θ : Space3 → ℂ}
    (hrad : ∀ K K', ‖K‖ = ‖K'‖ → θ K = θ K') (hk : 0 < k) (n : Direction) :
    (LongTail.ofShortRange (hardSphere R hR)).outMomenta θ (k • (n : Space3)) =
      Complex.exp (-(2 * (k * R : ℝ) * Complex.I)) * θ (k • (n : Space3)) := by
  let S := hardSphere R hR
  let L := LongTail.ofShortRange S
  rw [LongTail.outMomenta_radial S.core_lt_ofShortRange S.tail_ofShortRange hrad hk n]
  congr 1
  have hs : L.outerSin k = Real.cos (k * R) := by
    simp [L, S, LongTail.outerSin, LongTail.ofShortRange]
  have hc : L.outerCos k = -(Real.sin (k * R) / k) := by
    simp [L, S, LongTail.outerCos, LongTail.ofShortRange, sinOver_eq hk.ne']
  have h₀ : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hj : L.jost k = Complex.exp ((k * R : ℝ) * Complex.I) := by
    rw [LongTail.jost, hs, hc, Complex.exp_mul_I, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_sin, Complex.ofReal_cos]
    field_simp
    ring
  change 1 + 2 * Complex.I * k * L.amplitude k = _
  rw [LongTail.amplitude, hc, Complex.ofReal_neg, Complex.ofReal_div, hj,
    show -(2 * (k * R : ℝ) * Complex.I) =
      -((k * R : ℝ) * Complex.I) - (k * R : ℝ) * Complex.I by ring, Complex.exp_sub]
  have hne := Complex.exp_ne_zero ((k * R : ℝ) * Complex.I)
  field_simp
  rw [mul_comm Complex.I ((k * R : ℝ) : ℂ), ← neg_mul ((k * R : ℝ) : ℂ),
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.sin_neg, Complex.cos_neg,
    Complex.ofReal_sin]
  ring

/-! ## A packet of finite width -/

/-- The positive part raised to an integer power at least two is differentiable
even at zero, where both one-sided derivatives vanish. -/
private lemma hasDerivAt_clipped_pow {m : ℕ} (hm : 1 < m) (x : ℝ) :
    HasDerivAt (fun y : ℝ => max 0 y ^ m) (m * max 0 x ^ (m - 1)) x := by
  have hm₁ : m - 1 ≠ 0 := by omega
  have hm₀ : m ≠ 0 := by omega
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_left h.le, zero_pow hm₁, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy), zero_pow hm₀]
  · rw [max_self, zero_pow hm₁, mul_zero]
    have hl : HasDerivWithinAt (fun y : ℝ => max 0 y ^ m) 0 (Iic 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ (by simp [hm₀])
      intro y hy
      rw [max_eq_left (show y ≤ 0 from hy), zero_pow hm₀]
    have hr : HasDerivWithinAt (fun y : ℝ => max 0 y ^ m) 0 (Ici 0) 0 := by
      have h := hasDerivAt_pow m (0 : ℝ)
      rw [zero_pow hm₁, mul_zero] at h
      exact h.hasDerivWithinAt.congr (fun y hy => by rw [max_eq_right (show 0 ≤ y from hy)]) (by simp)
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [max_eq_right h.le]
    refine (hasDerivAt_pow m x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy)]

private noncomputable def window (r : ℝ) := max 0 (1 - (8 * r - 2) ^ 2)

private noncomputable def profile (r : ℝ) : ℂ := (window r ^ 3 : ℝ)

/-- On the interior of the shell, write `x = 8r - 2` and `p = 1 - x²`. The first and second
derivatives of the profile are `-48xp²` and `384p(4 - 5p)`. Both vanish at either edge. -/
private lemma profile_bounds (k : ℝ) : SlopesLe profile k 1 20 := by
  let f : ℝ → ℝ := fun r => window r ^ 3
  let g : ℝ → ℝ := fun r => -48 * (8 * r - 2) * window r ^ 2
  let h : ℝ → ℝ := fun r => 384 * window r * (4 - 5 * window r)
  have d (r : ℝ) : HasDerivAt (fun x : ℝ => 8 * x - 2) 8 r := by
    simpa using (((hasDerivAt_id' r).const_mul 8).sub_const 2)
  have dp (r : ℝ) (m : ℕ) (hm : 1 < m) : HasDerivAt (fun x => window x ^ m)
      (m * window r ^ (m - 1) * (-16 * (8 * r - 2))) r := by
    refine ((hasDerivAt_clipped_pow hm _).comp r (((d r).fun_pow 2).const_sub 1)).congr_deriv ?_
    unfold window
    push_cast
    ring
  have d₁ (r : ℝ) : HasDerivAt f (g r) r := by
    refine (dp r 3 (by decide)).congr_deriv ?_
    unfold g
    norm_num
    ring
  have d₂ (r : ℝ) : HasDerivAt g (h r) r := by
    refine (((d r).const_mul (-48)).fun_mul (dp r 2 (by decide))).congr_deriv ?_
    unfold h window
    rcases le_total 0 (1 - (8 * r - 2) ^ 2) with hr | hr
    · rw [max_eq_right hr]
      norm_num
      ring
    · rw [max_eq_left hr]
      norm_num
  have hsm : ContDiffAt ℝ 2 f k :=
    contDiffAt_two isOpen_univ (mem_univ k) (fun r _ => d₁ r) (fun r _ => d₂ r)
      (show Continuous h by unfold h window; fun_prop).continuousOn
  have p₀ : 0 ≤ window k := le_max_left _ _
  have p₁ : window k ≤ 1 := max_le zero_le_one (sub_le_self _ (sq_nonneg _))
  have hb : SlopesLe f k 1 20 := by
    refine SlopesLe.of_hasDerivAt hsm (Eventually.of_forall d₁) (d₂ k) ?_ ?_ ?_
    · rw [Real.norm_of_nonneg (show 0 ≤ f k from by unfold f; positivity)]
      exact pow_le_one₀ p₀ p₁
    · unfold g
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 48),
        abs_of_nonneg (sq_nonneg (window k)), one_mul]
      by_cases hp : 1 - (8 * k - 2) ^ 2 ≤ 0
      · simp [window, max_eq_left hp]
      have he : (8 * k - 2) ^ 2 + window k = 1 := by rw [window, max_eq_right (not_le.mp hp).le]; ring
      have hx := sq_abs (8 * k - 2)
      rcases le_or_gt (window k) (5 / 6) with ha | ha
      · have ht : 2 * |8 * k - 2| * window k ≤ 1 := by
          nlinarith [sq_nonneg (|8 * k - 2| - window k)]
        nlinarith [mul_le_mul_of_nonneg_right ht p₀]
      · have ht : |8 * k - 2| ≤ 5 / 12 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ p₀ p₁ (n := 2)) (abs_nonneg (8 * k - 2))]
    · unfold h
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (5 * window k - 2)]
  have hb2 := hb.clm Complex.ofRealCLM (C := 1) zero_le_one
    (fun x => by simp)
  rw [one_mul] at hb2
  exact hb2

/-- A twice continuously differentiable radial beam centred at `|K| = 1/4`. Its value is
`(max 0 (1 - (8|K| - 2)²))³`. -/
noncomputable def shellBeam (K : Space3) : ℂ := profile ‖K‖

/-- Opposite momenta have equal incident amplitudes. -/
theorem shellBeam_even (K : Space3) : shellBeam (-K) = shellBeam K := by
  rw [shellBeam, shellBeam, norm_neg]

private lemma shellBeam_zero {K : Space3} (h : ‖K‖ ≤ 1 / 8 ∨ 3 / 8 ≤ ‖K‖) : shellBeam K = 0 := by
  have h₀ : 1 - (8 * ‖K‖ - 2) ^ 2 ≤ 0 := by rcases h with h | h <;> nlinarith
  simp [shellBeam, profile, window, max_eq_left h₀]

/-- The amplitude has two continuous derivatives, including at the origin and the
edges of its support. -/
theorem shellBeam_smooth : ContDiff ℝ 2 shellBeam := by
  refine contDiff_iff_contDiffAt.mpr fun K => ?_
  by_cases hk : K = 0
  · subst K
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Space3) (by norm_num : (0 : ℝ) < 1 / 8)] with x hx
    exact shellBeam_zero (Or.inl (mem_ball_zero_iff.mp hx).le)
  exact (profile_bounds ‖K‖).smooth.comp K (contDiffAt_id.norm ℝ hk)

/-- The incident beam lies inside the band from one eighth to one half. -/
theorem shellBeam_isPacket : IsPacket (1 / 8) (1 / 2) shellBeam := by
  refine ⟨by norm_num, by norm_num, shellBeam_smooth.continuous, fun K hK => ?_⟩
  change ¬ (1 / 8 ≤ ‖K‖ ∧ ‖K‖ ≤ 1 / 2) at hK
  apply shellBeam_zero
  rcases not_and_or.mp hK with h | h
  · exact Or.inl (not_le.mp h).le
  · right; linarith

private lemma shellBeam_radial (K K' : Space3) (h : ‖K‖ = ‖K'‖) : shellBeam K = shellBeam K' := by
  rw [shellBeam, shellBeam, h]

/-- The first two radial derivatives of the incident amplitude are bounded by 20 and 400. -/
theorem shellBeam_rayBounds : RayBounds 400 shellBeam := by
  refine rayBounds_of_pos shellBeam_isPacket fun n k hk => ?_
  obtain ⟨hs, h₀, h₁, h₂⟩ := profile_bounds k
  have hb : SlopesLe profile k 400 1 :=
    ⟨hs, h₀.trans (by norm_num), h₁.trans (by norm_num), h₂.trans (by norm_num)⟩
  refine hb.congr ?_
  filter_upwards [Ioi_mem_nhds hk] with r hr
  rw [shellBeam, LongTail.norm_ray hr]

private noncomputable def phaseFactor (r : ℝ) := Complex.exp (-(2 * Complex.I) * r)

private lemma phaseFactor_bounds (k : ℝ) : SlopesLe phaseFactor k 1 2 := by
  let a := -(2 * Complex.I)
  have ha : ‖a‖ = 2 := by simp [a]
  have hf : ‖phaseFactor k‖ = 1 := by simp [phaseFactor, Complex.norm_exp]
  have d (r : ℝ) : HasDerivAt phaseFactor (phaseFactor r * a) r := by
    exact ((hasDerivAt_id' r).ofReal_comp.const_mul a).cexp.congr_deriv (by simp [phaseFactor, a])
  have hs : ContDiffAt ℝ 2 phaseFactor k :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.contDiffAt
  refine SlopesLe.of_hasDerivAt hs (Eventually.of_forall d) ((d k).mul_const a) hf.le ?_ ?_
  · rw [norm_mul, hf, ha]
  · rw [norm_mul, norm_mul, hf, ha]
    norm_num

/-- For the outgoing packet the hard sphere phase increases the bounds on the first two
radial derivatives to 22 and `4 + 2·2·20 + 400 = 484`. -/
theorem shellBeam_out_rayBounds :
    RayBounds 484 ((LongTail.ofShortRange (hardSphere 1 (by norm_num))).outMomenta shellBeam) := by
  let S := hardSphere 1 (by norm_num)
  have h := LongTail.isPacket_outMomenta S.core_lt_ofShortRange S.tail_ofShortRange shellBeam_isPacket
  refine rayBounds_of_pos h fun n k hk => ?_
  obtain ⟨hs, h₀, h₁, h₂⟩ := phaseFactor_bounds k
  obtain ⟨gs, g₀, g₁, g₂⟩ := profile_bounds k
  obtain ⟨d, d'⟩ := SlopesLe.bilin_formula (ContinuousLinearMap.mul ℝ ℂ) hs gs
  have hm : SlopesLe (fun r => phaseFactor r * profile r) k 484 1 := by
    refine ⟨hs.mul gs, ?_, ?_, ?_⟩
    · rw [norm_mul]
      exact (mul_le_mul h₀ g₀ (norm_nonneg _) zero_le_one).trans (by norm_num)
    · refine (congrArg norm d).le.trans ((norm_add_le _ _).trans ?_)
      simp only [ContinuousLinearMap.mul_apply', norm_mul]
      refine le_trans (b := 1 * 2 * 1 + 1 * (1 * 20)) ?_ (by norm_num)
      gcongr
    · refine (congrArg norm d').le.trans ((norm_add_le _ _).trans
        ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_))
      simp only [ContinuousLinearMap.mul_apply', norm_mul]
      refine le_trans (b := 1 * 2 ^ 2 * 1 + 1 * 2 * (1 * 20) +
        (1 * 2 * (1 * 20) + 1 * (1 * 20 ^ 2))) ?_ (by norm_num)
      gcongr
  refine hm.congr ?_
  filter_upwards [Ioi_mem_nhds hk] with r hr
  rw [hardSphere_outMomenta_radial (R := 1) (by norm_num) shellBeam_radial hr n, shellBeam,
    LongTail.norm_ray hr, phaseFactor, mul_one]
  congr 2
  ring

/-- The annulus from `3/16` to `5/16` alone gives this lower bound. On it the amplitude
is at least `(3/4)³`. -/
theorem shellBeam_weight_lower : (1 / 64 : ℝ) ≤ ∫ K, ‖shellBeam K‖ ^ 2 := by
  let A := Metric.ball (0 : Space3) (5 / 16) \ Metric.ball 0 (3 / 16)
  have hA : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hf : volume A ≠ ⊤ := (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top).ne
  have hi := shellBeam_isPacket.integrable_norm_sq
  have hbound (K : Space3) (hK : K ∈ A) : ((3 / 4 : ℝ) ^ 3) ^ 2 ≤ ‖shellBeam K‖ ^ 2 := by
    have hhi := mem_ball_zero_iff.mp hK.1
    have hlo := not_lt.mp (mt mem_ball_zero_iff.mpr hK.2)
    have hp : 3 / 4 ≤ window ‖K‖ := le_max_of_le_right (by nlinarith)
    rw [shellBeam, profile, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
  refine le_trans ?_ ((setIntegral_mono_on (integrableOn_const hf) hi.integrableOn hA hbound).trans
    (setIntegral_le_integral hi (ae_of_all _ fun K => sq_nonneg _)))
  rw [setIntegral_const, smul_eq_mul]
  unfold A
  rw [measureReal_sdiff (Metric.ball_subset_ball (by norm_num)) measurableSet_ball measure_ball_lt_top.ne]
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  norm_num
  linarith [Real.pi_gt_three]

/-- The incident packet has positive L² weight. -/
theorem shellBeam_weight_pos : 0 < ∫ K, ‖shellBeam K‖ ^ 2 :=
  lt_of_lt_of_le (by norm_num) shellBeam_weight_lower

/-- Two radii inside the beam pick up distinct phases. By continuity, the
outgoing and incoming packets differ in L² even after an arbitrary constant rescaling. -/
theorem shellBeam_no_constant_phase (z : ℂ) :
    0 < ∫ K, ‖(LongTail.ofShortRange (hardSphere 1 (by norm_num))).outMomenta shellBeam K -
      z * shellBeam K‖ ^ 2 := by
  let S := hardSphere 1 (by norm_num)
  let L := LongTail.ofShortRange S
  obtain ⟨K, hK⟩ : ∃ K, L.outMomenta shellBeam K - z * shellBeam K ≠ 0 := by
    by_contra! h
    let n : Direction := ⟨EuclideanSpace.single 0 1, by simp⟩
    have he (k : ℝ) (hk : 0 < k) (hp : 0 < window k) :
        Real.sin (-(2 * k)) = z.im := by
      have e := sub_eq_zero.mp (h (k • (n : Space3)))
      rw [hardSphere_outMomenta_radial (R := 1) (by norm_num) shellBeam_radial hk n,
        shellBeam, LongTail.norm_ray hk] at e
      have heq := mul_right_cancel₀ (show profile k ≠ 0 by simp [profile, hp.ne']) e
      simpa [Complex.exp_im] using congrArg Complex.im heq
    have hsin := (he (1 / 4) (by norm_num) (by norm_num [window])).trans
      (he (3 / 16) (by norm_num) (by norm_num [window])).symm
    have hpt := Real.strictMonoOn_sin.injOn (x₁ := -(2 * (1 / 4)))
      (x₂ := -(2 * (3 / 16))) (by constructor <;> linarith [Real.pi_gt_three])
      (by constructor <;> linarith [Real.pi_gt_three]) hsin
    norm_num at hpt
  have hi := shellBeam_isPacket
  have ho := LongTail.isPacket_outMomenta S.core_lt_ofShortRange S.tail_ofShortRange hi
  have hz : IsPacket (1 / 8) (1 / 2) (fun K => z * shellBeam K) :=
    ⟨hi.pos, hi.le, continuous_const.mul hi.continuous,
      fun K hK => by rw [hi.range K hK, mul_zero]⟩
  have hd := ho.sub hz
  exact integral_pos_of_integrable_nonneg_ne_zero (x := K)
    (hd.continuous.norm.pow 2) hd.integrable_norm_sq (fun K => sq_nonneg _)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hK))

/-- The scattered part alone has strictly positive L² weight. -/
theorem shellBeam_scattered_pos :
    0 < ∫ K, ‖(LongTail.ofShortRange (hardSphere 1 (by norm_num))).scatteredMomenta shellBeam K‖ ^ 2 := by
  simpa [LongTail.outMomenta] using shellBeam_no_constant_phase 1

end PhyslibColdAtoms.Scattering
