/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HighAmplitude
import PhyslibColdAtoms.Scattering.SettlingRate

/-!
# The final momenta of a smooth beam are smooth

## Overview

The momenta after a collision are those of the beam plus the scattered atoms, a sum over all partial waves of the amplitude `f_l`
times what the beam holds of the angular momentum `l`. If the beam has two bounded slopes along each ray from the origin, every
term has them. The bounds of `HighAmplitude` make the sum converge with its slopes. So the final momenta are as smooth as the beam,
which `SettlingRate` asks for: how fast a collision settles then follows from the beam alone.

## Key results

* `LongTail.exists_amplitude_slopes` : the bounds of `f_l`, `f_l'` and `f_l''` for all `l` at once.
* `LongTail.exists_outMomenta_rayBounds` : **two bounded slopes of the beam give two bounded slopes of the final momenta**.
* `LongTail.exists_settling_rate_of_beam` : **how fast a collision settles, from the beam alone**.
* `LongTail.exists_settling_rate_of_beam_add` : the same for a beam that comes close to such a packet.

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on. The beam has wave numbers from `k₁ > 0` to `k₂` and two
bounded slopes along each ray. No slope across the rays is needed. The constants are shown to exist. They aren't worked out as numbers.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

/-! ## A. What the beam holds of an angular momentum -/

/-- The mean size of `P_l` over the directions falls like `1/√(2l+1)`. -/
lemma integral_abs_legendre_le (l : ℕ) (n : Direction) :
    ∫ e : Direction, |legendre l (inner ℝ (e : Space3) (n : Space3))| ∂solidAngle ≤ 4 * Real.pi / Real.sqrt (2 * l + 1) := by
  have hc : Continuous fun e : Direction => legendre l (inner ℝ (e : Space3) (n : Space3)) :=
    (continuous_legendre l).comp (continuous_inner_direction _)
  set r := Real.sqrt (2 * l + 1) with hr
  have h0 : (0 : ℝ) < 2 * l + 1 := by positivity
  have hr0 : 0 < r := Real.sqrt_pos.2 h0
  have hr2 : r ^ 2 = 2 * l + 1 := Real.sq_sqrt h0.le
  have h1 : ∀ e : Direction, |legendre l (inner ℝ (e : Space3) (n : Space3))| ≤
      r / 2 * legendre l (inner ℝ (e : Space3) (n : Space3)) ^ 2 + 1 / (2 * r) := fun e => by
    set x := legendre l (inner ℝ (e : Space3) (n : Space3))
    have h2 : 0 ≤ (r * |x| - 1) ^ 2 / (2 * r) := by positivity
    have h3 : (r * |x| - 1) ^ 2 / (2 * r) = r / 2 * x ^ 2 + 1 / (2 * r) - |x| := by
      rw [← sq_abs x]; field_simp; ring
    linarith
  have h2 := integral_legendre_mul_self l n n
  rw [real_inner_self_eq_norm_sq, norm_direction, one_pow, legendre_at_one, mul_one] at h2
  have h3 : ∫ e : Direction, legendre l (inner ℝ (e : Space3) (n : Space3)) ^ 2 ∂solidAngle = 4 * Real.pi / (2 * l + 1) := by
    rw [← h2]; simp only [sq]
  have i2 : Integrable (fun e : Direction => r / 2 * legendre l (inner ℝ (e : Space3) (n : Space3)) ^ 2) solidAngle :=
    integrable_direction (continuous_const.mul (hc.pow 2))
  refine (integral_mono (integrable_direction hc.abs) (i2.add (integrable_const (1 / (2 * r)))) h1).trans ?_
  have e : ∫ e : Direction, (r / 2 * legendre l (inner ℝ (e : Space3) (n : Space3)) ^ 2 + 1 / (2 * r)) ∂solidAngle = 4 * Real.pi / r := by
    rw [integral_add i2 (integrable_const _), integral_const_mul, integral_const, smul_eq_mul, solidAngle_univ, h3, ← hr2]
    field_simp
    ring
  exact e.le

/-- What the beam holds of the angular momentum `l`, in the direction `n` and at the wave number `k`. -/
noncomputable def beamPart (φ : Space3 → ℂ) (l : ℕ) (n : Direction) (k : ℝ) : ℂ :=
  ∫ e : Direction, φ (k • (e : Space3)) * (legendre l (inner ℝ (n : Space3) (e : Space3)) : ℝ) ∂solidAngle

section Beam

variable {φ : Space3 → ℂ} {M : ℝ} (hc : Continuous φ) (hφ : RayBounds M φ)
include hc hφ

/-- **Its two slopes in the wave number.** -/
lemma beamPart_slopes (l : ℕ) (n : Direction) (k : ℝ) : SlopesLe (beamPart φ l n) k (M * (4 * Real.pi / Real.sqrt (2 * l + 1))) 1 := by
  set P : Direction → ℂ := fun e => ((legendre l (inner ℝ (n : Space3) (e : Space3)) : ℝ) : ℂ) with hP
  have cP : Continuous P := Complex.continuous_ofReal.comp ((continuous_legendre l).comp (by fun_prop))
  have nP : ∫ e, ‖P e‖ ∂solidAngle ≤ 4 * Real.pi / Real.sqrt (2 * l + 1) := by
    refine le_trans (le_of_eq ?_) (integral_abs_legendre_le l n)
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    simp only [hP, Complex.norm_real, Real.norm_eq_abs, real_inner_comm]
  have iP : Integrable (fun e => ‖P e‖) solidAngle := integrable_direction cP.norm
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hφ.size 0)
  set f0 : ℝ → Direction → ℂ := fun k e => φ (k • (e : Space3)) with hf0
  set f1 : ℝ → Direction → ℂ := fun k e => deriv (fun r : ℝ => φ (r • (e : Space3))) k with hf1
  set f2 : ℝ → Direction → ℂ := fun k e => deriv (deriv fun r : ℝ => φ (r • (e : Space3))) k with hf2
  have d0 : ∀ k e, HasDerivAt (fun k => f0 k e) (f1 k e) k := fun k e => ((hφ.smooth e).differentiable (by simp) k).hasDerivAt
  have s1 : ∀ e : Direction, ContDiff ℝ 1 (deriv fun r : ℝ => φ (r • (e : Space3))) := fun e => (hφ.smooth e).deriv' (n := 1)
  have d1 : ∀ k e, HasDerivAt (fun k => f1 k e) (f2 k e) k := fun k e => ((s1 e).differentiable (by simp) k).hasDerivAt
  have c2 : ∀ e, Continuous fun k => f2 k e := fun e => (s1 e).continuous_deriv le_rfl
  have m0 : ∀ k, AEStronglyMeasurable (f0 k) solidAngle := fun k => (hc.comp (continuous_subtype_val.const_smul k)).aestronglyMeasurable
  -- slopes as limits of difference quotients
  have lim : ∀ {g g' : ℝ → Direction → ℂ}, (∀ k e, HasDerivAt (fun k => g k e) (g' k e) k) → (∀ k, AEStronglyMeasurable (g k) solidAngle) →
      ∀ k, AEStronglyMeasurable (g' k) solidAngle := fun {g g'} hg hm k => by
    have hseq : Tendsto (fun j : ℕ => k + 1 / ((j : ℝ) + 1)) atTop (𝓝 k) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add k
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (j : ℕ) e => (1 / ((j : ℝ) + 1))⁻¹ • (g (k + 1 / ((j : ℝ) + 1)) e - g k e))
      (fun j => ((hm (k + 1 / ((j : ℝ) + 1))).sub (hm k)).const_smul (1 / ((j : ℝ) + 1))⁻¹) (ae_of_all _ fun e => ?_)
    have h1 := (hasDerivAt_iff_tendsto_slope.1 (hg k e)).comp (tendsto_nhdsWithin_iff.2 ⟨hseq, Eventually.of_forall fun j => by
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      exact ne_of_gt (by linarith)⟩)
    refine h1.congr fun j => ?_
    rw [Function.comp, slope_def_module, add_sub_cancel_left]
  have m1 := lim d0 m0
  have m2 := lim d1 m1
  have b0 : ∀ k e, ‖f0 k e * P e‖ ≤ M * ‖P e‖ := fun k e => by rw [norm_mul]; gcongr; exact hφ.size _
  have b1 : ∀ k e, ‖f1 k e * P e‖ ≤ M * ‖P e‖ := fun k e => by rw [norm_mul]; gcongr; exact hφ.slope e k
  have b2 : ∀ k e, ‖f2 k e * P e‖ ≤ M * ‖P e‖ := fun k e => by rw [norm_mul]; gcongr; exact hφ.slope₂ e k
  have iM := iP.const_mul M
  have D0 : ∀ k, HasDerivAt (beamPart φ l n) (∫ e, f1 k e * P e ∂solidAngle) k := fun k =>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun k e => f0 k e * P e) (F' := fun k e => f1 k e * P e) (s := univ) univ_mem
      (Eventually.of_forall fun k => (m0 k).mul cP.aestronglyMeasurable) (iM.mono' ((m0 k).mul cP.aestronglyMeasurable) (ae_of_all _ (b0 k)))
      ((m1 k).mul cP.aestronglyMeasurable) (ae_of_all _ fun e k _ => b1 k e) iM (ae_of_all _ fun e k _ => (d0 k e).mul_const _)).2
  have D1 : ∀ k, HasDerivAt (fun k => ∫ e, f1 k e * P e ∂solidAngle) (∫ e, f2 k e * P e ∂solidAngle) k := fun k =>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun k e => f1 k e * P e) (F' := fun k e => f2 k e * P e) (s := univ) univ_mem
      (Eventually.of_forall fun k => (m1 k).mul cP.aestronglyMeasurable) (iM.mono' ((m1 k).mul cP.aestronglyMeasurable) (ae_of_all _ (b1 k)))
      ((m2 k).mul cP.aestronglyMeasurable) (ae_of_all _ fun e k _ => b2 k e) iM (ae_of_all _ fun e k _ => (d1 k e).mul_const _)).2
  have C2 : Continuous fun k => ∫ e, f2 k e * P e ∂solidAngle := continuous_of_dominated (fun k => (m2 k).mul cP.aestronglyMeasurable)
    (fun k => ae_of_all _ (b2 k)) iM (ae_of_all _ fun e => (c2 e).mul continuous_const)
  have sz : ∀ {g : Direction → ℂ}, (∀ e, ‖g e * P e‖ ≤ M * ‖P e‖) → ‖∫ e, g e * P e ∂solidAngle‖ ≤ M * (4 * Real.pi / Real.sqrt (2 * l + 1)) :=
    fun {g} hg => (norm_integral_le_of_norm_le iM (ae_of_all _ hg)).trans (by rw [integral_const_mul]; gcongr)
  refine SlopesLe.of_hasDerivAt (contDiffAt_two isOpen_univ (mem_univ k) (fun k _ => D0 k) (fun k _ => D1 k) C2.continuousOn)
    (Eventually.of_forall D0) (D1 k) (sz (b0 k)) ?_ ?_
  · rw [mul_one]; exact sz (b1 k)
  · rw [one_pow, mul_one]; exact sz (b2 k)

end Beam

lemma SlopesLe.comp_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {k b L : ℝ} (hf : SlopesLe f (-k) b L) :
    SlopesLe (fun r => f (-r)) k b L := by
  obtain ⟨h1, h2⟩ := eventually_hasDerivAt hf.smooth
  have hn : Tendsto (fun r : ℝ => -r) (𝓝 k) (𝓝 (-k)) := (continuous_neg).tendsto k
  have d1 : ∀ᶠ r in 𝓝 k, HasDerivAt (fun r => f (-r)) (-deriv f (-r)) r := by
    filter_upwards [hn.eventually h1] with r hr
    simpa [Function.comp_def] using HasDerivAt.scomp r hr (hasDerivAt_neg r)
  have d2 : HasDerivAt (fun r => -deriv f (-r)) (deriv (deriv f) (-k)) k := by
    exact (HasDerivAt.scomp k h2 (hasDerivAt_neg k)).neg.congr_deriv (by simp)
  exact SlopesLe.of_hasDerivAt (hf.smooth.comp k contDiffAt_id.neg) d1 d2 hf.size (by rw [norm_neg]; exact hf.slope) hf.slope₂

/-- A packet that is smooth along the rays outside the origin has two bounded slopes on all of each ray. -/
lemma rayBounds_of_pos {θ : Space3 → ℂ} {k₁ k₂ M : ℝ} (h : IsPacket k₁ k₂ θ)
    (hs : ∀ (n : Direction) k, 0 < k → SlopesLe (fun r : ℝ => θ (r • (n : Space3))) k M 1) : RayBounds M θ := by
  have hM : 0 ≤ M := (hs ⟨EuclideanSpace.single 0 1, by simp⟩ 1 one_pos).nonneg
  have all : ∀ (n : Direction) k, SlopesLe (fun r : ℝ => θ (r • (n : Space3))) k M 1 := fun n k => by
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have h1 := hs (-n) (-k) (by linarith)
      have e : (fun r : ℝ => θ (r • (n : Space3))) = fun r => (fun r : ℝ => θ (r • ((-n : Direction) : Space3))) (-r) := funext fun r => by
        change _ = θ (-r • -(n : Space3)); rw [neg_smul_neg]
      rw [e]
      exact h1.comp_neg
    · have ev : (fun r : ℝ => θ (r • (n : Space3))) =ᶠ[𝓝 k] fun _ => 0 := by
        rw [hk]
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 h.pos) h.pos] with r hr
        refine h.range _ fun hs => ?_
        have h2 : ‖r • (n : Space3)‖ ∈ Icc k₁ k₂ := hs
        rw [norm_smul, norm_direction, mul_one, Real.norm_eq_abs] at h2
        exact absurd (abs_lt.2 hr) (not_lt.2 h2.1)
      exact ((SlopesLe.const (0 : ℂ) k zero_le_one).mono zero_le_one (by simpa using hM)).congr ev
    · exact hs n k hk
  have dir : ∀ K : Space3, ∃ (n : Direction) (r : ℝ), K = r • (n : Space3) := fun K => by
    by_cases hK : K = 0
    · exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, 0, by rw [hK, zero_smul]⟩
    · refine ⟨⟨‖K‖⁻¹ • K, by simp [norm_smul, hK]⟩, ‖K‖, ?_⟩
      change K = ‖K‖ • ‖K‖⁻¹ • K
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hK), one_smul]
  exact ⟨fun n => contDiff_iff_contDiffAt.2 fun k => (all n k).smooth, fun K => by obtain ⟨n, r, rfl⟩ := dir K; exact (all n r).size,
    fun n r => by simpa using (all n r).slope, fun n r => by simpa using (all n r).slope₂⟩

/-! ## B. All partial amplitudes -/

/-- The slopes of a function with two continuous slopes are continuous. -/
lemma continuousAt_slopes {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {k : ℝ} (hf : ContDiffAt ℝ 2 f k) :
    ContinuousAt (deriv f) k ∧ ContinuousAt (deriv (deriv f)) k := by
  have h1 : ∀ {g : ℝ → F} {m n : WithTop ℕ∞}, ContDiffAt ℝ n g k → m + 1 ≤ n → ContDiffAt ℝ m (deriv g) k := fun {g m n} hg hmn => by
    have h2 : ContDiffAt ℝ m (fun k => fderiv ℝ g k 1) k := (hg.fderiv_right hmn).clm_apply contDiffAt_const
    have h3 : deriv g = fun k => fderiv ℝ g k 1 := funext fun k => fderiv_apply_one_eq_deriv.symm
    rwa [h3]
  have h4 : ContDiffAt ℝ 1 (deriv f) k := h1 hf (by norm_num)
  exact ⟨h4.continuousAt, (h1 (m := 0) h4 (by norm_num)).continuousAt⟩

namespace LongTail

variable {L : LongTail} {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
include hR hD

/-- **All partial amplitudes and their two slopes** are at most `C/(l+1)²`, for a range of wave numbers. -/
theorem exists_amplitude_slopes (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) : ∃ C, 0 ≤ C ∧ ∀ l : ℕ, ∀ k ∈ Icc k₁ k₂,
    SlopesLe (L.partialAmplitude l) k (C / ((l : ℝ) + 1) ^ 2) 1 := by
  obtain ⟨D', hD'⟩ := exists_tail_const hR hD
  obtain ⟨C, hC, hev⟩ := exists_high_slopes hD' hk₁ hk
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have one : ∀ l, ∃ B, 0 ≤ B ∧ ∀ k ∈ Icc k₁ k₂, SlopesLe (L.partialAmplitude l) k B 1 := fun l => by
    have hs : ∀ k ∈ Icc k₁ k₂, ContDiffAt ℝ 2 (L.partialAmplitude l) k := fun k hk => contDiffAt_partialAmplitude hR hD (hk₁.trans_le hk.1) l
    obtain ⟨B₀, h0⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := L.partialAmplitude l) fun k hk => (hs k hk).continuousAt.continuousWithinAt
    obtain ⟨B₁, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := deriv (L.partialAmplitude l)) fun k hk =>
      (continuousAt_slopes (hs k hk)).1.continuousWithinAt
    obtain ⟨B₂, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := deriv (deriv (L.partialAmplitude l))) fun k hk =>
      (continuousAt_slopes (hs k hk)).2.continuousWithinAt
    have hm : k₁ ∈ Icc k₁ k₂ := left_mem_Icc.2 hk
    have p0 := (norm_nonneg _).trans (h0 k₁ hm)
    have p1 := (norm_nonneg _).trans (h1 k₁ hm)
    have p2 := (norm_nonneg _).trans (h2 k₁ hm)
    refine ⟨B₀ + B₁ + B₂, by positivity, fun k hk => ⟨hs k hk, (h0 k hk).trans (by linarith), (h1 k hk).trans (by linarith), (h2 k hk).trans ?_⟩⟩
    rw [one_pow, mul_one]; linarith
  choose B hB0 hB using one
  have p : 0 ≤ ∑ l ∈ Finset.range N, B l * ((l : ℝ) + 1) ^ 2 := Finset.sum_nonneg fun l _ => mul_nonneg (hB0 l) (by positivity)
  refine ⟨C + ∑ l ∈ Finset.range N, B l * ((l : ℝ) + 1) ^ 2, by positivity, fun l k hk => ?_⟩
  rcases lt_or_ge l N with h | h
  · refine (hB l k hk).mono zero_le_one ?_
    rw [le_div_iff₀ (by positivity)]
    have h1 := Finset.single_le_sum (f := fun l : ℕ => B l * ((l : ℝ) + 1) ^ 2) (fun l _ => mul_nonneg (hB0 l) (by positivity)) (Finset.mem_range.2 h)
    linarith
  · refine (hN l h k hk).mono zero_le_one ?_
    gcongr
    linarith

/-! ## C. The final momenta -/

omit hR hD in
lemma summable_partWeights : Summable fun l : ℕ => Real.sqrt (2 * l + 1) / ((l : ℝ) + 1) ^ 2 := by
  have h1 : Summable fun l : ℕ => 2 * ((l + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) :=
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num : (-(3 / 2) : ℝ) < -1))).mul_left 2
  refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_) h1
  have h0 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have h2 : Real.sqrt (2 * l + 1) ≤ 2 * Real.sqrt ((l : ℝ) + 1) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt h0.le]
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    linarith
  have h3 : ((l + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) = Real.sqrt ((l : ℝ) + 1) / ((l : ℝ) + 1) ^ 2 := by
    push_cast
    rw [show (-(3 / 2) : ℝ) = 1 / 2 - (2 : ℕ) by norm_num, Real.rpow_sub h0, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [h3, ← mul_div_assoc]
  gcongr

/-- One term of the scattered momenta. -/
noncomputable def outTerm (L : LongTail) (φ : Space3 → ℂ) (n : Direction) (l : ℕ) (k : ℝ) : ℂ :=
  L.partialAmplitude l k * (((2 * l + 1 : ℝ) : ℂ) * beamPart φ l n k)

/-- The scattered momenta as the sum of their partial waves. -/
lemma scatteredMomenta_eq_tsum {φ : Space3 → ℂ} (hc : Continuous φ) {F : ℝ} (hF : ∀ K, ‖φ K‖ ≤ F) (n : Direction) {k : ℝ} (hk : 0 < k) :
    L.scatteredMomenta φ (k • (n : Space3)) = Complex.I * k / (2 * Real.pi) * ∑' l, L.outTerm φ n l k := by
  rw [scatteredMomenta_smul φ n hk]
  congr 1
  have F0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  have hs := summable_partialAmplitude hR hD hk
  have c1 : Continuous fun e : Direction => φ (k • (e : Space3)) := hc.comp (continuous_subtype_val.const_smul k)
  have c2 : ∀ l, Continuous fun e : Direction => L.waveOf k e l n := fun l => by
    have : Continuous fun e : Direction => legendre l (inner ℝ (n : Space3) (e : Space3)) := (continuous_legendre l).comp (by fun_prop)
    exact continuous_const.mul (Complex.continuous_ofReal.comp this)
  have b : ∀ l (e : Direction), ‖φ (k • (e : Space3)) * L.waveOf k e l n‖ ≤ F * ((2 * (l : ℝ) + 1) * ‖L.partialAmplitude l k‖) := fun l e => by
    rw [norm_mul, waveOf, norm_mul, norm_mul]
    have h1 : ‖((legendre l (inner ℝ (n : Space3) (e : Space3)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]
      refine abs_legendre_le_one l ((abs_real_inner_le_norm _ _).trans ?_)
      rw [norm_direction, norm_direction, one_mul]
    have h2 : ‖(2 * (l : ℂ) + 1)‖ = 2 * (l : ℝ) + 1 := by
      have : (2 * (l : ℂ) + 1) = ((2 * (l : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2]
    calc _ ≤ F * ((2 * (l : ℝ) + 1) * ‖L.partialAmplitude l k‖ * 1) := by gcongr; exact hF _
      _ = _ := by ring
  have e1 : ∀ e : Direction, φ (k • (e : Space3)) * L.fullAmplitude k e n = ∑' l, φ (k • (e : Space3)) * L.waveOf k e l n := fun e => by
    rw [fullAmplitude, tsum_mul_left]
  simp only [e1]
  have h3 := hasSum_integral_of_dominated_convergence (μ := solidAngle) (F := fun l (e : Direction) => φ (k • (e : Space3)) * L.waveOf k e l n)
    (f := fun e => ∑' l, φ (k • (e : Space3)) * L.waveOf k e l n) (fun l _ => F * ((2 * (l : ℝ) + 1) * ‖L.partialAmplitude l k‖))
    (fun l => (c1.mul (c2 l)).aestronglyMeasurable) (fun l => ae_of_all _ (b l)) (ae_of_all _ fun _ => hs.mul_left F) (integrable_const _)
    (ae_of_all _ fun e => (Summable.of_norm_bounded (hs.mul_left F) fun l => b l e).hasSum)
  rw [← h3.tsum_eq]
  refine tsum_congr fun l => ?_
  rw [outTerm, beamPart, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  simp only [waveOf]
  push_cast
  ring

/-- **The final momenta are as smooth as the beam**: two bounded slopes along each ray of the beam give two bounded slopes of the final
momenta, with a factor that depends only on the potential and the range of the wave numbers. -/
theorem exists_outMomenta_rayBounds (k₁ k₂ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {φ : Space3 → ℂ} {M : ℝ}, IsPacket k₁ k₂ φ → RayBounds M φ →
    RayBounds (C * M) (L.outMomenta φ) := by
  by_cases hr : 0 < k₁ ∧ k₁ ≤ k₂
  swap
  · exact ⟨0, le_rfl, fun h _ => absurd ⟨h.pos, h.le⟩ hr⟩
  obtain ⟨hk₁, hk⟩ := hr
  obtain ⟨C, C0, hC⟩ := exists_amplitude_slopes hR hD hk₁ hk
  have hk₂ : 0 < k₂ := hk₁.trans_le hk
  have hπ := Real.pi_pos
  set v : ℕ → ℝ := fun l => Real.sqrt (2 * l + 1) / ((l : ℝ) + 1) ^ 2 with hv
  have hvs : Summable v := summable_partWeights
  have v0 : ∀ l, 0 ≤ v l := fun l => by positivity
  have V0 : 0 ≤ ∑' l, v l := tsum_nonneg v0
  refine ⟨1 + 4 * ((k₂ + 1) * (16 * Real.pi * C * ∑' l, v l)), by positivity, fun {φ M} h hφ => ?_⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hφ.size 0)
  refine rayBounds_of_pos (isPacket_outMomenta hR hD h) fun n k hk0 => ?_
  have zero : ∀ k, 0 < k → k ∉ Icc k₁ k₂ → ∀ e : Direction, φ (k • (e : Space3)) = 0 := fun k hk hkn e => h.range _ fun hs => hkn (by
    have h2 : ‖k • (e : Space3)‖ ∈ Icc k₁ k₂ := hs
    rwa [norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hk.le] at h2)
  have hu : Summable fun l => 16 * Real.pi * C * M * v l := hvs.mul_left _
  -- every term
  have term : ∀ l k, 0 < k → SlopesLe (L.outTerm φ n l) k (16 * Real.pi * C * M * v l) 1 := fun l k hk => by
    by_cases hm : k ∈ Icc k₁ k₂
    · have s1 := (beamPart_slopes h.continuous hφ l n k).clm (ContinuousLinearMap.mul ℝ ℂ ((2 * l + 1 : ℝ) : ℂ)) (C := 2 * l + 1) (by positivity) fun x => by
        rw [ContinuousLinearMap.mul_apply', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine ((hC l k hm).mul zero_le_one s1).mono zero_le_one (le_of_eq ?_)
      have h0 : (0 : ℝ) < 2 * l + 1 := by positivity
      have h1 : (2 * (l : ℝ) + 1) = Real.sqrt (2 * l + 1) * Real.sqrt (2 * l + 1) := (Real.mul_self_sqrt h0.le).symm
      have h2 : 0 < Real.sqrt (2 * (l : ℝ) + 1) := Real.sqrt_pos.2 h0
      calc 4 * (C / ((l : ℝ) + 1) ^ 2 * ((2 * l + 1) * (M * (4 * Real.pi / Real.sqrt (2 * l + 1))))) =
            16 * Real.pi * C * M * ((2 * l + 1) / Real.sqrt (2 * l + 1) / ((l : ℝ) + 1) ^ 2) := by field_simp; ring
        _ = _ := by rw [hv]; congr 2; rw [div_eq_iff h2.ne']; exact h1
    · have ev : L.outTerm φ n l =ᶠ[𝓝 k] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm, Ioi_mem_nhds hk] with r hr hr0
        have : beamPart φ l n r = 0 := by simp only [beamPart, zero r hr0 hr, zero_mul, integral_zero]
        rw [outTerm, this, mul_zero, mul_zero]
      exact ((SlopesLe.const (0 : ℂ) k zero_le_one).mono zero_le_one (by rw [norm_zero]; have := v0 l; positivity)).congr ev
  -- their sum
  have hd : ∀ l k, 0 < k → HasDerivAt (L.outTerm φ n l) (deriv (L.outTerm φ n l) k) k ∧
      HasDerivAt (deriv (L.outTerm φ n l)) (deriv (deriv (L.outTerm φ n l)) k) k := fun l k hk => by
    obtain ⟨h1, h2⟩ := eventually_hasDerivAt (term l k hk).smooth
    exact ⟨h1.self_of_nhds, h2⟩
  have t0 : ∀ l k, 0 < k → ‖L.outTerm φ n l k‖ ≤ 16 * Real.pi * C * M * v l := fun l k hk => (term l k hk).size
  have t1 : ∀ l k, 0 < k → ‖deriv (L.outTerm φ n l) k‖ ≤ 16 * Real.pi * C * M * v l := fun l k hk => by simpa using (term l k hk).slope
  have t2 : ∀ l k, 0 < k → ‖deriv (deriv (L.outTerm φ n l)) k‖ ≤ 16 * Real.pi * C * M * v l := fun l k hk => by simpa using (term l k hk).slope₂
  have D1 : ∀ k ∈ Ioi (0 : ℝ), HasDerivAt (fun k => ∑' l, L.outTerm φ n l k) (∑' l, deriv (L.outTerm φ n l) k) k := fun k hk =>
    hasDerivAt_tsum_of_isPreconnected (t := Ioi (0 : ℝ)) hu isOpen_Ioi isPreconnected_Ioi (fun l k hk => (hd l k hk).1) (fun l k hk => t1 l k hk) hk
      (Summable.of_norm_bounded hu fun l => t0 l k hk) hk
  have D2 : ∀ k ∈ Ioi (0 : ℝ), HasDerivAt (fun k => ∑' l, deriv (L.outTerm φ n l) k) (∑' l, deriv (deriv (L.outTerm φ n l)) k) k := fun k hk =>
    hasDerivAt_tsum_of_isPreconnected (t := Ioi (0 : ℝ)) hu isOpen_Ioi isPreconnected_Ioi (fun l k hk => (hd l k hk).2) (fun l k hk => t2 l k hk) hk
      (Summable.of_norm_bounded hu fun l => t1 l k hk) hk
  have C2 : ContinuousOn (fun k => ∑' l, deriv (deriv (L.outTerm φ n l)) k) (Ioi 0) :=
    continuousOn_tsum (fun l k hk => (continuousAt_slopes (term l k hk).smooth).2.continuousWithinAt) hu fun l k hk => t2 l k hk
  have hsum : ∑' l, 16 * Real.pi * C * M * v l = 16 * Real.pi * C * M * ∑' l, v l := tsum_mul_left
  have S1 : SlopesLe (fun k => ∑' l, L.outTerm φ n l k) k (16 * Real.pi * C * M * ∑' l, v l) 1 := by
    rw [← hsum]
    refine SlopesLe.of_hasDerivAt (contDiffAt_two (s := Ioi (0 : ℝ)) isOpen_Ioi hk0 D1 D2 C2) (by filter_upwards [Ioi_mem_nhds hk0] with k hk using D1 k hk) (D2 k hk0)
      (tsum_of_norm_bounded hu.hasSum fun l => t0 l k hk0) ?_ ?_
    · rw [mul_one]; exact tsum_of_norm_bounded hu.hasSum fun l => t1 l k hk0
    · rw [one_pow, mul_one]; exact tsum_of_norm_bounded hu.hasSum fun l => t2 l k hk0
  -- with the factor in front
  have S0 : SlopesLe (fun r : ℝ => φ (r • (n : Space3))) k M 1 :=
    ⟨(hφ.smooth n).contDiffAt, hφ.size _, by simpa using hφ.slope n k, by simpa using hφ.slope₂ n k⟩
  have hB : 0 ≤ 4 * ((k₂ + 1) * (16 * Real.pi * C * M * ∑' l, v l)) := by positivity
  have S2 : SlopesLe (fun r : ℝ => L.scatteredMomenta φ (r • (n : Space3))) k (4 * ((k₂ + 1) * (16 * Real.pi * C * M * ∑' l, v l))) 1 := by
    by_cases hm : k ∈ Icc k₁ k₂
    · have hpre : SlopesLe (fun r : ℝ => Complex.I * r / (2 * Real.pi)) k (k₂ + 1) 1 := by
        have d1 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Complex.I * r / (2 * Real.pi)) (Complex.I * 1 / (2 * Real.pi)) r := fun r =>
          ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul Complex.I).div_const _
        have hn : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hπ.le]; norm_num
        have h1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        refine SlopesLe.of_hasDerivAt ?_ (Eventually.of_forall d1) (hasDerivAt_const k _) ?_ ?_ ?_
        · exact (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt).div_const _
        · rw [norm_div, norm_mul, hn, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
          exact (div_le_self hk0.le h1).trans (by linarith [hm.2])
        · rw [norm_div, norm_mul, hn, Complex.norm_I, norm_one, one_mul, mul_one]
          exact (div_le_self zero_le_one h1).trans (by linarith)
        · rw [norm_zero]; positivity
      refine (hpre.mul zero_le_one S1).congr ?_
      filter_upwards [Ioi_mem_nhds hk0] with r hr using scatteredMomenta_eq_tsum hR hD h.continuous hφ.size n hr
    · have ev : (fun r : ℝ => L.scatteredMomenta φ (r • (n : Space3))) =ᶠ[𝓝 k] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm, Ioi_mem_nhds hk0] with r hr hr0
        refine scatteredMomenta_eq_zero h fun hs => hr ?_
        have h2 : ‖r • (n : Space3)‖ ∈ Icc k₁ k₂ := hs
        rwa [norm_smul, norm_direction, mul_one, Real.norm_of_nonneg (le_of_lt hr0)] at h2
      exact ((SlopesLe.const (0 : ℂ) k zero_le_one).mono zero_le_one (by rw [norm_zero]; exact hB)).congr ev
  refine (S0.add S2).mono zero_le_one (le_of_eq ?_)
  ring

/-! ## D. How fast the collision of a beam settles -/

/-- **How fast a collision settles, from the beam alone.** `M` bounds the amplitude of the incoming beam and its two slopes along each ray. At
the time `t` the momenta are within `C M/t` of the final ones. -/
theorem exists_settling_rate_of_beam {c : ℝ} (hc : 0 < c) (k₁ k₂ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {φ : Space3 → ℂ} {M t : ℝ} (h : IsPacket k₁ k₂ φ),
    RayBounds M φ → 0 < t →
      ‖settled hR hD hc t (h.memLp.toLp φ) - (isPacket_outMomenta hR hD h).memLp.toLp (L.outMomenta φ)‖ ≤ C * M / t := by
  obtain ⟨C, C0, hC⟩ := exists_settling_rate hR hD hc k₁ k₂
  obtain ⟨B, B0, hB⟩ := exists_outMomenta_rayBounds hR hD k₁ k₂
  refine ⟨C * B, mul_nonneg C0 B0, fun {φ M t} h hφ ht => ?_⟩
  have h1 := hC (isPacket_outMomenta hR hD h) (hB h hφ) ht (scatteringOperator_toLp hR hD h)
  rwa [scatteringOperator_toLp hR hD h, ← mul_assoc] at h1

/-- The same for every beam `f`, with how far it is from such a packet. -/
theorem exists_settling_rate_of_beam_add {c : ℝ} (hc : 0 < c) (k₁ k₂ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {φ : Space3 → ℂ} {M t : ℝ} (f : SquareIntegrable)
    (h : IsPacket k₁ k₂ φ), RayBounds M φ → 0 < t →
      ‖settled hR hD hc t f - scatteringOperator hR hD f‖ ≤ C * M / t + 2 * ‖f - h.memLp.toLp φ‖ := by
  obtain ⟨C, C0, hC⟩ := exists_settling_rate_add hR hD hc k₁ k₂
  obtain ⟨B, B0, hB⟩ := exists_outMomenta_rayBounds hR hD k₁ k₂
  refine ⟨C * B, mul_nonneg C0 B0, fun {φ M t} f h hφ ht => ?_⟩
  have h1 := hC f (isPacket_outMomenta hR hD h) (hB h hφ) ht
  rwa [← scatteringOperator_toLp hR hD h, ← map_sub, LinearIsometryEquiv.norm_map, ← mul_assoc] at h1

end LongTail

end PhyslibColdAtoms.Scattering
