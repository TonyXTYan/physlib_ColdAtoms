/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.GroundCompact

/-!
# The limit of waves of lowest energy

## Overview

Among all one-atom waves in the trap, take a sequence whose Gross-Pitaevskii energy goes to the lowest value.
Its limit `φ` solves the Gross-Pitaevskii equation, with the derivatives moved onto a smooth test function.

## Key results

* `exists_trial` : waves `ψ ≥ 0` with nearly one atom and nearly the lowest energy.
* `exists_weak_state` : **the limit solves the equation in the weak sense.**

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, *Phys. Rev. A* **61**, 043602 (2000), appendix A.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter
open ManyAtoms (Pos gradSq partialD)
open scoped Topology ENNReal

/-! ## A. Test functions and the lowest energy -/

/-- A smooth function that vanishes outside a bounded set. -/
structure IsTest (ψ : Pos 3 → ℝ) : Prop where
  smooth : ContDiff ℝ 2 ψ
  support : HasCompactSupport ψ

/-- The kinetic and the potential energy, in units of `ħ²/2m`. -/
noncomputable def linEnergy (w ψ : Pos 3 → ℝ) : ℝ := (∫ x, slopeSq ψ x) + ∫ x, w x * ψ x ^ 2

/-- The Gross-Pitaevskii energies of one atom. -/
def stateEnergies (w : Pos 3 → ℝ) (c : ℝ) : Set ℝ :=
  {E | ∃ ψ, IsTest ψ ∧ ∫ x, ψ x ^ 2 = 1 ∧ E = linEnergy w ψ + c * ∫ x, ψ x ^ 4}

/-- The lowest Gross-Pitaevskii energy of one atom. -/
noncomputable def lowestEnergy (w : Pos 3 → ℝ) (c : ℝ) : ℝ := sInf (stateEnergies w c)

lemma IsTest.integrable {ψ : Pos 3 → ℝ} (h : IsTest ψ) {v : Pos 3 → ℝ} (hv : Continuous v) {n : ℕ} (hn : n ≠ 0) :
    Integrable fun x => v x * ψ x ^ n := by
  have h1 : Continuous fun x => v x * ψ x ^ n := hv.mul (h.smooth.continuous.pow n)
  refine h1.integrable_of_hasCompactSupport (h.support.mono fun x hx => ?_)
  rw [mem_support] at hx ⊢
  exact fun h => hx (by rw [h, zero_pow hn, mul_zero])

lemma IsTest.integrable_pow {ψ : Pos 3 → ℝ} (h : IsTest ψ) {n : ℕ} (hn : n ≠ 0) :
    Integrable fun x => ψ x ^ n := by simpa using h.integrable (v := fun _ => 1) continuous_const hn

lemma linEnergy_nonneg {w : Pos 3 → ℝ} (h0 : ∀ x, 0 ≤ w x) (ψ : Pos 3 → ℝ) : 0 ≤ linEnergy w ψ :=
  add_nonneg (integral_nonneg (slopeSq_nonneg ψ)) (integral_nonneg fun x => mul_nonneg (h0 x) (sq_nonneg _))

lemma pow_four_nonneg' (t : ℝ) : 0 ≤ t ^ 4 := by positivity

lemma slopeSq_mul_const (r : ℝ) {ψ : Pos 3 → ℝ} (hψ : Differentiable ℝ ψ) (x : Pos 3) :
    slopeSq (fun y => r * ψ y) x = r ^ 2 * slopeSq ψ x := by
  rw [slopeSq, slopeSq, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [((hψ x).hasFDerivAt.const_mul r).fderiv, _root_.smul_apply, smul_eq_mul, mul_pow]

lemma linEnergy_mul_const (w : Pos 3 → ℝ) (r : ℝ) {ψ : Pos 3 → ℝ} (hψ : Differentiable ℝ ψ) :
    linEnergy w (fun y => r * ψ y) = r ^ 2 * linEnergy w ψ := by
  rw [linEnergy, linEnergy, mul_add, ← integral_const_mul, ← integral_const_mul]
  congr 1
  · exact integral_congr_ae (ae_of_all _ fun x => slopeSq_mul_const r hψ x)
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    ring

section Lowest

variable {w : Pos 3 → ℝ} (h0 : ∀ x, 0 ≤ w x) {c : ℝ} (hc : 0 ≤ c)
include h0 hc

lemma stateEnergies_nonneg {E : ℝ} (hE : E ∈ stateEnergies w c) : 0 ≤ E := by
  obtain ⟨ψ, -, -, rfl⟩ := hE
  exact add_nonneg (linEnergy_nonneg h0 ψ) (mul_nonneg hc (integral_nonneg fun x => pow_four_nonneg' _))

lemma lowestEnergy_nonneg : 0 ≤ lowestEnergy w c := Real.sInf_nonneg fun _ h => stateEnergies_nonneg h0 hc h

/-- The lowest energy bounds every wave, also when it does not hold exactly one atom. -/
lemma lowestEnergy_le {ψ : Pos 3 → ℝ} (hψ : IsTest ψ) : lowestEnergy w c * (∫ x, ψ x ^ 2) ^ 2 ≤
    (∫ x, ψ x ^ 2) * linEnergy w ψ + c * ∫ x, ψ x ^ 4 := by
  set N := ∫ x, ψ x ^ 2 with hN
  have hN0 : 0 ≤ N := integral_nonneg fun x => sq_nonneg _
  have hQ : 0 ≤ ∫ x, ψ x ^ 4 := integral_nonneg fun x => pow_four_nonneg' _
  rcases hN0.eq_or_lt with h | h
  · rw [← h]
    simpa using mul_nonneg hc hQ
  set r := (√N)⁻¹ with hr
  have hr2 : r ^ 2 = N⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt hN0]
  have h1 : lowestEnergy w c ≤ r ^ 2 * linEnergy w ψ + c * (r ^ 4 * ∫ x, ψ x ^ 4) := by
    refine csInf_le ⟨0, fun _ h => stateEnergies_nonneg h0 hc h⟩ ⟨fun x => r * ψ x,
      ⟨contDiff_const.mul hψ.smooth, hψ.support.mul_left⟩, ?_, ?_⟩
    · simp only [mul_pow]
      rw [integral_const_mul, hr2, ← hN, inv_mul_cancel₀ h.ne']
    · rw [linEnergy_mul_const w r (hψ.smooth.differentiable two_ne_zero)]
      simp only [mul_pow]
      rw [integral_const_mul]
  have h2 : r ^ 4 = N⁻¹ ^ 2 := by rw [← hr2]; ring
  rw [hr2, h2] at h1
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg N)
  refine h3.trans_eq ?_
  field_simp

omit h0 hc in
lemma stateEnergies_nonempty : (stateEnergies w c).Nonempty := by
  have hb : IsTest fun x : Pos 3 => bump x := ⟨bump.contDiff, bump.hasCompactSupport⟩
  have h1 : 0 < ∫ x : Pos 3, bump x ^ 2 := by
    refine (hb.smooth.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hb.support.mono fun x hx => ?_) (fun x => sq_nonneg _) (x := 0) ?_
    · rw [mem_support] at hx ⊢
      exact fun h => hx (by simp [h])
    · rw [bump.one_of_mem_closedBall (by simp [bump.rIn_pos.le])]
      norm_num
  set N := ∫ x : Pos 3, bump x ^ 2 with hN
  refine ⟨_, fun x => (√N)⁻¹ * bump x, ⟨contDiff_const.mul hb.smooth, hb.support.mul_left⟩, ?_, rfl⟩
  simp only [mul_pow]
  rw [integral_const_mul, ← hN, inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']

end Lowest

/-! ## B. Waves that are not negative -/

/-- A smooth version of `|t|`. -/
noncomputable def softAbs (ε t : ℝ) : ℝ := √(t ^ 2 + ε ^ 2) - ε

section SoftAbs

variable {ε : ℝ} (hε : 0 < ε)
include hε

omit hε in
lemma softAbs_nonneg (t : ℝ) : 0 ≤ softAbs ε t :=
  sub_nonneg.2 (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t]))

lemma sqrt_le_add (t : ℝ) : √(t ^ 2 + ε ^ 2) ≤ |t| + ε :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs t, mul_nonneg (abs_nonneg t) hε.le]⟩

lemma softAbs_sq_le (t : ℝ) : softAbs ε t ^ 2 ≤ t ^ 2 := by
  have h1 := sqrt_le_add hε t
  rw [← sq_abs t]
  exact pow_le_pow_left₀ (softAbs_nonneg t) (by rw [softAbs]; linarith) 2

lemma le_softAbs_sq (t : ℝ) : t ^ 2 - 2 * ε * |t| ≤ softAbs ε t ^ 2 := by
  have h1 := sqrt_le_add hε t
  have h2 := Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + ε ^ 2)
  rw [softAbs]
  nlinarith

lemma hasDerivAt_softAbs (t : ℝ) : HasDerivAt (softAbs ε) (t / √(t ^ 2 + ε ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * t) t := by simpa using (hasDerivAt_pow 2 t).add_const (ε ^ 2)
  refine ((h1.sqrt (by positivity)).sub_const ε).congr_deriv ?_
  field_simp

lemma contDiff_softAbs : ContDiff ℝ 2 (softAbs ε) :=
  (((contDiff_id.pow 2).add contDiff_const).sqrt fun t => by
    have : 0 < t ^ 2 + ε ^ 2 := by positivity
    exact this.ne').sub contDiff_const

lemma softAbs_zero : softAbs ε 0 = 0 := by simp [softAbs, Real.sqrt_sq hε.le]

lemma slopeSq_softAbs_le {ψ : Pos 3 → ℝ} (hψ : Differentiable ℝ ψ) (x : Pos 3) :
    slopeSq (fun y => softAbs ε (ψ y)) x ≤ slopeSq ψ x := by
  refine sum_le_sum fun a _ => ?_
  have h1 := HasDerivAt.comp_hasFDerivAt x (hasDerivAt_softAbs hε (ψ x)) (hψ x).hasFDerivAt
  have h2 : fderiv ℝ (fun y => softAbs ε (ψ y)) x = (ψ x / √(ψ x ^ 2 + ε ^ 2)) • fderiv ℝ ψ x := h1.fderiv
  rw [h2, _root_.smul_apply, smul_eq_mul, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [div_le_one (by positivity)]
  nlinarith

end SoftAbs

/-- **Waves `ψ ≥ 0` with nearly one atom and nearly the lowest energy.** -/
lemma exists_trial {w : Pos 3 → ℝ} (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x) {c : ℝ} (hc : 0 ≤ c) {ε : ℝ}
    (hε : 0 < ε) : ∃ ψ, IsTest ψ ∧ (∀ x, 0 ≤ ψ x) ∧ 1 - ε ≤ ∫ x, ψ x ^ 2 ∧ ∫ x, ψ x ^ 2 ≤ 1 ∧
      linEnergy w ψ + c * ∫ x, ψ x ^ 4 ≤ lowestEnergy w c + ε := by
  obtain ⟨E, ⟨χ, hχ, hn, rfl⟩, hE⟩ := exists_lt_of_csInf_lt (stateEnergies_nonempty (w := w) (c := c))
    (lt_add_of_pos_right (lowestEnergy w c) hε)
  have i1 : Integrable fun x => |χ x| := (hχ.smooth.continuous.integrable_of_hasCompactSupport hχ.support).abs
  set A := ∫ x, |χ x| with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => abs_nonneg _
  set η := ε / (2 * (A + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηA : 2 * η * A ≤ ε := by
    have h1 : 2 * η * (A + 1) = ε := by rw [hη]; field_simp
    nlinarith
  have hψ : IsTest fun x => softAbs η (χ x) := ⟨(contDiff_softAbs hη0).comp hχ.smooth,
    hχ.support.comp_left (g := softAbs η) (softAbs_zero hη0)⟩
  have hle : ∀ x, softAbs η (χ x) ^ 2 ≤ χ x ^ 2 := fun x => softAbs_sq_le hη0 _
  refine ⟨_, hψ, fun x => softAbs_nonneg _, ?_, ?_, le_trans ?_ hE.le⟩
  · have h1 : ∫ x, (χ x ^ 2 - 2 * η * |χ x|) ≤ ∫ x, softAbs η (χ x) ^ 2 :=
      integral_mono ((hχ.integrable_pow two_ne_zero).sub (i1.const_mul _)) (hψ.integrable_pow two_ne_zero)
        fun x => le_softAbs_sq hη0 _
    rw [integral_sub (hχ.integrable_pow two_ne_zero) (i1.const_mul _), integral_const_mul, hn, ← hA] at h1
    linarith
  · rw [← hn]
    exact integral_mono (hψ.integrable_pow two_ne_zero) (hχ.integrable_pow two_ne_zero) hle
  · refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left ?_ hc)
    · exact integral_mono (integrable_slopeSq (hψ.smooth.of_le (by norm_num)) hψ.support)
        (integrable_slopeSq (hχ.smooth.of_le (by norm_num)) hχ.support)
        (slopeSq_softAbs_le hη0 (hχ.smooth.differentiable two_ne_zero))
    · exact integral_mono (hψ.integrable hw two_ne_zero) (hχ.integrable hw two_ne_zero)
        fun x => mul_le_mul_of_nonneg_left (hle x) (h0 x)
    · refine integral_mono (hψ.integrable_pow four_ne_zero) (hχ.integrable_pow four_ne_zero) fun x => ?_
      have h1 := pow_le_pow_left₀ (sq_nonneg _) (hle x) 2
      simp only
      nlinarith

/-! ## C. Limits of integrals -/

/-- The lemma of Fatou, for a bounded sequence of integrals. -/
lemma integrable_of_limit {F : ℕ → Pos 3 → ℝ} {G : Pos 3 → ℝ} {B : ℝ} (hF : ∀ n, Integrable (F n))
    (h0 : ∀ n x, 0 ≤ F n x) (hB : ∀ n, ∫ x, F n x ≤ B)
    (hlim : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) : Integrable G := by
  have hG : AEStronglyMeasurable G volume := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hF n).1) hlim
  refine ⟨hG, ?_⟩
  have h1 : ∫⁻ x, ‖G x‖ₑ ≤ liminf (fun n => ∫⁻ x, ‖F n x‖ₑ) atTop := by
    refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le' fun n => (hF n).1.eNorm)
    filter_upwards [hlim] with x hx using (hx.eNorm).liminf_eq.ge
  refine h1.trans_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B)))
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF n)]
  refine ENNReal.ofReal_le_ofReal ((integral_congr_ae (ae_of_all _ fun x => ?_)).trans_le (hB n))
  exact Real.norm_of_nonneg (h0 n x)

/-- If `d → 0` in the mean square and `G` is bounded in the mean square, then `∫dG → 0`. -/
lemma tendsto_integral_mul_zero {d G : ℕ → Pos 3 → ℝ} (hd : ∀ n, MemLp (d n) 2 volume)
    (h0 : Tendsto (fun n => ∫ x, d n x ^ 2) atTop (𝓝 0)) (hG : ∀ n, MemLp (G n) 2 volume) {C : ℝ}
    (hC : ∀ n, ∫ x, G n x ^ 2 ≤ C) : Tendsto (fun n => ∫ x, d n x * G n x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => √(∫ x, d n x ^ 2) * √C) atTop (𝓝 0) := by
    have := (h0.sqrt).mul_const (√C)
    rwa [Real.sqrt_zero, zero_mul] at this
  refine squeeze_zero_norm (fun n => ?_) h1
  exact (abs_integral_mul_le (hd n) (hG n)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC n)) (Real.sqrt_nonneg _))

lemma IsTest.memLp {η : Pos 3 → ℝ} (h : IsTest η) : MemLp η 2 volume :=
  h.smooth.continuous.memLp_of_hasCompactSupport h.support

lemma IsTest.memLp_pow_three {η : Pos 3 → ℝ} (h : IsTest η) : MemLp (fun x => η x ^ 3) 2 volume := by
  have h1 : Continuous fun x => η x ^ 3 := h.smooth.continuous.pow 3
  exact h1.memLp_of_hasCompactSupport (h.support.comp_left (g := fun t => t ^ 3) (by simp))

lemma IsTest.exists_bound {η : Pos 3 → ℝ} (h : IsTest η) : ∃ C, 0 ≤ C ∧ ∀ x, |η x| ≤ C := by
  obtain ⟨C, hC⟩ := h.smooth.continuous.bounded_above_of_compact_support h.support
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

section Limits

variable {ψ : ℕ → Pos 3 → ℝ} {φ : Pos 3 → ℝ} (hψ : ∀ n, IsTest (ψ n)) (hφ : MemLp φ 2 volume)
  (hN : ∀ n, ∫ x, ψ n x ^ 2 ≤ 1) (hlim : Tendsto (fun n => ∫ x, (ψ n x - φ x) ^ 2) atTop (𝓝 0))
include hψ hφ hlim

lemma tendsto_integral_one {g : Pos 3 → ℝ} (hg : MemLp g 2 volume) :
    Tendsto (fun n => ∫ x, ψ n x * g x) atTop (𝓝 (∫ x, φ x * g x)) := by
  have h1 := tendsto_integral_mul_zero (fun n => (hψ n).memLp.sub hφ) hlim (fun _ => hg) (fun _ => le_rfl)
  rw [← tendsto_sub_nhds_zero_iff]
  refine h1.congr fun n => ?_
  have i1 : Integrable fun x => ψ n x * g x := (hψ n).memLp.integrable_mul hg
  have i2 : Integrable fun x => φ x * g x := hφ.integrable_mul hg
  rw [← integral_sub i1 i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply]
  ring

include hN

lemma tendsto_integral_two {g : Pos 3 → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun n => ∫ x, ψ n x ^ 2 * g x) atTop (𝓝 (∫ x, φ x ^ 2 * g x)) := by
  have hb : MemLp g ⊤ volume := memLp_top_of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  have hs : ∀ n, MemLp (fun x => (ψ n x + φ x) * g x) 2 volume := fun n =>
    MemLp.fun_mul (r := 2) ((hψ n).memLp.add hφ) hb
  have h1 := tendsto_integral_mul_zero (fun n => (hψ n).memLp.sub hφ) hlim hs
    (C := C ^ 2 * (2 + 2 * ∫ x, φ x ^ 2)) fun n => by
      have i1 := ((hψ n).integrable_pow two_ne_zero).const_mul 2
      have i2 := hφ.integrable_sq.const_mul 2
      calc ∫ x, ((ψ n x + φ x) * g x) ^ 2 ≤ ∫ x, C ^ 2 * (2 * ψ n x ^ 2 + 2 * φ x ^ 2) := by
            refine integral_mono (hs n).integrable_sq ((i1.add i2).const_mul _) fun x => ?_
            have e1 : g x ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
            have e2 : (ψ n x + φ x) ^ 2 ≤ 2 * ψ n x ^ 2 + 2 * φ x ^ 2 := by nlinarith [sq_nonneg (ψ n x - φ x)]
            simp only
            rw [mul_pow, mul_comm]
            exact mul_le_mul e1 e2 (sq_nonneg _) (sq_nonneg _)
        _ ≤ C ^ 2 * (2 + 2 * ∫ x, φ x ^ 2) := by
            rw [integral_const_mul, integral_add i1 i2, integral_const_mul, integral_const_mul]
            exact mul_le_mul_of_nonneg_left (by linarith [hN n]) (sq_nonneg _)
  rw [← tendsto_sub_nhds_zero_iff]
  refine h1.congr fun n => ?_
  have i1 : Integrable fun x => ψ n x ^ 2 * g x := by
    simpa only [mul_comm] using (hψ n).integrable hg two_ne_zero
  have i2 : Integrable fun x => φ x ^ 2 * g x :=
    hφ.integrable_sq.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hC)
  rw [← integral_sub i1 i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply]
  ring

omit hN in
lemma tendsto_integral_three {B : ℝ} (hQ : ∀ n, ∫ x, ψ n x ^ 4 ≤ B) (hφ4 : Integrable fun x => φ x ^ 4)
    {g : Pos 3 → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun n => ∫ x, ψ n x ^ 3 * g x) atTop (𝓝 (∫ x, φ x ^ 3 * g x)) := by
  have hm : ∀ n, AEStronglyMeasurable (fun x => (ψ n x ^ 2 + ψ n x * φ x + φ x ^ 2) * g x) volume := fun n => by
    have m1 := (hψ n).smooth.continuous.aestronglyMeasurable (μ := (volume : Measure (Pos 3)))
    exact (((m1.pow 2).add (m1.mul hφ.aestronglyMeasurable)).add (hφ.aestronglyMeasurable.pow 2)).mul hg.aestronglyMeasurable
  have hle : ∀ n x, ((ψ n x ^ 2 + ψ n x * φ x + φ x ^ 2) * g x) ^ 2 ≤ C ^ 2 * (5 * ψ n x ^ 4 + 5 * φ x ^ 4) :=
    fun n x => by
      have e1 : g x ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
      have e2 : (ψ n x ^ 2 + ψ n x * φ x + φ x ^ 2) ^ 2 ≤ 5 * ψ n x ^ 4 + 5 * φ x ^ 4 := by
        have k1 : 0 ≤ ψ n x ^ 2 + ψ n x * φ x + φ x ^ 2 := by nlinarith [sq_nonneg (ψ n x + φ x)]
        have k2 : ψ n x ^ 2 + ψ n x * φ x + φ x ^ 2 ≤ 3 / 2 * (ψ n x ^ 2 + φ x ^ 2) := by
          nlinarith [sq_nonneg (ψ n x - φ x)]
        have k3 := pow_le_pow_left₀ k1 k2 2
        nlinarith [sq_nonneg (ψ n x ^ 2 - φ x ^ 2), pow_four_nonneg' (ψ n x), pow_four_nonneg' (φ x)]
      rw [mul_pow, mul_comm]
      exact mul_le_mul e1 e2 (sq_nonneg _) (sq_nonneg _)
  have ib : ∀ n, Integrable fun x => C ^ 2 * (5 * ψ n x ^ 4 + 5 * φ x ^ 4) := fun n =>
    ((((hψ n).integrable_pow four_ne_zero).const_mul 5).add (hφ4.const_mul 5)).const_mul _
  have is : ∀ n, Integrable fun x => ((ψ n x ^ 2 + ψ n x * φ x + φ x ^ 2) * g x) ^ 2 := fun n =>
    (ib n).mono' ((hm n).pow 2) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle n x)
  have hs : ∀ n, MemLp (fun x => (ψ n x ^ 2 + ψ n x * φ x + φ x ^ 2) * g x) 2 volume := fun n =>
    (memLp_two_iff_integrable_sq (hm n)).2 (is n)
  have h1 := tendsto_integral_mul_zero (fun n => (hψ n).memLp.sub hφ) hlim hs
    (C := C ^ 2 * (5 * B + 5 * ∫ x, φ x ^ 4)) fun n => by
      refine (integral_mono (is n) (ib n) (hle n)).trans ?_
      rw [integral_const_mul, integral_add (((hψ n).integrable_pow four_ne_zero).const_mul 5) (hφ4.const_mul 5),
        integral_const_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [hQ n]) (sq_nonneg _)
  rw [← tendsto_sub_nhds_zero_iff]
  refine h1.congr fun n => ?_
  have i1 : Integrable fun x => ψ n x ^ 3 * g x := by
    simpa only [mul_comm] using (hψ n).integrable hg three_ne_zero
  have i0 : Integrable fun x => φ x ^ 3 :=
    (hφ.integrable_sq.add hφ4).mono' (hφ.aestronglyMeasurable.pow 3) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Pi.add_apply, abs_pow]
      have e1 : |φ x| ^ 3 = |φ x| * φ x ^ 2 := by rw [← sq_abs]; ring
      rw [e1]
      nlinarith [sq_nonneg (|φ x| - 1), sq_nonneg (φ x), sq_abs (φ x), mul_nonneg (sq_nonneg (|φ x| - 1)) (sq_nonneg (φ x)),
        sq_nonneg (φ x ^ 2), abs_nonneg (φ x)])
  have i2 : Integrable fun x => φ x ^ 3 * g x := i0.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hC)
  rw [← integral_sub i1 i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply]
  ring

end Limits

/-! ## D. A linear term must vanish -/

lemma linear_zero {L : ℝ} {R : ℝ → ℝ} (hR : Continuous R) (h : ∀ t, 0 ≤ t * L + t ^ 2 * R t) : L = 0 := by
  have h1 : Tendsto (fun t : ℝ => L + t * R t) (𝓝 0) (𝓝 L) := by
    have : Continuous fun t : ℝ => L + t * R t := by fun_prop
    simpa using this.tendsto 0
  refine le_antisymm (le_of_tendsto (h1.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))) ?_)
    (ge_of_tendsto (h1.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    by_contra hneg
    have := mul_neg_of_neg_of_pos ht (not_le.1 hneg)
    linarith [h t, show t * (L + t * R t) = t * L + t ^ 2 * R t by ring]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    by_contra hneg
    have := mul_neg_of_pos_of_neg ht (not_le.1 hneg)
    linarith [h t, show t * (L + t * R t) = t * L + t ^ 2 * R t by ring]

/-! ## E. A wave plus a small test function -/

/-- Integration by parts, with a test function `η`. -/
lemma integral_slope_mul {ψ η : Pos 3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hη : IsTest η) :
    ∫ x, ∑ a, fderiv ℝ ψ x (Pi.single a 1) * fderiv ℝ η x (Pi.single a 1) = -∫ x, ψ x * lapR η x := by
  have c0 : ∀ a, ContDiff ℝ 1 fun x => fderiv ℝ η x (Pi.single a 1) := contDiff_slope hη.smooth
  have s0 : ∀ a, HasCompactSupport fun x => fderiv ℝ η x (Pi.single a 1) := fun a => hη.support.fderiv_apply ℝ _
  have hG : ∀ a, ∫ x, fderiv ℝ (fun x => ψ x * fderiv ℝ η x (Pi.single a 1)) x (Pi.single a 1) = 0 := fun a =>
    integral_fderiv_zero (hψ.mul (c0 a)) ((s0 a).mul_left) _
  have e : ∀ a x, fderiv ℝ (fun x => ψ x * fderiv ℝ η x (Pi.single a 1)) x (Pi.single a 1) =
      ψ x * fderiv ℝ (fun y => fderiv ℝ η y (Pi.single a 1)) x (Pi.single a 1) +
        fderiv ℝ ψ x (Pi.single a 1) * fderiv ℝ η x (Pi.single a 1) := fun a x => by
    rw [((hψ.differentiable one_ne_zero x).hasFDerivAt.fun_mul
      ((c0 a).differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have i1 : ∀ a, Integrable fun x => ψ x * fderiv ℝ (fun y => fderiv ℝ η y (Pi.single a 1)) x (Pi.single a 1) :=
    fun a => (hψ.continuous.mul (((c0 a).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport (((s0 a).fderiv_apply ℝ _).mul_left)
  have i2 : ∀ a, Integrable fun x => fderiv ℝ ψ x (Pi.single a 1) * fderiv ℝ η x (Pi.single a 1) := fun a =>
    (((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (c0 a).continuous
      ).integrable_of_hasCompactSupport ((s0 a).mul_left)
  rw [integral_finsetSum _ fun a _ => i2 a]
  simp only [lapR, mul_sum]
  rw [integral_finsetSum _ fun a _ => i1 a, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h := hG a
  simp only [e] at h
  rw [integral_add (i1 a) (i2 a)] at h
  linarith

lemma compactSupport_lapR {η : Pos 3 → ℝ} (hη : IsTest η) : HasCompactSupport (lapR η) := by
  refine HasCompactSupport.intro hη.support fun x hx => sum_eq_zero fun a _ => ?_
  have h1 : tsupport (fun y => fderiv ℝ (fun y => fderiv ℝ η y (Pi.single a 1)) y (Pi.single a 1)) ⊆ tsupport η :=
    (tsupport_fderiv_apply_subset ℝ _).trans (tsupport_fderiv_apply_subset ℝ _)
  exact image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ (fun y => fderiv ℝ η y (Pi.single a 1)) y
    (Pi.single a 1)) fun h => hx (h1 h)

lemma slopeSq_add {ψ η : Pos 3 → ℝ} (hψ : Differentiable ℝ ψ) (hη : Differentiable ℝ η) (t : ℝ) (x : Pos 3) :
    slopeSq (fun y => ψ y + t * η y) x = slopeSq ψ x +
      2 * t * (∑ a, fderiv ℝ ψ x (Pi.single a 1) * fderiv ℝ η x (Pi.single a 1)) + t ^ 2 * slopeSq η x := by
  rw [slopeSq, slopeSq, slopeSq, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [((hψ x).hasFDerivAt.fun_add ((hη x).hasFDerivAt.const_mul t)).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

section Vary

variable {ψ η : Pos 3 → ℝ} (hψ : IsTest ψ) (hη : IsTest η)
include hψ hη

lemma IsTest.add_mul (t : ℝ) : IsTest fun x => ψ x + t * η x :=
  ⟨hψ.smooth.add (contDiff_const.mul hη.smooth), hψ.support.add hη.support.mul_left⟩

omit hψ hη in
lemma integral_quad {A B C : Pos 3 → ℝ} (hA : Integrable A) (hB : Integrable B) (hC : Integrable C) (r s : ℝ) :
    ∫ x, (A x + r * B x + s * C x) = (∫ x, A x) + r * (∫ x, B x) + s * ∫ x, C x := by
  have h1 : Integrable fun x => r * B x := hB.const_mul r
  have h2 : Integrable fun x => A x + r * B x := hA.add h1
  rw [integral_add h2 (hC.const_mul s), integral_add hA h1, integral_const_mul, integral_const_mul]

lemma linEnergy_add {w : Pos 3 → ℝ} (hw : Continuous w) (t : ℝ) : linEnergy w (fun x => ψ x + t * η x) =
    linEnergy w ψ + 2 * t * (-(∫ x, ψ x * lapR η x) + ∫ x, ψ x * (w x * η x)) + t ^ 2 * linEnergy w η := by
  have dψ := hψ.smooth.differentiable two_ne_zero
  have dη := hη.smooth.differentiable two_ne_zero
  have cψ : ContDiff ℝ 1 ψ := hψ.smooth.of_le (by norm_num)
  have cη : ContDiff ℝ 1 η := hη.smooth.of_le (by norm_num)
  have i1 : Integrable fun x => ∑ a, fderiv ℝ ψ x (Pi.single a 1) * fderiv ℝ η x (Pi.single a 1) :=
    integrable_finsetSum _ fun a _ => (((cψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (contDiff_slope hη.smooth a).continuous).integrable_of_hasCompactSupport
        ((hη.support.fderiv_apply ℝ _).mul_left)
  have i2 : Integrable fun x => ψ x * (w x * η x) := (hψ.smooth.continuous.mul (hw.mul hη.smooth.continuous)
    ).integrable_of_hasCompactSupport (hη.support.mul_left.mul_left)
  have e1 : ∫ x, slopeSq (fun x => ψ x + t * η x) x = (∫ x, slopeSq ψ x) + 2 * t * (-∫ x, ψ x * lapR η x) +
      t ^ 2 * ∫ x, slopeSq η x := by
    simp only [slopeSq_add dψ dη]
    rw [integral_quad (integrable_slopeSq cψ hψ.support) i1 (integrable_slopeSq cη hη.support),
      integral_slope_mul cψ hη]
  have e2 : ∫ x, w x * (ψ x + t * η x) ^ 2 = (∫ x, w x * ψ x ^ 2) + 2 * t * (∫ x, ψ x * (w x * η x)) +
      t ^ 2 * ∫ x, w x * η x ^ 2 := by
    rw [← integral_quad (hψ.integrable hw two_ne_zero) i2 (hη.integrable hw two_ne_zero)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    ring
  rw [linEnergy, e1, e2, linEnergy, linEnergy]
  ring

lemma integral_sq_add (t : ℝ) : ∫ x, (ψ x + t * η x) ^ 2 =
    (∫ x, ψ x ^ 2) + 2 * t * (∫ x, ψ x * η x) + t ^ 2 * ∫ x, η x ^ 2 := by
  have i2 : Integrable fun x => ψ x * η x := (hψ.smooth.continuous.mul hη.smooth.continuous
    ).integrable_of_hasCompactSupport hη.support.mul_left
  rw [← integral_quad (hψ.integrable_pow two_ne_zero) i2 (hη.integrable_pow two_ne_zero)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  ring

lemma integral_four_add (t : ℝ) : ∫ x, (ψ x + t * η x) ^ 4 = (∫ x, ψ x ^ 4) + 4 * t * (∫ x, ψ x ^ 3 * η x) +
    t ^ 2 * (6 * (∫ x, ψ x ^ 2 * η x ^ 2) + 4 * t * (∫ x, ψ x * η x ^ 3) + t ^ 2 * ∫ x, η x ^ 4) := by
  have cη := hη.smooth.continuous
  have cψ := hψ.smooth.continuous
  have i1 : Integrable fun x => ψ x ^ 3 * η x := by
    simpa using hη.integrable (cψ.pow 3) one_ne_zero
  have i2 : Integrable fun x => ψ x ^ 2 * η x ^ 2 := hη.integrable (cψ.pow 2) two_ne_zero
  have i3 : Integrable fun x => ψ x * η x ^ 3 := hη.integrable cψ three_ne_zero
  have i4 := hη.integrable_pow four_ne_zero
  have i5 : Integrable fun x => 6 * (ψ x ^ 2 * η x ^ 2) := i2.const_mul 6
  have i6 : Integrable fun x => 6 * (ψ x ^ 2 * η x ^ 2) + 4 * t * (ψ x * η x ^ 3) + t ^ 2 * η x ^ 4 :=
    (i5.add (i3.const_mul (4 * t))).add (i4.const_mul (t ^ 2))
  rw [← integral_const_mul 6, ← integral_quad i5 i3 i4, ← integral_quad (hψ.integrable_pow four_ne_zero) i1 i6]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  ring

end Vary

/-! ## F. The equation of the limit -/

/-- A sequence of waves whose energy goes to the lowest value, with a limit. -/
lemma exists_minimising {w : Pos 3 → ℝ} (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x)
    (hinf : Tendsto w (cocompact (Pos 3)) atTop) {c : ℝ} (hc : 0 ≤ c) :
    ∃ (φ : Pos 3 → ℝ) (u : ℕ → Pos 3 → ℝ) (τ : ℝ), MemLp φ 2 ∧ (∀ n, IsTest (u n)) ∧ (∀ n x, 0 ≤ u n x) ∧
      (∀ n, ∫ x, u n x ^ 2 ≤ 1) ∧ Tendsto (fun n => ∫ x, u n x ^ 2) atTop (𝓝 1) ∧
      Tendsto (fun n => ∫ x, (u n x - φ x) ^ 2) atTop (𝓝 0) ∧
      (∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (φ x))) ∧
      (∀ n, linEnergy w (u n) + c * ∫ x, u n x ^ 4 ≤ lowestEnergy w c + 1) ∧
      Tendsto (fun n => linEnergy w (u n)) atTop (𝓝 τ) ∧
      Tendsto (fun n => c * ∫ x, u n x ^ 4) atTop (𝓝 (lowestEnergy w c - τ)) := by
  set e := lowestEnergy w c with he
  have he0 : 0 ≤ e := lowestEnergy_nonneg h0 hc
  have hεp : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have hε1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  choose ψ hψ hψ0 hN1 hN2 hE using fun n : ℕ => exists_trial hw h0 hc (hεp n)
  have hQ : ∀ n, 0 ≤ c * ∫ x, ψ n x ^ 4 := fun n => mul_nonneg hc (integral_nonneg fun x => pow_four_nonneg' _)
  have hK : ∀ n, linEnergy w (ψ n) ≤ e + 1 := fun n => by linarith [hE n, hQ n, hε1 n]
  have hS : ∀ n, 0 ≤ ∫ x, slopeSq (ψ n) x := fun n => integral_nonneg (slopeSq_nonneg _)
  have hP : ∀ n, 0 ≤ ∫ x, w x * ψ n x ^ 2 := fun n => integral_nonneg fun x => mul_nonneg (h0 x) (sq_nonneg _)
  obtain ⟨φ, hφ, k, hk, hk1, hk2⟩ := exists_limit_wave hw h0 hinf (B := e + 1)
    (fun n => (hψ n).smooth.of_le (by norm_num)) (fun n => (hψ n).support)
    (fun n => by have := hK n; rw [linEnergy] at this; linarith [hP n])
    (fun n => by have := hK n; rw [linEnergy] at this; linarith [hS n]) hN2
  obtain ⟨τ, -, j, hj, hj1⟩ := isCompact_Icc.tendsto_subseq (x := fun n => linEnergy w (ψ (k n)))
    fun n => (⟨linEnergy_nonneg h0 _, hK (k n)⟩ : _ ∈ Set.Icc 0 (e + 1))
  have hkj : Tendsto (fun n => k (j n)) atTop atTop := hk.tendsto_atTop.comp hj.tendsto_atTop
  have t0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t1 : Tendsto (fun n => ∫ x, ψ n x ^ 2) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hN1 hN2
    simpa using t0.const_sub 1
  have t2 : Tendsto (fun n => linEnergy w (ψ n) + c * ∫ x, ψ n x ^ 4) atTop (𝓝 e) := by
    have l1 : Tendsto (fun n => e * (∫ x, ψ n x ^ 2) ^ 2) atTop (𝓝 e) := by simpa using (t1.pow 2).const_mul e
    have l2 : Tendsto (fun n : ℕ => e + 1 / ((n : ℝ) + 1)) atTop (𝓝 e) := by simpa using t0.const_add e
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le l1 l2 (fun n => ?_) hE
    refine (lowestEnergy_le h0 hc (hψ n)).trans (add_le_add_left ?_ _)
    exact mul_le_of_le_one_left (linEnergy_nonneg h0 _) (hN2 n)
  refine ⟨φ, fun n => ψ (k (j n)), τ, hφ, fun n => hψ _, fun n => hψ0 _, fun n => hN2 _, t1.comp hkj,
    hk1.comp hj.tendsto_atTop, ?_, fun n => (hE _).trans (by linarith [hε1 (k (j n))]), hj1, ?_⟩
  · filter_upwards [hk2] with x hx using hx.comp hj.tendsto_atTop
  · refine ((t2.comp hkj).sub hj1).congr fun n => ?_
    simp only [Function.comp_apply]
    ring

/-- The energy near its lowest value has no linear term. -/
lemma equation_of_ineq {e τ a b c c₁ c₂ c₃ n₀ k₀ q₀ : ℝ} (main : ∀ t : ℝ, e * (1 + 2 * t * a + t ^ 2 * n₀) ^ 2 ≤
      (1 + 2 * t * a + t ^ 2 * n₀) * (τ + 2 * t * b + t ^ 2 * k₀) +
        ((e - τ) + 4 * t * c₃ + t ^ 2 * (c * (6 * c₂ + 4 * t * c₁ + t ^ 2 * q₀)))) :
    b + 2 * c₃ = (2 * e - τ) * a := by
  have hL := linear_zero (L := 2 * b + 2 * a * τ + 4 * c₃ - 4 * e * a)
    (R := fun t => k₀ + 4 * a * b + n₀ * τ + t * (2 * a * k₀ + 2 * b * n₀) + t ^ 2 * (n₀ * k₀) +
      c * (6 * c₂ + 4 * t * c₁ + t ^ 2 * q₀) - e * (4 * a ^ 2 + 2 * n₀) - t * (4 * a * n₀ * e) - t ^ 2 * (e * n₀ ^ 2))
    (by fun_prop) fun t => by linear_combination main t
  linear_combination hL / 2

/-- **The limit of the waves of lowest energy solves the Gross-Pitaevskii equation**
`-Δφ + wφ + 2cφ³ = νφ`, with the derivatives on a test function `η`. -/
theorem exists_weak_state {w : Pos 3 → ℝ} (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x)
    (hinf : Tendsto w (cocompact (Pos 3)) atTop) {c : ℝ} (hc : 0 ≤ c) :
    ∃ (φ : Pos 3 → ℝ) (ν : ℝ), MemLp φ 2 ∧ (∀ᵐ x, 0 ≤ φ x) ∧ ∫ x, φ x ^ 2 = 1 ∧
      (Integrable fun x => w x * φ x ^ 2) ∧ (Integrable fun x => c * φ x ^ 4) ∧ 0 ≤ ν ∧
      ∀ η, IsTest η → -(∫ x, φ x * lapR η x) + (∫ x, φ x * (w x * η x)) + 2 * (c * ∫ x, φ x ^ 3 * η x) =
        ν * ∫ x, φ x * η x := by
  obtain ⟨φ, u, τ, hφ, hu, hu0, hN, hN1, hlim, hae, hE, hK, hQ⟩ := exists_minimising hw h0 hinf hc
  set e := lowestEnergy w c with he
  have he0 : 0 ≤ e := lowestEnergy_nonneg h0 hc
  have hQ0 : ∀ n, 0 ≤ ∫ x, u n x ^ 4 := fun n => integral_nonneg fun x => pow_four_nonneg' _
  have hτ : 0 ≤ e - τ := ge_of_tendsto' hQ fun n => mul_nonneg hc (hQ0 n)
  have hS : ∀ n, 0 ≤ ∫ x, slopeSq (u n) x := fun n => integral_nonneg (slopeSq_nonneg _)
  have hφN : ∫ x, φ x ^ 2 = 1 := by
    have h1 := tendsto_integral_two hu hφ hN hlim (g := fun _ => 1) continuous_const (C := 1) (by simp)
    simp only [mul_one] at h1
    exact tendsto_nhds_unique h1 hN1
  have hpos : ∀ᵐ x, 0 ≤ φ x := by
    filter_upwards [hae] with x hx using ge_of_tendsto' hx fun n => hu0 n x
  have hpot : Integrable fun x => w x * φ x ^ 2 := by
    refine integrable_of_limit (B := e + 1) (fun n => (hu n).integrable hw two_ne_zero)
      (fun n x => mul_nonneg (h0 x) (sq_nonneg _)) (fun n => ?_) ?_
    · have := hE n
      rw [linEnergy] at this
      linarith [hS n, mul_nonneg hc (hQ0 n)]
    · filter_upwards [hae] with x hx using (hx.pow 2).const_mul _
  have hfour : c ≠ 0 → Integrable fun x => φ x ^ 4 := fun hc0 => by
    refine integrable_of_limit (B := (e + 1) / c) (fun n => (hu n).integrable_pow four_ne_zero)
      (fun n x => pow_four_nonneg' _) (fun n => ?_) ?_
    · rw [le_div_iff₀' (hc.lt_of_ne' hc0)]
      linarith [hE n, linEnergy_nonneg h0 (u n)]
    · filter_upwards [hae] with x hx using hx.pow 4
  refine ⟨φ, 2 * e - τ, hφ, hpos, hφN, hpot, ?_, by linarith, fun η hη => ?_⟩
  · rcases eq_or_ne c 0 with h | h
    · simp [h]
    · exact (hfour h).const_mul c
  obtain ⟨C, -, hC⟩ := hη.exists_bound
  have cη := hη.smooth.continuous
  -- the limits of the integrals
  have l1 := tendsto_integral_one hu hφ hlim hη.memLp
  have l2 := tendsto_integral_one hu hφ hlim (g := lapR η)
    ((continuous_lapR hη.smooth).memLp_of_hasCompactSupport (compactSupport_lapR hη))
  have l3 := tendsto_integral_one hu hφ hlim (g := fun x => w x * η x)
    ((hw.mul cη).memLp_of_hasCompactSupport hη.support.mul_left)
  have l4 := tendsto_integral_two hu hφ hN hlim (g := fun x => η x ^ 2) (cη.pow 2) (C := C ^ 2) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have l5 := tendsto_integral_one hu hφ hlim (g := fun x => η x ^ 3)
    hη.memLp_pow_three
  have l6 : Tendsto (fun n => c * ∫ x, u n x ^ 3 * η x) atTop (𝓝 (c * ∫ x, φ x ^ 3 * η x)) := by
    rcases eq_or_ne c 0 with h | h
    · simp [h]
    · refine (tendsto_integral_three hu hφ hlim (B := (e + 1) / c) (fun n => ?_) (hfour h) cη hC).const_mul c
      rw [le_div_iff₀' (hc.lt_of_ne' h)]
      linarith [hE n, linEnergy_nonneg h0 (u n)]
  set a := ∫ x, φ x * η x with ha
  set b := -(∫ x, φ x * lapR η x) + ∫ x, φ x * (w x * η x) with hb
  set c₃ := c * ∫ x, φ x ^ 3 * η x with hc₃
  set c₂ := ∫ x, φ x ^ 2 * η x ^ 2 with hc₂
  set c₁ := ∫ x, φ x * η x ^ 3 with hc₁
  set n₀ := ∫ x, η x ^ 2 with hn₀
  set k₀ := linEnergy w η with hk₀
  set q₀ := ∫ x, η x ^ 4 with hq₀
  have main : ∀ t : ℝ, e * (1 + 2 * t * a + t ^ 2 * n₀) ^ 2 ≤
      (1 + 2 * t * a + t ^ 2 * n₀) * (τ + 2 * t * b + t ^ 2 * k₀) +
        ((e - τ) + 4 * t * c₃ + t ^ 2 * (c * (6 * c₂ + 4 * t * c₁ + t ^ 2 * q₀))) := fun t => by
    have m1 : Tendsto (fun n => ∫ x, (u n x + t * η x) ^ 2) atTop (𝓝 (1 + 2 * t * a + t ^ 2 * n₀)) := by
      simp only [integral_sq_add (hu _) hη]
      exact (hN1.add (l1.const_mul (2 * t))).add_const _
    have m2 : Tendsto (fun n => linEnergy w fun x => u n x + t * η x) atTop
        (𝓝 (τ + 2 * t * b + t ^ 2 * k₀)) := by
      simp only [linEnergy_add (hu _) hη hw]
      exact (hK.add ((l2.neg.add l3).const_mul (2 * t))).add_const _
    have m3 : Tendsto (fun n => c * ∫ x, (u n x + t * η x) ^ 4) atTop
        (𝓝 ((e - τ) + 4 * t * c₃ + t ^ 2 * (c * (6 * c₂ + 4 * t * c₁ + t ^ 2 * q₀)))) := by
      have m4 := (hQ.add (l6.const_mul (4 * t))).add
        ((((l4.const_mul 6).add (l5.const_mul (4 * t))).add_const (t ^ 2 * q₀)).const_mul c |>.const_mul (t ^ 2))
      refine m4.congr fun n => ?_
      rw [integral_four_add (hu _) hη]
      ring
    exact le_of_tendsto_of_tendsto' ((m1.pow 2).const_mul e) ((m1.mul m2).add m3) fun n =>
      lowestEnergy_le h0 hc ((hu n).add_mul hη t)
  exact equation_of_ineq main

end PhyslibColdAtoms.DiluteGas
