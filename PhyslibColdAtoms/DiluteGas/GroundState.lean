/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.GroundBound

/-!
# The condensate state exists

## Overview

In a trap `w` that is continuously differentiable and grows at infinity, and for a repulsion `c ≥ 0`, there is a
state `φ > 0` with two continuous derivatives that solves the Gross-Pitaevskii equation
`-Δφ + wφ + 2cφ³ = νφ`, holds one atom, goes to zero far away and has a finite energy.

## Idea

The limit of waves of lowest energy solves the equation in the weak sense, and it is bounded. At almost every
point it is the field of the sources `(ν - w - 2cφ²)φ`, up to a smooth term. The field of bounded sources is
`C¹`. Then the sources are `C¹` too, and their field is `C²`.

## Key results

* `exists_condensate` : **the condensate state exists.**

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, *Phys. Rev. A* **61**, 043602 (2000), appendix A.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter
open ManyAtoms (Pos gradSq partialD)
open scoped Topology ENNReal ContDiff

/-! ## A. From almost every point to every point -/

/-- A bound at almost every point of an open set holds at every point, for a continuous function. -/
lemma le_of_ae_le {f : Pos 3 → ℝ} (hf : Continuous f) {U : Set (Pos 3)} (hU : IsOpen U) {b : ℝ}
    (h : ∀ᵐ x, x ∈ U → f x ≤ b) {x : Pos 3} (hx : x ∈ U) : f x ≤ b := by
  by_contra hneg
  push Not at hneg
  have hV : IsOpen (U ∩ {x | b < f x}) := hU.inter (isOpen_lt continuous_const hf)
  refine (hV.measure_pos volume ⟨x, hx, hneg⟩).ne' (measure_mono_null (fun y hy => ?_) (ae_iff.1 h))
  simp only [Set.mem_ofPred_eq, Classical.not_imp, not_le]
  exact hy

/-! ## B. The state is a field -/

/-- The sources of the state. -/
noncomputable def sources (w : Pos 3 → ℝ) (c ν : ℝ) (φ : Pos 3 → ℝ) (x : Pos 3) : ℝ :=
  (ν - w x - 2 * c * φ x ^ 2) * φ x

lemma sources_bounded {w : Pos 3 → ℝ} (hw : Continuous w) (c ν : ℝ) {φ : Pos 3 → ℝ} {K : ℝ}
    (hK : ∀ x, |φ x| ≤ K) (R : ℝ) : ∃ A, ∀ t, ‖t‖ ≤ R → |sources w c ν φ t| ≤ A := by
  obtain ⟨W, hW⟩ := (isCompact_closedBall (0 : Pos 3) R).exists_bound_of_continuousOn hw.continuousOn
  refine ⟨(|ν| + W + |2 * c| * K ^ 2) * K, fun t ht => ?_⟩
  have h1 : |w t| ≤ W := hW t (mem_closedBall_zero_iff.2 ht)
  have h2 : |2 * c * φ t ^ 2| ≤ |2 * c| * K ^ 2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hK t) 2) (abs_nonneg _)
  rw [sources, abs_mul]
  have h3 : |ν - w t - 2 * c * φ t ^ 2| ≤ |ν| + W + |2 * c| * K ^ 2 :=
    (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith)) h2)
  exact mul_le_mul h3 (hK t) (abs_nonneg _) ((abs_nonneg _).trans h3)

section Field

variable {w : Pos 3 → ℝ} (hw : Continuous w) {c ν : ℝ} {φ : Pos 3 → ℝ} (h : IsWeakState w c ν φ)
  (hφ : MemLp φ 2 volume) {K : ℝ} (hK : ∀ x, |φ x| ≤ K)
include hw h hφ hK

omit h in
lemma integral_sources {η : Pos 3 → ℝ} (hη : IsTest η) : ∫ x, sources w c ν φ x * η x =
    ν * (∫ x, φ x * η x) - (∫ x, φ x * (w x * η x)) - 2 * (c * ∫ x, φ x ^ 3 * η x) := by
  have cη := hη.smooth.continuous
  have i1 : Integrable fun x => φ x * η x := hφ.integrable_mul hη.memLp
  have m2 : MemLp (fun x => w x * η x) 2 volume :=
    (hw.mul cη).memLp_of_hasCompactSupport hη.support.mul_left
  have i2 : Integrable fun x => φ x * (w x * η x) := hφ.integrable_mul m2
  have i3 : Integrable fun x => φ x ^ 3 * η x :=
    (cη.integrable_of_hasCompactSupport hη.support).bdd_mul (c := K ^ 3) (hφ.aestronglyMeasurable.pow 3)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK x) 3)
  have i4 : Integrable fun x => ν * (φ x * η x) := i1.const_mul ν
  have i5 : Integrable fun x => 2 * (c * (φ x ^ 3 * η x)) := (i3.const_mul c).const_mul 2
  have i6 : Integrable fun x => ν * (φ x * η x) - φ x * (w x * η x) := i4.sub i2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub i4 i2, ← integral_sub i6 i5]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [sources]
  ring

/-- **At almost every point, the state is the field of its sources**, up to a smooth term. -/
lemma ae_eq_field : ∀ᵐ x, φ x = field (sources w c ν φ) x - ∫ t, φ t * rest (x - t) := by
  have hm : AEStronglyMeasurable (sources w c ν φ) volume :=
    ((aestronglyMeasurable_const.sub hw.aestronglyMeasurable).sub
      (aestronglyMeasurable_const.mul (hφ.aestronglyMeasurable.pow 2))).mul hφ.aestronglyMeasurable
  filter_upwards [tendsto_smallBall (hφ.locallyIntegrable (by norm_num))] with x hx
  refine tendsto_nhds_unique hx ?_
  have h1 := (tendsto_field_of_local hm (sources_bounded hw c ν hK) x).sub_const (∫ t, φ t * rest (x - t))
  refine h1.congr fun n => ?_
  have hε := tiny_pos n
  rw [weak_at_source h hφ hε (tiny_le_one n) x, ← integral_sources hw hφ hK ((isTest_source hε).shift x)]
  simp only [source_sub_comm _ x, rest_sub_comm x]

end Field

/-- Integration by parts, with a wave `ψ` that vanishes outside a bounded set. -/
lemma integral_slope_mul' {ψ η : Pos 3 → ℝ} (hψ : IsTest ψ) (hη : ContDiff ℝ 2 η) :
    ∫ x, ∑ a, fderiv ℝ ψ x (Pi.single a 1) * fderiv ℝ η x (Pi.single a 1) = -∫ x, ψ x * lapR η x := by
  have cψ : ContDiff ℝ 1 ψ := hψ.smooth.of_le (by norm_num)
  have c0 : ∀ a, ContDiff ℝ 1 fun x => fderiv ℝ η x (Pi.single a 1) := contDiff_slope hη
  have s1 := hψ.support
  have hG : ∀ a, ∫ x, fderiv ℝ (fun x => ψ x * fderiv ℝ η x (Pi.single a 1)) x (Pi.single a 1) = 0 := fun a =>
    integral_fderiv_zero (cψ.mul (c0 a)) s1.mul_right _
  have e : ∀ a x, fderiv ℝ (fun x => ψ x * fderiv ℝ η x (Pi.single a 1)) x (Pi.single a 1) =
      ψ x * fderiv ℝ (fun y => fderiv ℝ η y (Pi.single a 1)) x (Pi.single a 1) +
        fderiv ℝ ψ x (Pi.single a 1) * fderiv ℝ η x (Pi.single a 1) := fun a x => by
    rw [((cψ.differentiable one_ne_zero x).hasFDerivAt.fun_mul
      ((c0 a).differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have i1 : ∀ a, Integrable fun x => ψ x * fderiv ℝ (fun y => fderiv ℝ η y (Pi.single a 1)) x (Pi.single a 1) :=
    fun a => (cψ.continuous.mul (((c0 a).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport s1.mul_right
  have i2 : ∀ a, Integrable fun x => fderiv ℝ ψ x (Pi.single a 1) * fderiv ℝ η x (Pi.single a 1) := fun a =>
    (((cψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (c0 a).continuous
      ).integrable_of_hasCompactSupport (s1.fderiv_apply ℝ _).mul_right
  rw [integral_finsetSum _ fun a _ => i2 a]
  simp only [lapR, mul_sum]
  rw [integral_finsetSum _ fun a _ => i1 a, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h := hG a
  simp only [e] at h
  rw [integral_add (i1 a) (i2 a)] at h
  linarith

/-- The Laplacian may be moved from the state to a test function. -/
lemma integral_lapR_comm {φ η : Pos 3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hη : IsTest η) :
    ∫ x, φ x * lapR η x = ∫ x, η x * lapR φ x := by
  have h1 := integral_slope_mul (hφ.of_le (by norm_num)) hη
  have h2 := integral_slope_mul' hη hφ
  simp only [mul_comm (fderiv ℝ φ _ _)] at h1
  linarith

/-- A smooth weak solution solves the equation at every point. -/
lemma equation_of_weak {w : Pos 3 → ℝ} (hw : Continuous w) {c ν : ℝ} {φ : Pos 3 → ℝ} (h : IsWeakState w c ν φ)
    (hφ : MemLp φ 2 volume) {K : ℝ} (hK : ∀ x, |φ x| ≤ K) (h2 : ContDiff ℝ 2 φ) (x : Pos 3) :
    lapR φ x + sources w c ν φ x = 0 := by
  have cs : Continuous (sources w c ν φ) := ((continuous_const.sub hw).sub
    (continuous_const.mul (h2.continuous.pow 2))).mul h2.continuous
  have cf : Continuous fun x => lapR φ x + sources w c ν φ x := (continuous_lapR h2).add cs
  have h3 : ∀ᵐ x, lapR φ x + sources w c ν φ x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero cf.locallyIntegrable fun g hg hgc => ?_
    have hη : IsTest g := ⟨contDiff_infty.1 hg 2, hgc⟩
    have i1 : Integrable fun x => g x * lapR φ x :=
      (hg.continuous.mul (continuous_lapR h2)).integrable_of_hasCompactSupport hgc.mul_right
    have i2 : Integrable fun x => sources w c ν φ x * g x :=
      (cs.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
    have e1 := h g hη
    have e2 := integral_sources (c := c) (ν := ν) hw hφ hK hη
    have e3 := integral_lapR_comm h2 hη
    have e4 : ∫ x, g x • (lapR φ x + sources w c ν φ x) =
        (∫ x, g x * lapR φ x) + ∫ x, sources w c ν φ x * g x := by
      rw [← integral_add i1 i2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [smul_eq_mul]
      ring
    rw [e4]
    linarith
  have h4 := Continuous.ae_eq_iff_eq volume cf continuous_const |>.1 h3
  exact congrFun h4 x

/-! ## C. The state is smooth -/

lemma IsWeakState.congr {w : Pos 3 → ℝ} {c ν : ℝ} {φ χ : Pos 3 → ℝ} (h : IsWeakState w c ν φ) (he : φ =ᵐ[volume] χ) :
    IsWeakState w c ν χ := fun η hη => by
  have h1 := h η hη
  have e1 : ∫ x, φ x * lapR η x = ∫ x, χ x * lapR η x :=
    integral_congr_ae (by filter_upwards [he] with x hx; rw [hx])
  have e2 : ∫ x, φ x * (w x * η x) = ∫ x, χ x * (w x * η x) :=
    integral_congr_ae (by filter_upwards [he] with x hx; rw [hx])
  have e3 : ∫ x, φ x ^ 3 * η x = ∫ x, χ x ^ 3 * η x :=
    integral_congr_ae (by filter_upwards [he] with x hx; rw [hx])
  have e4 : ∫ x, φ x * η x = ∫ x, χ x * η x :=
    integral_congr_ae (by filter_upwards [he] with x hx; rw [hx])
  rwa [e1, e2, e3, e4] at h1

/-- A bounded weak solution is equal, at almost every point, to one with two continuous derivatives. -/
theorem exists_smooth_state {w : Pos 3 → ℝ} (hw : ContDiff ℝ 1 w) {c ν : ℝ} {φ : Pos 3 → ℝ}
    (h : IsWeakState w c ν φ) (hφ : MemLp φ 2 volume) {K : ℝ} (hK : ∀ x, 0 ≤ φ x ∧ φ x ≤ K) :
    ∃ u : Pos 3 → ℝ, ContDiff ℝ 2 u ∧ φ =ᵐ[volume] u ∧ ∀ x, 0 ≤ u x ∧ u x ≤ K := by
  have hKa : ∀ x, |φ x| ≤ K := fun x => by rw [abs_of_nonneg (hK x).1]; exact (hK x).2
  have hwc := hw.continuous
  have hl := hφ.locallyIntegrable (by norm_num)
  set u : Pos 3 → ℝ := fun x => field (sources w c ν φ) x - ∫ t, φ t * rest (x - t) with hu
  have hm : AEStronglyMeasurable (sources w c ν φ) volume :=
    ((aestronglyMeasurable_const.sub hwc.aestronglyMeasurable).sub
      (aestronglyMeasurable_const.mul (hφ.aestronglyMeasurable.pow 2))).mul hφ.aestronglyMeasurable
  have hr : ContDiff ℝ 2 fun x => ∫ t, φ t * rest (x - t) := contDiff_smooth_average hl isTest_rest
  have u1 : ContDiff ℝ 1 u :=
    (contDiff_field_one_of_local hm (sources_bounded hwc c ν hKa)).sub (hr.of_le (by norm_num))
  have he : φ =ᵐ[volume] u := ae_eq_field hwc h hφ hKa
  have hs : ContDiff ℝ 1 (sources w c ν u) :=
    ((contDiff_const.sub hw).sub (contDiff_const.mul (u1.pow 2))).mul u1
  have e1 : field (sources w c ν φ) = field (sources w c ν u) := funext fun x => by
    refine integral_congr_ae ?_
    filter_upwards [he] with t ht
    rw [sources, sources, ht]
  have u2 : ContDiff ℝ 2 u := by
    rw [hu, e1]
    exact (contDiff_field_two_of_local hs).sub hr
  refine ⟨u, u2, he, fun x => ⟨?_, ?_⟩⟩
  · have h1 := le_of_ae_le (f := fun x => -u x) u1.continuous.neg isOpen_univ (b := 0) (x := x) (by
      filter_upwards [he] with x hx _
      rw [← hx]
      linarith [(hK x).1]) (Set.mem_univ x)
    linarith
  · exact le_of_ae_le u1.continuous isOpen_univ (by
      filter_upwards [he] with x hx _
      rw [← hx]
      exact (hK x).2) (Set.mem_univ x)

/-- A continuous state that is bounded by the number of atoms nearby goes to zero far away. -/
lemma tendsto_zero_of_nearby {φ : Pos 3 → ℝ} (hc : Continuous φ) (hφ : MemLp φ 2 volume) (h0 : ∀ x, 0 ≤ φ x)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ᵐ x, φ x ≤ K * √(nearby φ x)) : Tendsto φ (cocompact (Pos 3)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := (ε / 2 / (K + 1)) ^ 2 with hδ
  obtain ⟨R, hR⟩ := nearby_small hφ (by positivity : 0 < δ)
  have h1 : ∀ᵐ x, x ∈ {x : Pos 3 | R < ‖x‖} → φ x ≤ ε / 2 := by
    filter_upwards [hK] with x hx hxR
    refine hx.trans ?_
    have h2 : √(nearby φ x) ≤ ε / 2 / (K + 1) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / 2 / (K + 1))]
      exact Real.sqrt_le_sqrt (hR x hxR)
    refine (mul_le_mul_of_nonneg_left h2 hK0).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hU : IsOpen {x : Pos 3 | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [(isCompact_closedBall (0 : Pos 3) R).compl_mem_cocompact] with x hx
  rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 x)]
  linarith [le_of_ae_le hc hU h1 hx]

/-! ## D. The kinetic energy is finite -/

/-- The kinetic energy of a condensate in a trap `w ≥ 0` is finite. -/
lemma IsCondensate.integrable_gradSq {w : Pos 3 → ℝ} (h0 : ∀ x, 0 ≤ w x) {c ν : ℝ} (hc : 0 ≤ c) (hν : 0 ≤ ν)
    {φ : Pos 3 → ℝ} (h : IsCondensate w c ν φ) : Integrable (gradSq fun x => (φ x : ℂ)) := by
  have hφ1 : ContDiff ℝ 1 φ := h.smooth.of_le (by norm_num)
  obtain ⟨C, hC0, hC⟩ := exists_gradSq_cutoff_le
  set ψ : ℝ → Pos 3 → ℂ := fun R x => ((cutoff R x * φ x : ℝ) : ℂ) with hψ
  have hψ1 : ∀ R, ContDiff ℝ 1 (ψ R) := fun R => Complex.ofRealCLM.contDiff.comp ((contDiff_cutoff R).mul hφ1)
  have hψc : ∀ R > 0, HasCompactSupport (ψ R) := fun R hR => (compactSupport_cutoff hR).mono fun x hx => by
    simp only [mem_support] at hx ⊢
    exact fun h => hx (by simp [hψ, h])
  have hn : ∀ R x, ‖ψ R x‖ ^ 2 = φ x ^ 2 * cutoff R x ^ 2 := fun R x => by
    rw [hψ, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have hle : ∀ R x, ‖ψ R x‖ ^ 2 ≤ φ x ^ 2 := fun R x => by
    rw [hn]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (cutoff_nonneg R x) (cutoff_le_one R x))
  have hR : ∀ n : ℕ, (1 : ℝ) ≤ n + 1 := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine integrable_of_limit (F := fun n : ℕ => gradSq (ψ ((n : ℝ) + 1))) (B := C + ν) (fun n => ?_)
    (fun n x => sum_nonneg fun _ _ => sq_nonneg _) (fun n => ?_) (ae_of_all _ fun x => ?_)
  · have h1 := integrable_slopeSq ((contDiff_cutoff ((n : ℝ) + 1)).mul hφ1)
      ((compactSupport_cutoff (by linarith [hR n])).mul_right)
    exact h1.congr (ae_of_all _ fun x =>
      (gradSq_eq_slopeSq (((contDiff_cutoff ((n : ℝ) + 1)).mul hφ1).differentiable one_ne_zero) x).symm)
  · set R := (n : ℝ) + 1 with hRd
    have hR1 : 1 ≤ R := hR n
    have hR0 : 0 < R := by linarith
    have i4 : Integrable fun x => ‖ψ R x‖ ^ 2 := h.integrable_sq.mono'
      ((hψ1 R).continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle R x)
    have hN : ∫ x, ‖ψ R x‖ ^ 2 ≤ 1 := (integral_mono i4 h.integrable_sq (hle R)).trans_eq h.norm
    have h3 : (fun y => (φ y)⁻¹ • ψ R y) = fun y => (cutoff R y : ℂ) := funext fun y => by
      have := (h.pos y).ne'
      rw [hψ, Complex.real_smul, ← Complex.ofReal_mul]
      congr 1
      field_simp
    rw [integral_gradSq_eq h.smooth h.pos (hψ1 R) (hψc R hR0), h3]
    have p1 : ∫ x, φ x ^ 2 * gradSq (fun y => (cutoff R y : ℂ)) x ≤ C := by
      have h4 : ∫ x, φ x ^ 2 * gradSq (fun y => (cutoff R y : ℂ)) x ≤ ∫ x, C * φ x ^ 2 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _)
          (sum_nonneg fun _ _ => sq_nonneg _)) (h.integrable_sq.const_mul C) (ae_of_all _ fun x => ?_)
        simp only
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ((hC R x).trans ?_) (sq_nonneg _)
        exact mul_le_of_le_one_left hC0 (pow_le_one₀ (inv_nonneg.2 hR0.le) (inv_le_one_of_one_le₀ hR1))
      rwa [integral_const_mul, h.norm, mul_one] at h4
    have p2 : -(ν * ∫ x, ‖ψ R x‖ ^ 2) ≤ ∫ x, lapR φ x / φ x * ‖ψ R x‖ ^ 2 := by
      have i5 : Integrable fun x => lapR φ x / φ x * ‖ψ R x‖ ^ 2 := by
        refine (((continuous_lapR h.smooth).div h.smooth.continuous fun x => (h.pos x).ne').mul
          ((hψ1 R).continuous.norm.pow 2)).integrable_of_hasCompactSupport ((hψc R hR0).mono fun x hx => ?_)
        simp only [mem_support] at hx ⊢
        exact fun h => hx (by simp [h])
      rw [← integral_const_mul, ← integral_neg]
      refine integral_mono (i4.const_mul ν).neg i5 fun x => ?_
      have h5 := h.eqn_div x
      have h6 : -ν ≤ lapR φ x / φ x := by
        have := mul_nonneg hc (sq_nonneg (φ x))
        linarith [h0 x]
      have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖ψ R x‖)
      simp only
      linarith
    have p3 := mul_le_mul_of_nonneg_left hN hν
    linarith
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hnN
    have h1 : (fun x => (φ x : ℂ)) =ᶠ[𝓝 x] ψ ((n : ℝ) + 1) := by
      have h2 : ‖x‖ < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hnN
        linarith
      filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds h2)] with y hy
      rw [hψ]
      simp only
      rw [cutoff_eq_one (by linarith [hR n]) (le_of_lt hy), one_mul]
    simp only [gradSq, partialD, h1.fderiv_eq]

/-! ## E. The state exists -/

/-- **The condensate state exists**: in a trap `w ≥ 0` that is continuously differentiable and grows at infinity,
with a repulsion `c ≥ 0`, the equation `-Δφ + wφ + 2cφ³ = νφ` has a solution `φ > 0` with two continuous
derivatives, that holds one atom, goes to zero far away, and has a finite energy. -/
theorem exists_condensate {w : Pos 3 → ℝ} (hw : ContDiff ℝ 1 w) (h0 : ∀ x, 0 ≤ w x)
    (hinf : Tendsto w (cocompact (Pos 3)) atTop) {c : ℝ} (hc : 0 ≤ c) :
    ∃ (φ : Pos 3 → ℝ) (ν : ℝ), IsCondensate w c ν φ ∧ Integrable (gradSq fun x => (φ x : ℂ)) ∧
      Integrable fun x => w x * φ x ^ 2 := by
  obtain ⟨χ, ν, hχ, hpos, hN, hpot, -, hν, hweak⟩ := exists_weak_state hw.continuous h0 hinf hc
  have hweak : IsWeakState w c ν χ := hweak
  obtain ⟨K, hK0, hK⟩ := exists_le_nearby h0 hc hν hweak hχ hpos
  -- cut the state at its bounds
  set φ : Pos 3 → ℝ := fun x => min (max (χ x) 0) K with hφ
  have e1 : χ =ᵐ[volume] φ := by
    filter_upwards [hpos, hK] with x h1 h2
    have h3 : √(nearby χ x) ≤ 1 := Real.sqrt_le_one.2 ((nearby_le hχ x).trans_eq hN)
    rw [hφ]
    simp only
    rw [max_eq_left h1, min_eq_left (h2.trans (mul_le_of_le_one_right hK0 h3))]
  obtain ⟨u, u2, e2, hu⟩ := exists_smooth_state hw (hweak.congr e1) (hχ.ae_eq e1) (K := K)
    fun x => ⟨le_min (le_max_right _ _) hK0, min_le_right _ _⟩
  have e : χ =ᵐ[volume] u := e1.trans e2
  have huL := hχ.ae_eq e
  have huK : ∀ x, |u x| ≤ K := fun x => by rw [abs_of_nonneg (hu x).1]; exact (hu x).2
  have hun : ∫ x, u x ^ 2 = 1 := by
    rw [← hN]
    exact integral_congr_ae (by filter_upwards [e] with x hx; rw [hx])
  have hnear : ∀ x, nearby χ x = nearby u x := fun x =>
    integral_congr_ae (by filter_upwards [ae_restrict_of_ae e] with t ht; rw [ht])
  have heq := equation_of_weak hw.continuous (hweak.congr e) huL huK u2
  have hstate : IsCondensate w c ν u :=
    { smooth := u2
      potential := hw.continuous
      pos := by
        refine pos_of_equation u2 (fun x => (hu x).1) (q := fun x => w x + 2 * c * u x ^ 2 - ν)
          ((hw.continuous.add (continuous_const.mul (u2.continuous.pow 2))).sub continuous_const) (fun x => ?_) ?_
        · have := heq x
          rw [sources] at this
          linear_combination this
        · by_contra hz
          push Not at hz
          simp [hz] at hun
      eqn := fun x => by
        have := heq x
        rw [sources] at this
        linear_combination -this
      norm := hun
      decay := tendsto_zero_of_nearby u2.continuous huL (fun x => (hu x).1) hK0 (by
        filter_upwards [hK, e] with x h1 h2
        rw [← h2, ← hnear]
        exact h1) }
  exact ⟨u, ν, hstate, hstate.integrable_gradSq h0 hc hν,
    hpot.congr (by filter_upwards [e] with x hx; rw [hx])⟩

end PhyslibColdAtoms.DiluteGas
