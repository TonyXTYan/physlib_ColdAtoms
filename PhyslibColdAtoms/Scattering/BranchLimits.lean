/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HaloContrast
import PhyslibColdAtoms.Scattering.NearlyIsotropic

/-!
# Bell tests with waves that settle

## Overview

The correlations of `PacketBell` depend on the two branches only through their overlap and their
weight, so they are continuous in the mean square. This file has the two limits that a Bell test after a
collision needs: branches that settle at late times, and selections that become small.

## Key results

* `packetCorr_splitter_eq` : the correlation is `-2 Re(e^{-i(φ_A + φ_B)} ⟨u, w⟩)/(⟨u, u⟩ + ⟨w, w⟩)`.
* `tendsto_packetCorr`, `tendsto_bellS` : **if the two branches settle, so does every correlation**.
* `tendsto_visibility_ball` : **small selections**: the contrast tends to that of two sharp momenta.
* `visibility_total` : a total momentum whose amplitude is a common factor of both branches does not
  matter.

## Hypotheses

Ideal pulses, as in `PacketBell`. The branches are square integrable; for small selections they are
continuous.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped Topology ComplexConjugate

section Limits

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {u w : X → ℂ}

/-- The correlation for ideal pulses, from the overlap and the weight alone. -/
theorem packetCorr_splitter_eq (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) (h0 : 0 < branchWeight ν u w) (φA φB : ℝ) :
    packetCorr ν (fun _ => splitter φA) (fun _ => splitter φB) u w =
      -(2 * (ph (-(φA + φB)) * branchOverlap ν u w).re / branchWeight ν u w) := by
  have h1 : (ph (-(φA + φB)) * branchOverlap ν u w).re =
      ‖branchOverlap ν u w‖ * Real.cos (φA + φB - branchPhase ν u w) := by
    rw [branchOverlap_eq, mul_left_comm, ← ph_add, Complex.re_ofReal_mul, ph_re, norm_mul, norm_ph,
      mul_one, Complex.norm_real, norm_norm, ← Real.cos_neg]
    congr 2
    ring
  rw [packetCorr_splitter hu hw h0, h1, visibility]
  ring

lemma branchOverlap_eq_inner (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) :
    branchOverlap ν u w = inner ℂ (hu.toLp u) (hw.toLp w) := by
  rw [L2.inner_def, branchOverlap]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hw.coeFn_toLp] with x a b
  rw [a, b, RCLike.inner_apply, mul_comm]

lemma branchWeight_eq_norm (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) :
    branchWeight ν u w = ‖hu.toLp u‖ ^ 2 + ‖hw.toLp w‖ ^ 2 := by
  rw [norm_sq_toLp, norm_sq_toLp, branchWeight,
    integral_add (hu.integrable_norm_pow two_ne_zero) (hw.integrable_norm_pow two_ne_zero)]

lemma tendsto_toLp {ι : Type*} {T : Filter ι} {f : ι → X → ℂ} (hf : ∀ t, MemLp (f t) 2 ν) (hu : MemLp u 2 ν)
    (h : Tendsto (fun t => ∫ x, ‖f t x - u x‖ ^ 2 ∂ν) T (𝓝 0)) :
    Tendsto (fun t => (hf t).toLp (f t)) T (𝓝 (hu.toLp u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := h.sqrt
  rw [Real.sqrt_zero] at h1
  refine h1.congr fun t => ?_
  rw [← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp ((hf t).sub hu)]
  rfl

variable {ι : Type*} {T : Filter ι} {f g : ι → X → ℂ} (hf : ∀ t, MemLp (f t) 2 ν) (hg : ∀ t, MemLp (g t) 2 ν)
  (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) (h1 : Tendsto (fun t => ∫ x, ‖f t x - u x‖ ^ 2 ∂ν) T (𝓝 0))
  (h2 : Tendsto (fun t => ∫ x, ‖g t x - w x‖ ^ 2 ∂ν) T (𝓝 0))
include hf hg hu hw h1 h2

lemma tendsto_overlap_weight : Tendsto (fun t => branchOverlap ν (f t) (g t)) T (𝓝 (branchOverlap ν u w)) ∧
    Tendsto (fun t => branchWeight ν (f t) (g t)) T (𝓝 (branchWeight ν u w)) := by
  have a := tendsto_toLp hf hu h1
  have b := tendsto_toLp hg hw h2
  constructor
  · rw [branchOverlap_eq_inner hu hw]
    exact (a.inner b).congr fun t => (branchOverlap_eq_inner (hf t) (hg t)).symm
  · rw [branchWeight_eq_norm hu hw]
    exact ((a.norm.pow 2).add (b.norm.pow 2)).congr fun t => (branchWeight_eq_norm (hf t) (hg t)).symm

/-- **If the two branches settle in the mean square, so does the correlation** for any laser phases. -/
theorem tendsto_packetCorr (h0 : 0 < branchWeight ν u w) (φA φB : ℝ) :
    Tendsto (fun t => packetCorr ν (fun _ => splitter φA) (fun _ => splitter φB) (f t) (g t)) T
      (𝓝 (packetCorr ν (fun _ => splitter φA) (fun _ => splitter φB) u w)) := by
  obtain ⟨a, b⟩ := tendsto_overlap_weight hf hg hu hw h1 h2
  rw [packetCorr_splitter_eq hu hw h0]
  have c := ((((Complex.continuous_re.tendsto _).comp (a.const_mul (ph (-(φA + φB))))).const_mul 2).div b h0.ne').neg
  refine c.congr' ?_
  filter_upwards [b.eventually (lt_mem_nhds h0)] with t ht
  exact (packetCorr_splitter_eq (hf t) (hg t) ht φA φB).symm

/-- The CHSH value settles too, for any four laser phases. -/
theorem tendsto_bellS (h0 : 0 < branchWeight ν u w) (a₀ a₁ b₀ b₁ : ℝ) :
    Tendsto (fun t => bellS (fun φA φB => packetCorr ν (fun _ => splitter φA) (fun _ => splitter φB) (f t) (g t))
      a₀ a₁ b₀ b₁) T
      (𝓝 (bellS (fun φA φB => packetCorr ν (fun _ => splitter φA) (fun _ => splitter φB) u w) a₀ a₁ b₀ b₁)) := by
  have h := fun φA φB => tendsto_packetCorr hf hg hu hw h1 h2 h0 φA φB
  simp only [bellS]
  exact (((h _ _).add (h _ _)).add (h _ _)).sub (h _ _)

end Limits

/-! ## B. Small selections -/

lemma tendsto_average_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : Space3 → E}
    (hg : Continuous g) :
    Tendsto (fun η : ℝ => (volume.real (Metric.ball (0 : Space3) η))⁻¹ • ∫ x in Metric.ball (0 : Space3) η, g x)
      (𝓝[>] 0) (𝓝 (g 0)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨r, hr, hb⟩ := Metric.continuous_iff.1 hg 0 (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hr] with η hη
  have hv : 0 < volume.real (Metric.ball (0 : Space3) η) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hη.1).ne' measure_ball_lt_top.ne
  have hi : IntegrableOn g (Metric.ball (0 : Space3) η) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space3) η)).mono_set Metric.ball_subset_closedBall
  have e1 : ∫ x in Metric.ball (0 : Space3) η, (g x - g 0) =
      (∫ x in Metric.ball (0 : Space3) η, g x) - volume.real (Metric.ball (0 : Space3) η) • g 0 := by
    rw [integral_sub hi (integrableOn_const measure_ball_lt_top.ne), setIntegral_const]
  have e2 : (volume.real (Metric.ball (0 : Space3) η))⁻¹ • (∫ x in Metric.ball (0 : Space3) η, g x) - g 0 =
      (volume.real (Metric.ball (0 : Space3) η))⁻¹ • ∫ x in Metric.ball (0 : Space3) η, (g x - g 0) := by
    rw [e1, smul_sub, smul_smul, inv_mul_cancel₀ hv.ne', one_smul]
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure Space3)) (s := Metric.ball (0 : Space3) η)
    (f := fun x => g x - g 0) (C := ε / 2) measure_ball_lt_top fun x hx => by
      rw [← dist_eq_norm]
      exact (hb x (lt_trans (Metric.mem_ball.1 hx) hη.2)).le
  rw [dist_eq_norm, e2, norm_smul, norm_inv, Real.norm_of_nonneg hv.le, inv_mul_lt_iff₀ hv]
  refine h3.trans_lt ?_
  rw [mul_comm]
  exact mul_lt_mul_of_pos_left (half_lt_self hε) hv

lemma eventually_weight_pos {u w : Space3 → ℂ} (hu : Continuous u) (hw : Continuous w)
    (h0 : 0 < ‖u 0‖ ^ 2 + ‖w 0‖ ^ 2) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < branchWeight (volume.restrict (Metric.ball (0 : Space3) η)) u w := by
  have b := tendsto_average_ball (g := fun x => ‖u x‖ ^ 2 + ‖w x‖ ^ 2) ((hu.norm.pow 2).add (hw.norm.pow 2))
  filter_upwards [b.eventually (lt_mem_nhds h0), self_mem_nhdsWithin] with η h1 hη
  have hv : 0 < volume.real (Metric.ball (0 : Space3) η) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hη).ne' measure_ball_lt_top.ne
  rw [smul_eq_mul] at h1
  exact pos_of_mul_pos_right h1 (inv_nonneg.2 hv.le)

/-- **Small selections**: if the selections shrink, the contrast tends to that of two sharp momenta. -/
theorem tendsto_visibility_ball {u w : Space3 → ℂ} (hu : Continuous u) (hw : Continuous w)
    (h0 : 0 < ‖u 0‖ ^ 2 + ‖w 0‖ ^ 2) :
    Tendsto (fun η : ℝ => visibility (volume.restrict (Metric.ball (0 : Space3) η)) u w) (𝓝[>] 0)
      (𝓝 (visibility (Measure.dirac ()) (fun _ => u 0) fun _ => w 0)) := by
  have a := tendsto_average_ball (g := fun x => conj (u x) * w x) ((Complex.continuous_conj.comp hu).mul hw)
  have b := tendsto_average_ball (g := fun x => ‖u x‖ ^ 2 + ‖w x‖ ^ 2) ((hu.norm.pow 2).add (hw.norm.pow 2))
  have c := (a.norm.const_mul 2).div b h0.ne'
  have e1 : visibility (Measure.dirac ()) (fun _ => u 0) (fun _ => w 0) =
      2 * ‖conj (u 0) * w 0‖ / (‖u 0‖ ^ 2 + ‖w 0‖ ^ 2) := by
    rw [visibility, branchOverlap, branchWeight, integral_dirac, integral_dirac]
  rw [e1]
  refine c.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hv : 0 < volume.real (Metric.ball (0 : Space3) η) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hη).ne' measure_ball_lt_top.ne
  simp only [Pi.div_apply]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hv.le, visibility, branchOverlap, branchWeight, smul_eq_mul,
    mul_left_comm, mul_div_mul_left _ _ (inv_ne_zero hv.ne')]

/-! ## C. The total momentum -/

/-- **A total momentum `P` does not matter if the wave is a product** of any amplitude `g(P)` and a wave of the
relative motion: the pulses move the two atoms of a pair by opposite momenta, so both branches have the same
factor `g`. If the branches depend on `P` in other ways, use `visibility_ge_of_slices`. -/
theorem visibility_total {Λ X : Type*} [MeasurableSpace Λ] [MeasurableSpace X] {ρ : Measure Λ} {ν : Measure X}
    [SFinite ρ] [SFinite ν] {g : Λ → ℂ} (hg : ∫ l, ‖g l‖ ^ 2 ∂ρ ≠ 0) (u w : X → ℂ) :
    visibility (ρ.prod ν) (fun y => g y.1 * u y.2) (fun y => g y.1 * w y.2) = visibility ν u w := by
  have e1 : branchOverlap (ρ.prod ν) (fun y => g y.1 * u y.2) (fun y => g y.1 * w y.2) =
      ((∫ l, ‖g l‖ ^ 2 ∂ρ : ℝ) : ℂ) * branchOverlap ν u w := by
    rw [branchOverlap, branchOverlap, ← integral_complex_ofReal, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [map_mul, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have e2 : branchWeight (ρ.prod ν) (fun y => g y.1 * u y.2) (fun y => g y.1 * w y.2) =
      (∫ l, ‖g l‖ ^ 2 ∂ρ) * branchWeight ν u w := by
    rw [branchWeight, branchWeight, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [norm_mul, norm_mul]
    ring
  have h0 : 0 ≤ ∫ l, ‖g l‖ ^ 2 ∂ρ := integral_nonneg fun l => sq_nonneg _
  rw [visibility, visibility, e1, e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, mul_left_comm,
    mul_div_mul_left _ _ hg]

end PhyslibColdAtoms.Scattering
