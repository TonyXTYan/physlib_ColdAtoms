/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HigherWaves

/-!
# A finite wave number and detector efficiencies for the hard sphere

## Overview

Two distinguishable atoms scatter off a hard core of radius `R`. For `0 < kR ≤ 1/2` the s-wave
has magnitude at least `23R/24`. Together all higher waves contribute at most `9R/32` in each
direction. Thus both selected branches have positive weight and neither amplitude is more than
twice the other in magnitude. This gives contrast at least `4/5` even at the upper end of the range.

## Key results

* `hardSphere_visibility` gives the contrast for the full partial-wave series.
* `hardSphere_chsh_with_loss` gives `S > 2` for any two directions at 95% efficiency with the
  laser phases matched to the amplitudes.
* `hardSphere_transverse` fixes `R = 1`, `k = 1/2`, a beam along the third axis and disjoint
  caps of chord radius `1/4` around the other two axes. Reflection pairs the directions in the
  two caps and preserves solid angle. At 85% efficiency the settings `(0, π/2)` and
  `(3π/4, 5π/4)` give `S > 2` after integration over the cap.
* `hardSphere_transverse_free` keeps these settings at every free flight time.
  `hardSphere_transverse_flight` allows a relative phase error of up to a quarter radian
  at each direction in the cap.

## Hypotheses

The model prepares one pair in two selected branches before the settings are chosen. The wave
number is sharp. For the caps each ideal local splitter mixes corresponding modes related by a
reflection, with the same phase throughout. A single fixed momentum kick need not implement this
operation. Detection is independent with the same efficiency for both outcomes and settings.
A missing atom scores `+1`, so all trials of this prepared pair are kept. The flight starts
with the prepared outgoing amplitudes. This gives no preparation rate per incoming pair or
bound on how long the scattering takes to settle.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg

/-- Two sharp branches have visibility at least `4/5` if both amplitudes are within a third of a
common nonzero amplitude in every direction. -/
theorem visibility_four_fifths {F : Direction → ℂ} {f₀ : ℂ} {ε : ℝ}
    (hF : ∀ n, ‖F n - f₀‖ ≤ ε) (h₀ : 0 < ‖f₀‖) (hε : 3 * ε ≤ ‖f₀‖) (n n' : Direction) :
    4 / 5 ≤ visibility (Measure.dirac ()) (fun _ => F n) (fun _ => F n') := by
  have hf : ε < ‖f₀‖ := by linarith
  have bound : ∀ i j, ‖F i‖ ≤ 2 * ‖F j‖ := by
    intro i j
    linarith [norm_le_norm_add_norm_sub' (F i) f₀, hF i, (norm_pos_of_close hF hf j).1]
  have h := (norm_pos_of_close hF hf n).2
  rw [visibility, branchOverlap, branchWeight, integral_dirac, integral_dirac, norm_mul,
    RCLike.norm_conj, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr (bound n n')) (sub_nonneg.mpr (bound n' n))]

/-- For `kR ≤ 1/2` the s-wave of the hard sphere has magnitude at least `23R/24`. -/
theorem hardSphere_amplitude_lower {R k : ℝ} (hR : 0 < R) (hk : 0 < k) (h : k * R ≤ 1 / 2) :
    23 / 24 * R ≤ ‖(hardSphere R hR.le).amplitude k‖ := by
  have hs := hardSphere_crossSection hR.le k
  rw [ShortRange.crossSection] at hs
  have he := mul_left_cancel₀ (show 4 * Real.pi ≠ 0 by positivity) hs
  have hp : 0 < k * R := by positivity
  have hx : (k * R) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hp.le h 2
  have hl : 23 / 24 * R ≤ Real.sin (k * R) / k := by
    rw [le_div_iff₀ hk]
    nlinarith [Real.sin_gt_sub_cube hp, mul_le_mul_of_nonneg_left hx hp.le]
  exact hl.trans (le_of_sq_le_sq (le_of_eq he.symm) (norm_nonneg _))

/-- The error from **all** waves above the s-wave is less than a third of its magnitude. -/
theorem hardSphere_close {R k : ℝ} (hR : 0 < R) (hk : 0 < k) (h : k * R ≤ 1 / 2)
    {e : Space3} (he : ‖e‖ = 1) (n : Direction) :
    ‖(hardSphere R hR.le).fullAmplitude k e n - (hardSphere R hR.le).amplitude k‖ ≤
      9 / 32 * R := by
  have h1 : k * R ≤ 1 := by linarith
  have h2 := ShortRange.norm_sub_sWave_le (S := hardSphere R hR.le) hk hR h1 he
    (fun _ hl => hardSphere_growsAtEdge hR.le hl hk.le h1) n
  rw [hardSphere_range] at h2
  have hx := pow_le_pow_left₀ (mul_pos hk hR).le h 2
  linarith [mul_le_mul_of_nonneg_left hx hR.le]

/-- Positive selected weight and contrast for **every** pair of directions. The measurement
uses distinct modes. No conditions on uncomputed partial waves remain. -/
theorem hardSphere_visibility {R k : ℝ} (hR : 0 < R) (hk : 0 < k) (h : k * R ≤ 1 / 2)
    {e : Space3} (he : ‖e‖ = 1) (n n' : Direction) :
    let F := (hardSphere R hR.le).fullAmplitude k e
    0 < branchWeight (Measure.dirac ()) (fun _ => F n) (fun _ => F n') ∧
    4 / 5 ≤ visibility (Measure.dirac ()) (fun _ => F n) (fun _ => F n') := by
  have ha := hardSphere_amplitude_lower hR hk h
  have hc := hardSphere_close hR hk h he
  exact ⟨branchWeight_pos_of_close hc (by linarith) n n',
    visibility_four_fifths hc (by linarith) (by linarith) n n'⟩

/-- CHSH for two selected branches with unresolved labels integrated over `ν`. Each detector
has efficiency `η` and returns `+1` for a missed atom. -/
noncomputable def packetTrialS {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (u w : X → ℂ) (η α : ℝ) : ℝ :=
  bellS (fun a b => trialCorr η η 1
    (packetTable ν (fun _ => splitter a) (fun _ => splitter b) u w))
    α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)

/-- A phase mismatch reduces the contribution of the detected pairs by its cosine. -/
theorem packetTrialS_phase {X : Type*} [MeasurableSpace X] {ν : Measure X} {u w : X → ℂ}
    (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) (hP : 0 < branchWeight ν u w) (η α : ℝ) :
    packetTrialS ν u w η α =
      η ^ 2 * visibility ν u w * (2 * Real.sqrt 2 * Real.cos (α - branchPhase ν u w)) +
        2 * (1 - η) ^ 2 := by
  have E : ∀ a b, trialCorr η η 1 (packetTable ν (fun _ => splitter a) (fun _ => splitter b) u w) =
      η ^ 2 * visibility ν u w * -Real.cos (a + b - branchPhase ν u w) + (1 - η) ^ 2 := by
    intro a b
    have hc := packetCorr_splitter hu hw hP a b
    rw [packetCorr] at hc
    rw [trialCorr_eq, hc, sum_packetTable hu hw hP]
    simp only [packetTable_splitter hu hw hP, Fin.sum_univ_two, Fin.isValue, ite_true, zero_ne_one,
      one_ne_zero, ite_false]
    ring
  unfold packetTrialS
  rw [show (fun a b => trialCorr η η 1
        (packetTable ν (fun _ => splitter a) (fun _ => splitter b) u w)) =
      (fun a b => η ^ 2 * visibility ν u w * -Real.cos (a + b - branchPhase ν u w) +
        (1 - η) ^ 2) from funext (fun a => funext (E a)), bellS_affine]
  have a : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  have b : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  simp only [bellS, a, b, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add,
    Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  ring

/-- The detected pairs contribute `2√2 η² 𝒱` and the pairs missed on both sides contribute
`2(1 - η)²` when the first phase matches the phase of the overlap. -/
theorem packetTrialS_eq {X : Type*} [MeasurableSpace X] {ν : Measure X} {u w : X → ℂ}
    (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) (hP : 0 < branchWeight ν u w) (η : ℝ) :
    packetTrialS ν u w η (branchPhase ν u w) =
      η ^ 2 * visibility ν u w * (2 * Real.sqrt 2) + 2 * (1 - η) ^ 2 := by
  rw [packetTrialS_phase hu hw hP, sub_self, Real.cos_zero, mul_one]

/-- At 85% efficiency no retuning is needed when the branches differ only by phases
of at most a quarter radian. The in-phase part of the overlap retains at least `31/32`. -/
theorem packetTrialS_dephased {X : Type*} [MeasurableSpace X] {ν : Measure X} {u : X → ℂ}
    (hu : MemLp u 2 ν) (hP : 0 < branchWeight ν u u) {θ : X → ℝ} (mθ : Measurable θ)
    (hθ : ∀ᵐ x ∂ν, |θ x| ≤ 1 / 4) :
    2 < packetTrialS ν u (fun x => ph (θ x) * u x) (17 / 20) 0 := by
  let w := fun x => ph (θ x) * u x
  have mp : Measurable fun x => ph (θ x) := by unfold ph; fun_prop
  have hw : MemLp w 2 ν :=
    hu.of_le (mp.aestronglyMeasurable.mul hu.aestronglyMeasurable) (ae_of_all _ fun x => by
      simp only [w, norm_mul, norm_ph, one_mul, le_refl])
  have hp : 0 < branchWeight ν u w := by
    simpa only [branchWeight, w, norm_mul, norm_ph, one_mul] using hP
  have hV : 31 / 32 ≤ visibility ν u w * Real.cos (branchPhase ν u w) := by
    rw [visibility, branchPhase, div_mul_eq_mul_div, mul_assoc, Complex.norm_mul_cos_arg,
      le_div_iff₀ hp, branchWeight, branchOverlap]
    have hr := integral_re (integrable_overlap hu hw)
    simp only [RCLike.re_eq_complex_re] at hr
    rw [← hr, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae ((integrable_weight hu hw).const_mul _)
      ((integrable_overlap hu hw).re.const_mul _) ?_
    filter_upwards [hθ] with x hx
    have hc : 31 / 32 ≤ Real.cos (θ x) := by
      apply le_trans _ Real.one_sub_sq_div_two_le_cos
      nlinarith [sq_le_sq.mpr (hx.trans (le_abs_self _))]
    simp only [w, norm_mul, norm_ph, one_mul, mul_left_comm _ (ph _),
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.re_mul_ofReal, ph_re]
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u x‖)]
  rw [packetTrialS_phase hu hw hp, zero_sub, Real.cos_neg]
  have hr : (7 : ℝ) / 5 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith [mul_le_mul_of_nonneg_right hV (Real.sqrt_nonneg 2)]

/-- **A finite wave-number band** with all partial waves. At 95% detection efficiency and
matched phases, two distinct selected modes give `S > 2`. -/
theorem hardSphere_chsh_with_loss {R k : ℝ} (hR : 0 < R) (hk : 0 < k) (h : k * R ≤ 1 / 2)
    {e : Space3} (he : ‖e‖ = 1) (n n' : Direction) :
    let F := (hardSphere R hR.le).fullAmplitude k e
    2 < packetTrialS (Measure.dirac ()) (fun _ => F n) (fun _ => F n') (19 / 20)
      (branchPhase (Measure.dirac ()) (fun _ => F n) (fun _ => F n')) := by
  dsimp only
  obtain ⟨hP, hV⟩ := hardSphere_visibility hR hk h he n n'
  rw [packetTrialS_eq (memLp_const _) (memLp_const _) hP]
  have hr : (7 : ℝ) / 5 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith [mul_le_mul_of_nonneg_right hV (Real.sqrt_nonneg 2)]

/-- One of the three coordinate axes as a direction on the halo. -/
noncomputable def haloAxis (i : Fin 3) : Direction :=
  ⟨EuclideanSpace.basisFun (Fin 3) ℝ i, by
    rw [Metric.mem_sphere, dist_zero_right, OrthonormalBasis.norm_eq_one]⟩

/-- Reflection in the plane `x = y`. -/
noncomputable def swapTransverse : Space3 ≃ₗᵢ[ℝ] Space3 :=
  (ℝ ∙ ((haloAxis 0 : Space3) - (haloAxis 1 : Space3)))ᗮ.reflection

/-- The reflection exchanges the two caps without changing the measure of any selection. -/
theorem transverse_caps :
    let A := Metric.ball (haloAxis 0) (1 / 4)
    let B := Metric.ball (haloAxis 1) (1 / 4)
    Disjoint A B ∧ turn swapTransverse ⁻¹' B = A ∧
    MeasurePreserving (turn swapTransverse) (solidAngle.restrict A) (solidAngle.restrict B) := by
  intro A B
  have hx : swapTransverse (haloAxis 0) = (haloAxis 1 : Space3) :=
    Submodule.reflection_sub (by simp)
  have ht : turn swapTransverse (haloAxis 0) = haloAxis 1 := Subtype.ext hx
  have pre : turn swapTransverse ⁻¹' B = A := by
    ext n
    change dist (turn swapTransverse n) (haloAxis 1) < 1 / 4 ↔ dist n (haloAxis 0) < 1 / 4
    rw [← ht, Subtype.dist_eq, coe_turn, coe_turn, LinearIsometryEquiv.dist_map, Subtype.dist_eq]
  refine ⟨Metric.ball_disjoint_ball ?_, pre, ?_⟩
  · have hxy : inner ℝ (haloAxis 0 : Space3) (haloAxis 1 : Space3) = 0 := by
      change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ 0) _ = _
      rw [EuclideanSpace.basisFun_inner]
      norm_num [haloAxis, PiLp.single_apply]
    rw [Subtype.dist_eq, dist_eq_norm]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real, hxy]
    norm_num
  · have h := (measurePreserving_turn swapTransverse).restrict_preimage
      (show MeasurableSet B from measurableSet_ball)
    rw [pre] at h
    exact h

/-- Reflection fixes the beam and leaves every partial wave unchanged. -/
theorem fullAmplitude_transverse (S : ShortRange) (k : ℝ) :
    S.fullAmplitude k (haloAxis 2) ∘ turn swapTransverse = S.fullAmplitude k (haloAxis 2) := by
  have hz : swapTransverse (haloAxis 2) = (haloAxis 2 : Space3) := by
    rw [swapTransverse, Submodule.reflection_eq_self_iff,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left]
    change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ 0) _ -
      inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ 1) _ = _
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner]
    norm_num [haloAxis, PiLp.single_apply]
  funext n
  have he : inner ℝ (turn swapTransverse n : Space3) (haloAxis 2 : Space3) =
      inner ℝ (n : Space3) (haloAxis 2 : Space3) := by
    rw [coe_turn, ← hz, swapTransverse.inner_map_map, hz]
  simp only [Function.comp_apply, ShortRange.fullAmplitude, ShortRange.waveOf, he]

/-- **Flight with a frequency mismatch.** The prepared pair accumulates phases at rates `ω`
and `ω + δω n` in the modes paired by reflection. A quarter radian of relative drift across
each pair of modes is tolerable at 85% efficiency without changing the settings. -/
theorem hardSphere_transverse_flight (t ω : ℝ) {δω : Direction → ℝ} (hm : Measurable δω)
    (hd : ∀ n ∈ Metric.ball (haloAxis 0) (1 / 4), |t| * |δω n| ≤ 1 / 4) :
    let F := (hardSphere 1 (by norm_num)).fullAmplitude (1 / 2) (haloAxis 2)
    let ν := solidAngle.restrict (Metric.ball (haloAxis 0) (1 / 4))
    let u := fun n => ph (-(t * ω)) * F n
    let w := fun n => ph (-(t * (ω + δω n))) * F (turn swapTransverse n)
    0 < branchWeight ν u w ∧ 2 < packetTrialS ν u w (17 / 20) 0 := by
  intro F ν u w
  have he : ‖(haloAxis 2 : Space3)‖ = 1 := by simp
  have hc : Continuous F := ShortRange.continuous_fullAmplitude (m := 0)
    (S := hardSphere 1 (by norm_num)) (k := 1 / 2) (by norm_num) (by simp) (by norm_num) he
    (fun _ hl => hardSphere_growsAtEdge _ hl (by norm_num) (by norm_num))
  have hu : MemLp F 2 ν := hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hpos : ∀ n, 0 < ‖F n‖ := by
    intro n
    have ha := hardSphere_amplitude_lower (R := 1) (k := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    exact (norm_pos_of_close (hardSphere_close (R := 1) (k := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) he) (by linarith) n).2
  have hp : 0 < branchWeight ν F F := by
    have : solidAngle.IsOpenPosMeasure :=
      inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure Space3).toSphere)
    rw [branchWeight, integral_pos_iff_support_of_nonneg (fun n => by positivity)
      (integrable_weight hu hu)]
    rw [Function.support_eq_univ (fun n => by have := hpos n; positivity),
      Measure.restrict_apply_univ]
    exact Metric.measure_ball_pos _ _ (by norm_num)
  have hsym : F ∘ turn swapTransverse = F := fullAmplitude_transverse _ _
  have hw : w = fun n => ph (-(t * δω n)) * u n := by
    funext n
    have hn : F (turn swapTransverse n) = F n := congrFun hsym n
    simp only [w, u, hn, show -(t * (ω + δω n)) = -(t * δω n) + -(t * ω) by ring,
      ph_add, mul_assoc]
  have hu' : MemLp u 2 ν := hu.const_mul _
  have hp' : 0 < branchWeight ν u u := by
    simpa only [branchWeight, u, norm_mul, norm_ph, one_mul] using hp
  rw [hw]
  refine ⟨by simpa only [branchWeight, norm_mul, norm_ph, one_mul] using hp',
    packetTrialS_dephased hu' hp' (by fun_prop) ?_⟩
  filter_upwards [ae_restrict_mem (μ := solidAngle)
    (s := Metric.ball (haloAxis 0) (1 / 4)) measurableSet_ball] with n hn
  rw [abs_neg, abs_mul]
  exact hd n hn

/-- **Any free flight time.** With kinetic angular frequency `c ‖k‖²`, the reflected
wave vectors have the same energy. Time starts when the outgoing pair has been prepared.
This gives no bound on the time taken for scattering to settle. -/
theorem hardSphere_transverse_free (t c : ℝ) :
    let F := (hardSphere 1 (by norm_num)).fullAmplitude (1 / 2) (haloAxis 2)
    let ν := solidAngle.restrict (Metric.ball (haloAxis 0) (1 / 4))
    let G := fun n : Direction => ph (-(t * (c * ‖(1 / 2 : ℝ) • (n : Space3)‖ ^ 2))) * F n
    0 < branchWeight ν G (G ∘ turn swapTransverse) ∧
    2 < packetTrialS ν G (G ∘ turn swapTransverse) (17 / 20) 0 := by
  have hnorm (n : Direction) : ‖(1 / 2 : ℝ) • (n : Space3)‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    simp
  simpa only [Function.comp_def, hnorm, add_zero] using
    hardSphere_transverse_flight t (c * (1 / 2) ^ 2) (δω := fun _ => 0)
      measurable_const (by intro n hn; simp)

/-- **Finite angular aperture and fixed settings.** For a unit hard sphere at `k = 1/2`, prepare
the pair in the two caps of `transverse_caps`. Under ideal reflected-mode mixing, unresolved
angle within the cap costs no contrast. Both positive weight and `S > 2` at 85% efficiency are
conclusions. -/
theorem hardSphere_transverse :
    let F := (hardSphere 1 (by norm_num)).fullAmplitude (1 / 2) (haloAxis 2)
    let ν := solidAngle.restrict (Metric.ball (haloAxis 0) (1 / 4))
    0 < branchWeight ν F (F ∘ turn swapTransverse) ∧
    2 < packetTrialS ν F (F ∘ turn swapTransverse) (17 / 20) 0 := by
  simpa only [zero_mul, neg_zero, ph_zero, one_mul] using hardSphere_transverse_free 0 1

end PhyslibColdAtoms.Scattering
