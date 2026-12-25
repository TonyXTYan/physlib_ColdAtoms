/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PairMomentum

/-!
# The Bell test on a pair with correlated total and relative momentum

## Overview

At low energy the scattered atoms have the same amplitude in all directions, whatever the total momentum `P` is. So the
two branches of a Bell test stay equal for each `P`, and a correlation of `P` with the relative momentum costs nothing by itself.
What is left is the beam: its atoms in the two directions count with their number for all `P` together.

## Key results

* `visibility_ge_of_common` : two branches that differ from a common one by the fraction `ε` have the contrast
  `1 - 2ε²/(1 - ε)²` or more.
* `IsPairWave` : the wave `φ(P, K)` of a pair.
* `LongTail.pair_chsh_small` : small selections in two directions, for any pair wave.
* `SixTail.pair_chsh_near_max` : **a slow pair gives `S > 2√2 (1 - 2β²/(1 - β)²) - δ`**, with the share `β` of the beam.

## Hypotheses

Those of `PairMomentum`. For the last result the potential fulfils `SixTail`, the scattering length is not zero, there is no
resonance at zero energy (`outerSin 0 ≠ 0`), and the beam does not cancel in the sum over its directions.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped Topology ENNReal ComplexConjugate

/-! ## A. The two selections and a common amplitude -/

/-- **Two branches near a common one**: if both differ from `g` by at most the fraction `ε` in the mean square, the
contrast is at least `1 - 2ε²/(1 - ε)²`. -/
theorem visibility_ge_of_common {Λ : Type*} [MeasurableSpace Λ] {ρ : Measure Λ} {u w g : Λ → ℂ} (hu : MemLp u 2 ρ)
    (hw : MemLp w 2 ρ) (hg : MemLp g 2 ρ) {ε : ℝ} (h1 : ‖hu.toLp u - hg.toLp g‖ ≤ ε * ‖hg.toLp g‖)
    (h2 : ‖hw.toLp w - hg.toLp g‖ ≤ ε * ‖hg.toLp g‖) (hε : ε < 1) (h0 : 0 < ‖hg.toLp g‖) :
    0 < branchWeight ρ u w ∧ 1 - 2 * ε ^ 2 / (1 - ε) ^ 2 ≤ visibility ρ u w := by
  have e1 := branchWeight_eq_norm hu hw
  have e2 : ∫ x, ‖u x - w x‖ ^ 2 ∂ρ = ‖hu.toLp u - hw.toLp w‖ ^ 2 := by
    rw [← MemLp.toLp_sub, norm_sq_toLp (hu.sub hw)]; rfl
  generalize hu.toLp u = U at *
  generalize hw.toLp w = W at *
  generalize hg.toLp g = G at *
  have d1 : (1 - ε) * ‖G‖ ≤ ‖U‖ := by
    have := norm_sub_norm_le G U
    rw [norm_sub_rev] at this
    linarith
  have d2 : (1 - ε) * ‖G‖ ≤ ‖W‖ := by
    have := norm_sub_norm_le G W
    rw [norm_sub_rev] at this
    linarith
  have d3 : ‖U - W‖ ≤ 2 * ε * ‖G‖ := by
    have := norm_sub_le (U - G) (W - G)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have hq : 0 < (1 - ε) * ‖G‖ := mul_pos (sub_pos.2 hε) h0
  have q1 := pow_le_pow_left₀ hq.le d1 2
  have q2 := pow_le_pow_left₀ hq.le d2 2
  have q3 := pow_le_pow_left₀ (norm_nonneg _) d3 2
  have hq2 := pow_pos hq 2
  have hpos : 0 < branchWeight ρ u w := by rw [e1]; linarith
  refine ⟨hpos, le_trans ?_ (one_sub_le_visibility hu hw hpos 0)⟩
  simp only [ph_zero, one_mul]
  rw [e2, e1]
  have h4 : ‖U - W‖ ^ 2 / (‖U‖ ^ 2 + ‖W‖ ^ 2) ≤ (2 * ε * ‖G‖) ^ 2 / (2 * ((1 - ε) * ‖G‖) ^ 2) := by
    gcongr
    linarith
  have h5 : (2 * ε * ‖G‖) ^ 2 / (2 * ((1 - ε) * ‖G‖) ^ 2) = 2 * ε ^ 2 / (1 - ε) ^ 2 := by
    have := h0.ne'
    have : (1 - ε) ≠ 0 := (sub_pos.2 hε).ne'
    field_simp
  linarith

/-- **The wave of a pair** in the momenta: `φ P K` for the total momentum `P` and the relative momentum `K`. It is
continuous, square integrable, and bounded for each `P` by a square-integrable function of `P`. -/
structure IsPairWave {Λ : Type*} [TopologicalSpace Λ] [MeasurableSpace Λ] (ρ : Measure Λ) (φ : Λ → Space3 → ℂ) : Prop where
  cont : Continuous fun y : Λ × Space3 => φ y.1 y.2
  memLp : ∀ P, MemLp (φ P) 2 volume
  cont_toLp : Continuous fun P => ((memLp P).toLp (φ P) : SquareIntegrable)
  sq : Integrable (fun P => ∫ K, ‖φ P K‖ ^ 2) ρ
  bound : ∃ b : Λ → ℝ, Integrable (fun P => b P ^ 2) ρ ∧ ∀ P K, ‖φ P K‖ ≤ b P

namespace LongTail

variable {L : LongTail} {c : ℝ} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)

section Pair

include hR hD

/-- Near a wave number the outgoing amplitude is bounded by the incoming one. -/
lemma exists_out_bound {k : ℝ} (hk : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : Space3 → ℂ) (b : ℝ), (∀ K, ‖φ K‖ ≤ b) →
    ∀ K : Space3, ‖K‖ ∈ Icc (k / 2) (2 * k) → ‖L.outMomenta φ K‖ ≤ C * b := by
  have hπ := Real.pi_pos
  have h : IsPacket (k / 2) (2 * k) fun _ => 0 := ⟨by linarith, by linarith, continuous_const, fun _ _ => rfl⟩
  obtain ⟨H, hH0, hH, -⟩ := amplitude_facts hR hD h
  refine ⟨1 + 2 * k / (2 * Real.pi) * (H * (4 * Real.pi)), by positivity, fun φ b hb K hK => ?_⟩
  have hK0 : 0 < ‖K‖ := (half_pos hk).trans_le hK.1
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  obtain ⟨n, hn⟩ : ∃ n : Direction, K = ‖K‖ • (n : Space3) :=
    ⟨⟨‖K‖⁻¹ • K, by simp [norm_smul, hK0.ne']⟩, by simp [smul_smul, hK0.ne']⟩
  have h1 : ‖∫ e : Direction, φ (‖K‖ • (e : Space3)) * L.fullAmplitude ‖K‖ e n ∂solidAngle‖ ≤ b * H * (4 * Real.pi) := by
    have := norm_integral_le_of_norm_le_const (μ := solidAngle) (C := b * H)
      (f := fun e : Direction => φ (‖K‖ • (e : Space3)) * L.fullAmplitude ‖K‖ e n) (ae_of_all _ fun e => by
        rw [norm_mul]; exact mul_le_mul (hb _) (hH _ hK e n) (norm_nonneg _) hb0)
    rwa [solidAngle_univ] at this
  have h2 : ‖L.scatteredMomenta φ K‖ ≤ 2 * k / (2 * Real.pi) * (b * H * (4 * Real.pi)) := by
    have e := scatteredMomenta_smul (L := L) φ n hK0
    rw [← hn] at e
    have e3 : ‖Complex.I * (‖K‖ : ℂ) / (2 * Real.pi)‖ = ‖K‖ / (2 * Real.pi) := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_norm]
      congr 1
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [e, norm_mul, e3]
    have := hK.2
    gcongr
  have h3 := norm_add_le (φ K) (L.scatteredMomenta φ K)
  rw [outMomenta]
  calc _ ≤ b + 2 * k / (2 * Real.pi) * (b * H * (4 * Real.pi)) := by linarith [hb K]
    _ = _ := by ring

variable {Λ : Type*} [TopologicalSpace Λ] [FirstCountableTopology Λ] [LocallyCompactSpace Λ] [MeasurableSpace Λ]
  [OpensMeasurableSpace Λ] {ρ : Measure Λ} {φ : Λ → Space3 → ℂ} (h : IsPairWave ρ φ)
include h

omit hR hD [FirstCountableTopology Λ] [LocallyCompactSpace Λ] [OpensMeasurableSpace Λ] in
lemma continuous_slice (P : Λ) : Continuous (φ P) := h.cont.comp (Continuous.prodMk_right P)

omit [OpensMeasurableSpace Λ] in
/-- In a sharp direction the outgoing amplitude is continuous in the total momentum. -/
lemma continuous_out {k : ℝ} (hk : 0 < k) (n : Direction) : Continuous fun P => L.outMomenta (φ P) (k • (n : Space3)) := by
  have h0 : IsPacket k k fun _ => 0 := ⟨hk, le_rfl, continuous_const, fun _ _ => rfl⟩
  obtain ⟨-, -, -, -, c2⟩ := amplitude_facts hR hD h0
  have cf := c2 k ⟨le_rfl, le_rfl⟩ n
  have h1 : Continuous fun P => ∫ e : Direction, φ P (k • (e : Space3)) * L.fullAmplitude k e n ∂solidAngle := by
    have h2 : Continuous (Function.uncurry fun (P : Λ) (e : Direction) => φ P (k • (e : Space3)) * L.fullAmplitude k e n) :=
      (h.cont.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).const_smul k))).mul
        (cf.comp continuous_snd)
    simpa using continuous_parametric_integral_of_continuous (μ := solidAngle) h2 (isCompact_univ (X := Direction))
  simp only [outMomenta, scatteredMomenta_smul _ n hk]
  exact (h.cont.comp (continuous_id.prodMk continuous_const)).add (continuous_const.mul h1)

lemma memLp_out {k : ℝ} (hk : 0 < k) (n : Direction) : MemLp (fun P => L.outMomenta (φ P) (k • (n : Space3))) 2 ρ := by
  obtain ⟨C, hC, hb⟩ := exists_out_bound hR hD hk
  obtain ⟨b, hb2, hφ⟩ := h.bound
  have c1 := continuous_out hR hD h hk n
  refine (memLp_two_iff_integrable_sq_norm c1.aestronglyMeasurable).2 ((hb2.const_mul (C ^ 2)).mono'
    (c1.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun P => ?_))
  rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb _ _ (hφ P) _ (by rw [norm_ray hk]; exact ⟨by linarith, by linarith⟩)) 2

omit [FirstCountableTopology Λ] [LocallyCompactSpace Λ] in
/-- **Small selections in two directions**, for a pair whose total and relative momentum may be correlated: `S` comes as
close as one likes to `2√2` times the contrast of the amplitudes `P ↦ φ_out(P, kn)` and `P ↦ φ_out(P, kn')`. -/
theorem pair_chsh_small (hc : 0 < c) {k : ℝ} (hk : 0 < k) {n n' : Direction}
    (h0 : 0 < branchWeight ρ (fun P => L.outMomenta (φ P) (k • (n : Space3))) fun P => L.outMomenta (φ P) (k • (n' : Space3)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop,
      2 * Real.sqrt 2 * visibility ρ (fun P => L.outMomenta (φ P) (k • (n : Space3)))
          (fun P => L.outMomenta (φ P) (k • (n' : Space3))) - δ <
        pairCHSH ρ c t (fun P => flight hR hD hc t ((h.memLp P).toLp (φ P))) (k • (n : Space3)) (k • (n' : Space3))
          (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨p, hp⟩ : ∃ p, p = k • (n : Space3) := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p, p = k • (n' : Space3) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Λ → SquareIntegrable, F = fun P => (h.memLp P).toLp (φ P) := ⟨_, rfl⟩
  have cF : Continuous F := by rw [hF]; exact h.cont_toLp
  have hF2 : Integrable (fun P => ‖F P‖ ^ 2) ρ := by rw [hF]; simpa only [norm_toLp_sq] using h.sq
  have cS : Continuous fun P => scatteringOperator hR hD (F P) := (scatteringOperator hR hD).continuous.comp cF
  have hS2 : Integrable (fun P => ‖scatteringOperator hR hD (F P)‖ ^ 2) ρ := by
    simpa only [LinearIsometryEquiv.norm_map] using hF2
  have eS : ∀ P (B : Set Space3), selOverlap p p' B (scatteringOperator hR hD (F P)) = selOverlap p p' B (L.outMomenta (φ P)) ∧
      selWeight p p' B (scatteringOperator hR hD (F P)) = selWeight p p' B (L.outMomenta (φ P)) := fun P B => by
    rw [hF]
    exact sel_congr p p' B (scatteringOperator_continuous hR hD (continuous_slice h P) (h.memLp P))
  obtain ⟨C, hC, hb⟩ := exists_out_bound hR hD hk
  obtain ⟨b, hb2, hφ⟩ := h.bound
  have small : ∀ (m : Direction) (x : Space3), ‖x‖ < k / 2 → ‖k • (m : Space3) + x‖ ∈ Icc (k / 2) (2 * k) := fun m x hx => by
    have a1 := norm_add_le (k • (m : Space3)) x
    have a2 := norm_sub_le (k • (m : Space3) + x) x
    rw [add_sub_cancel_right] at a2
    rw [norm_ray hk] at a1 a2
    exact ⟨by linarith, by linarith⟩
  have vpos : ∀ η : ℝ, 0 < η → 0 < volume.real (Metric.ball (0 : Space3) η) := fun η hη =>
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hη).ne' measure_ball_lt_top.ne
  have near : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η < k / 2 := Ioo_mem_nhdsGT (half_pos hk)
  -- the mean over a small ball, for each total momentum
  have mean : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (j : ℂ → ℂ → E),
      Continuous (fun y : ℂ × ℂ => j y.1 y.2) → ∀ P, Tendsto (fun η : ℝ => (volume.real (Metric.ball (0 : Space3) η))⁻¹ •
        ∫ x in Metric.ball (0 : Space3) η, j (L.outMomenta (φ P) (p + x)) (L.outMomenta (φ P) (p' + x))) (𝓝[>] 0)
          (𝓝 (j (L.outMomenta (φ P) p) (L.outMomenta (φ P) p'))) := by
    intro E _ _ _ j hj P
    obtain ⟨k₁, k₂, χ, hχp, -, hχ⟩ := exists_packet_near (L := L) (continuous_slice h P) hk
    have cχ := (isPacket_outMomenta hR hD hχp).continuous
    have h1 := tendsto_average_ball (g := fun x => j (L.outMomenta χ (p + x)) (L.outMomenta χ (p' + x)))
      (hj.comp ((cχ.comp (continuous_const.add continuous_id)).prodMk (cχ.comp (continuous_const.add continuous_id))))
    have e : ∀ x : Space3, ‖x‖ < k / 2 → L.outMomenta χ (p + x) = L.outMomenta (φ P) (p + x) ∧
        L.outMomenta χ (p' + x) = L.outMomenta (φ P) (p' + x) := fun x hx => by
      rw [hp, hp']; exact ⟨(hχ _ (small n x hx)).2.1, (hχ _ (small n' x hx)).2.1⟩
    have e0 := e 0 (by simpa using half_pos hk)
    rw [e0.1, e0.2, add_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [near] with η hη
    congr 1
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => ?_
    obtain ⟨a1, a2⟩ := e x ((mem_ball_zero_iff.1 hx).trans hη.2)
    simp only [a1, a2]
  -- a bound for it
  have meanle : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℂ → ℂ → E) (A : ℝ),
      (∀ y z : ℂ, ‖j y z‖ ≤ A * (‖y‖ ^ 2 + ‖z‖ ^ 2)) → 0 ≤ A → ∀ η : ℝ, 0 < η ∧ η < k / 2 → ∀ P, ‖(volume.real (Metric.ball (0 : Space3) η))⁻¹ •
        ∫ x in Metric.ball (0 : Space3) η, j (L.outMomenta (φ P) (p + x)) (L.outMomenta (φ P) (p' + x))‖ ≤
          2 * A * C ^ 2 * b P ^ 2 := by
    intro E _ _ j A hj hA η hη P
    have hv := vpos η hη.1
    have h3 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure Space3)) (s := Metric.ball (0 : Space3) η)
      (f := fun x => j (L.outMomenta (φ P) (p + x)) (L.outMomenta (φ P) (p' + x))) (C := 2 * A * C ^ 2 * b P ^ 2)
      measure_ball_lt_top fun x hx => by
        have hx' := (mem_ball_zero_iff.1 hx).trans hη.2
        have b1 := pow_le_pow_left₀ (norm_nonneg _) (hb _ _ (hφ P) _ (small n x hx')) 2
        have b2 := pow_le_pow_left₀ (norm_nonneg _) (hb _ _ (hφ P) _ (small n' x hx')) 2
        rw [← hp] at b1
        rw [← hp'] at b2
        refine (hj _ _).trans ?_
        calc _ ≤ A * ((C * b P) ^ 2 + (C * b P) ^ 2) := by gcongr
          _ = _ := by ring
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hv.le, inv_mul_le_iff₀ hv]
    linarith
  -- both for all total momenta together
  have cj1 : Continuous fun y : ℂ × ℂ => conj y.1 * y.2 := (Complex.continuous_conj.comp continuous_fst).mul continuous_snd
  have cj2 : Continuous fun y : ℂ × ℂ => ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 := by fun_prop
  have m1 : ∀ η : ℝ, Continuous fun P => (volume.real (Metric.ball (0 : Space3) η))⁻¹ •
      selOverlap p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P)) := fun η => by
    have c0 : Continuous fun P => selOverlap p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P)) :=
      (continuous_sel p p' (Metric.ball 0 η)).1.comp cS
    exact c0.const_smul (volume.real (Metric.ball (0 : Space3) η))⁻¹
  have m2 : ∀ η : ℝ, Continuous fun P => (volume.real (Metric.ball (0 : Space3) η))⁻¹ •
      selWeight p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P)) := fun η => by
    have c0 : Continuous fun P => selWeight p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P)) :=
      (continuous_sel p p' (Metric.ball 0 η)).2.comp cS
    exact c0.const_smul (volume.real (Metric.ball (0 : Space3) η))⁻¹
  have t1 : Tendsto (fun η : ℝ => ∫ P, (volume.real (Metric.ball (0 : Space3) η))⁻¹ •
      selOverlap p p' (Metric.ball 0 η) (L.outMomenta (φ P)) ∂ρ) (𝓝[>] 0)
      (𝓝 (branchOverlap ρ (fun P => L.outMomenta (φ P) p) fun P => L.outMomenta (φ P) p')) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun P => 2 * 1 * C ^ 2 * b P ^ 2) ?_ ?_ (hb2.const_mul _) ?_
    · refine Eventually.of_forall fun η => ?_
      have := (m1 η).aestronglyMeasurable (μ := ρ)
      simpa only [fun P => (eS P (Metric.ball 0 η)).1] using this
    · filter_upwards [near] with η hη
      refine ae_of_all _ fun P => meanle (fun y z => conj y * z) 1 (fun y z => ?_) zero_le_one η hη P
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [sq_nonneg (‖y‖ - ‖z‖), sq_nonneg ‖y‖, sq_nonneg ‖z‖]
    · exact ae_of_all _ fun P => mean (fun y z => conj y * z) cj1 P
  have t2 : Tendsto (fun η : ℝ => ∫ P, (volume.real (Metric.ball (0 : Space3) η))⁻¹ •
      selWeight p p' (Metric.ball 0 η) (L.outMomenta (φ P)) ∂ρ) (𝓝[>] 0)
      (𝓝 (branchWeight ρ (fun P => L.outMomenta (φ P) p) fun P => L.outMomenta (φ P) p')) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun P => 2 * 1 * C ^ 2 * b P ^ 2) ?_ ?_ (hb2.const_mul _) ?_
    · refine Eventually.of_forall fun η => ?_
      have := (m2 η).aestronglyMeasurable (μ := ρ)
      simpa only [fun P => (eS P (Metric.ball 0 η)).2] using this
    · filter_upwards [near] with η hη
      refine ae_of_all _ fun P => meanle (fun y z => ‖y‖ ^ 2 + ‖z‖ ^ 2) 1 (fun y z => ?_) zero_le_one η hη P
      rw [Real.norm_of_nonneg (by positivity), one_mul]
    · exact ae_of_all _ fun P => mean (fun y z => ‖y‖ ^ 2 + ‖z‖ ^ 2) cj2 P
  rw [← hp, ← hp'] at h0 ⊢
  have t3 := ((t1.norm.const_mul 2).div t2 h0.ne').const_mul (2 * Real.sqrt 2)
  obtain ⟨η₀, hη₀, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (((t3.eventually (lt_mem_nhds (sub_lt_self _ hδ))).and (t2.eventually (lt_mem_nhds h0))).and near)
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  obtain ⟨⟨h4, h5⟩, h6⟩ := hs hη
  have hv := vpos η h6.1
  simp only [Pi.div_apply, integral_smul] at h4 h5
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hv.le, smul_eq_mul, mul_left_comm 2,
    mul_div_mul_left _ _ (inv_ne_zero hv.ne')] at h4
  rw [smul_eq_mul] at h5
  have h5' := pos_of_mul_pos_right h5 (inv_nonneg.2 hv.le)
  have key := fun a₀ a₁ b₀ b₁ => tendsto_pairCHSH hR hD hc cF hF2 p p' (Metric.ball 0 η)
    (by simpa only [fun P => (eS P (Metric.ball 0 η)).2] using h5'.ne') a₀ a₁ b₀ b₁
  simp only [fun P => (eS P (Metric.ball 0 η)).2, fun P => (eS P (Metric.ball 0 η)).1] at key
  refine ⟨(∫ P, selOverlap p p' (Metric.ball 0 η) (L.outMomenta (φ P)) ∂ρ).arg, ?_⟩
  have k1 := key (∫ P, selOverlap p p' (Metric.ball 0 η) (L.outMomenta (φ P)) ∂ρ).arg
    ((∫ P, selOverlap p p' (Metric.ball 0 η) (L.outMomenta (φ P)) ∂ρ).arg + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
  rw [fringe_chsh] at k1
  have k2 := k1.eventually (lt_mem_nhds h4)
  rw [hF] at k2
  exact k2

end Pair

end LongTail

/-! ## C. Slow pairs -/

namespace SixTail

variable {L : LongTail} {D R κ : ℝ} (H : SixTail L D R κ)
include H

/-- **Slow pairs with any correlation of total and relative momentum.** At low energy the scattered atoms have the same
amplitude in all directions for each total momentum `P`, so the correlation costs nothing by itself. Only the beam's own
atoms in the two directions matter: if their number is at most `β²` times the number of scattered atoms there,
`(k|a|/2π)² ∫ |∫ φ(P, ke) dΩ(e)|² dP`, both summed over `P`, a slow enough pair gives
`S > 2√2 (1 - 2β²/(1 - β)²) - δ`. -/
theorem pair_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) (A : ℝ) {β δ : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β < 1) (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ {Λ : Type} [TopologicalSpace Λ] [FirstCountableTopology Λ] [LocallyCompactSpace Λ] [MeasurableSpace Λ]
      [OpensMeasurableSpace Λ] {ρ : Measure Λ} {φ : Λ → Space3 → ℂ} {c : ℝ} (h : IsPairWave ρ φ) (hc : 0 < c), ∀ k ∈ Ioo 0 k₀,
      0 < ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ →
      (∀ P, ∫ e : Direction, ‖φ P (k • (e : Space3))‖ ∂solidAngle ≤
        A * ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖) →
      ∀ n n' : Direction,
        ∫ P, ‖φ P (k • (n : Space3))‖ ^ 2 ∂ρ ≤ (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
          ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ →
        ∫ P, ‖φ P (k • (n' : Space3))‖ ^ 2 ∂ρ ≤ (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
          ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ →
        ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop, 2 * Real.sqrt 2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - δ <
          pairCHSH ρ c t (fun P => LongTail.flight H.core_lt H.tail_le hc t ((h.memLp P).toLp (φ P))) (k • (n : Space3))
            (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  have hπ := Real.pi_pos
  obtain ⟨r, k₀, hr, hr1, hpos, hs, hv, hk₀, hslow⟩ := H.exists_slow h0 ha A hβ hβ1 hδ
  refine ⟨k₀, hk₀, fun {Λ _ _ _ _ _ ρ φ c} h hc k hk hb hA n n' hn hn' => ?_⟩
  obtain ⟨hf₀, hl, hf⟩ := hslow k hk
  have hk0 := hk.1
  have hr' : 0 < 1 - r := sub_pos.2 hr1
  obtain ⟨f₀, hf₀'⟩ : ∃ f₀, f₀ = L.amplitude k := ⟨_, rfl⟩
  rw [← hf₀'] at hf₀ hl hf
  have hfp := norm_pos_iff.2 hf₀
  -- the common amplitude of the two branches
  obtain ⟨g, hg⟩ : ∃ g : Λ → ℂ, ∀ P, g P = evenShare f₀ (φ P) k := ⟨_, fun _ => rfl⟩
  have eg : ∀ P, ‖g P‖ ^ 2 = (k / (2 * Real.pi) * ‖f₀‖) ^ 2 * ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 :=
    fun P => by rw [hg, norm_evenShare _ _ hk0]; ring
  have cI : Continuous fun P => ∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle := by
    have h2 : Continuous (Function.uncurry fun (P : Λ) (e : Direction) => φ P (k • (e : Space3))) :=
      h.cont.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).const_smul k))
    simpa using continuous_parametric_integral_of_continuous (μ := solidAngle) h2 (isCompact_univ (X := Direction))
  have cg : Continuous g := by
    rw [funext hg]; unfold evenShare
    exact continuous_const.mul (continuous_const.mul (continuous_const.mul cI))
  have iI : Integrable (fun P => ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2) ρ :=
    not_imp_comm.1 integral_undef hb.ne'
  have mg : MemLp g 2 ρ := by
    refine (memLp_two_iff_integrable_sq_norm cg.aestronglyMeasurable).2 ?_
    simp only [eg]; exact iI.const_mul _
  have ng : ‖mg.toLp g‖ ^ 2 = (k / (2 * Real.pi) * ‖f₀‖) ^ 2 *
      ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ := by
    rw [norm_sq_toLp mg]; simp only [eg, integral_const_mul]
  have hG : 0 < ‖mg.toLp g‖ := by
    refine (norm_nonneg _).lt_of_ne' fun h1 => ?_
    rw [h1, zero_pow two_ne_zero] at ng
    have : 0 < (k / (2 * Real.pi) * ‖f₀‖) ^ 2 * ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ := by positivity
    linarith
  obtain ⟨b, hb2, hφb⟩ := h.bound
  -- one branch
  have branch : ∀ (m : Direction) (hm : ∫ P, ‖φ P (k • (m : Space3))‖ ^ 2 ∂ρ ≤ (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
      ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ),
      ‖(LongTail.memLp_out H.core_lt H.tail_le h hk0 m).toLp _ - mg.toLp g‖ ≤ (|A| * r + β / (1 - r)) * ‖mg.toLp g‖ := by
    intro m hm
    have cφ : Continuous fun P => φ P (k • (m : Space3)) := h.cont.comp (continuous_id.prodMk continuous_const)
    have mφ : MemLp (fun P => φ P (k • (m : Space3))) 2 ρ :=
      (memLp_two_iff_integrable_sq_norm cφ.aestronglyMeasurable).2 (hb2.mono' (cφ.norm.pow 2).aestronglyMeasurable
        (ae_of_all _ fun P => by
          rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hφb _ _) 2))
    have mo := LongTail.memLp_out H.core_lt H.tail_le h hk0 m
    have n1 : ‖mφ.toLp _‖ ≤ β / (1 - r) * ‖mg.toLp g‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [norm_sq_toLp mφ, mul_pow, ng]
      refine hm.trans ?_
      have h3 : |L.scatteringLength| ≤ ‖f₀‖ / (1 - r) := (le_div_iff₀ hr').2 (by linarith)
      have h4 : β * (k / (2 * Real.pi) * |L.scatteringLength|) ≤ β / (1 - r) * (k / (2 * Real.pi) * ‖f₀‖) := by
        calc _ ≤ β * (k / (2 * Real.pi) * (‖f₀‖ / (1 - r))) := by gcongr
          _ = _ := by field_simp
      have h5 := pow_le_pow_left₀ (by positivity) h4 2
      rw [mul_pow (β / (1 - r))] at h5
      exact (mul_le_mul_of_nonneg_right h5 hb.le).trans (le_of_eq (mul_assoc _ _ _))
    have n2 : ‖mo.toLp _ - mg.toLp g - mφ.toLp _‖ ≤ |A| * r * ‖mg.toLp g‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub (mo.toLp _ - mg.toLp g) (mφ.toLp _), Lp.coeFn_sub (mo.toLp _) (mg.toLp g), mo.coeFn_toLp,
        mg.coeFn_toLp, mφ.coeFn_toLp] with P a1 a2 a3 a4 a5
      rw [a1, Pi.sub_apply, a2, Pi.sub_apply, a3, a4, a5]
      have h1 := LongTail.norm_scatteredMomenta_sub_le' H.core_lt H.tail_le (LongTail.continuous_slice h P) hk0 hr.le hf
        ((hA P).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg _))) m
      rw [← hg] at h1
      have e : L.outMomenta (φ P) (k • (m : Space3)) - g P - φ P (k • (m : Space3)) =
          L.scatteredMomenta (φ P) (k • (m : Space3)) - g P := by rw [LongTail.outMomenta]; ring
      rwa [e]
    have n3 := norm_add_le (mo.toLp _ - mg.toLp g - mφ.toLp _) (mφ.toLp _)
    rw [sub_add_cancel] at n3
    linarith
  obtain ⟨hw, hV⟩ := visibility_ge_of_common (LongTail.memLp_out H.core_lt H.tail_le h hk0 n)
    (LongTail.memLp_out H.core_lt H.tail_le h hk0 n') mg (branch n hn) (branch n' hn') hs hG
  obtain ⟨η₀, hη₀, hη⟩ := LongTail.pair_chsh_small H.core_lt H.tail_le h hc hk0 hw (half_pos hδ)
  refine ⟨η₀, hη₀, fun η hηm => ?_⟩
  obtain ⟨α, hα⟩ := hη η hηm
  refine ⟨α, hα.mono fun t ht => ?_⟩
  have h9 : 2 * Real.sqrt 2 * (1 - 2 * (|A| * r + β / (1 - r)) ^ 2 / (1 - (|A| * r + β / (1 - r))) ^ 2) ≤
      2 * Real.sqrt 2 * visibility ρ (fun P => L.outMomenta (φ P) (k • (n : Space3)))
        (fun P => L.outMomenta (φ P) (k • (n' : Space3))) := by gcongr
  linarith

end SixTail

end PhyslibColdAtoms.Scattering
