/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PacketParts
import PhyslibColdAtoms.Scattering.PolarFirst
import PhyslibColdAtoms.Scattering.RadialPacket

/-!
# Where a colliding wave packet goes

## Overview

Along each ray the scattered packet is a packet of outgoing waves with the amplitude
`A_n(k) = k² ∫ φ(ke) f(k, e → n) dΩ(e)` (`LongTail.haloAmplitude`), where `φ` is the packet and `f` the
scattering amplitude with all partial waves. So the probability to find it in a cone of directions `n`
tends to `∫ dΩ 2π ∫ |A_n(k)|² dk`.

## Key results

* `LongTail.scatteredPacket_ray` : along a ray it is `RadialPacket.outPacket` divided by `r`.
* `LongTail.tendsto_scattered_late` : **how many atoms go into each direction**.
* `LongTail.tendsto_scattered_early` : before the collision there is no scattered packet.
* `LongTail.norm_haloAmplitude_sub_le` : **a narrow beam measures `|f|²`**, with an error bound.

## Hypotheses

Those of `PacketParts`. The cone is any measurable set of directions (`IsCone`).
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology

/-- A cone: a set in space that depends on the direction alone. -/
structure IsCone (C : Set Space3) : Prop where
  measurable : MeasurableSet C
  smul_mem_iff : ∀ x : Space3, ∀ r : ℝ, 0 < r → (r • x ∈ C ↔ x ∈ C)

lemma isCone_univ : IsCone univ := ⟨MeasurableSet.univ, fun _ _ _ => by simp⟩

namespace LongTail

/-- **The amplitude for atoms with the wave number `k` in the direction `n`**:
`k² ∫ φ(ke) f(k, e → n) dΩ(e)`, summed over the directions `e` of the packet. -/
noncomputable def haloAmplitude (L : LongTail) (φ : Space3 → ℂ) (n : Direction) (k : ℝ) : ℂ :=
  (k ^ 2 : ℝ) * ∫ e : Direction, φ (k • (e : Space3)) * L.fullAmplitude k e n ∂solidAngle

variable {L : LongTail} {φ : Space3 → ℂ} {c t : ℝ} {D R k₁ k₂ : ℝ}
  (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (h : IsPacket k₁ k₂ φ)

lemma norm_ray {r : ℝ} (hr : 0 < r) (n : Direction) : ‖r • (n : Space3)‖ = r := by
  rw [norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hr.le]

lemma unit_ray {r : ℝ} (hr : 0 < r) (n : Direction) :
    ‖r • (n : Space3)‖⁻¹ • r • (n : Space3) = n := by
  rw [norm_ray hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

include hR hD h

/-- One bound for the amplitude, and its continuity in the wave number and in each direction. -/
private lemma amplitude_facts : ∃ H, 0 ≤ H ∧ (∀ k ∈ Icc k₁ k₂, ∀ e n : Direction, ‖L.fullAmplitude k e n‖ ≤ H) ∧
    (∀ e n : Direction, ContinuousOn (fun k => L.fullAmplitude k e n) (Icc k₁ k₂)) ∧
      ∀ k ∈ Icc k₁ k₂, ∀ n : Direction, Continuous fun e : Direction => L.fullAmplitude k e n := by
  obtain ⟨H, hH0, hH⟩ := exists_range_bound hR hD h.pos h.le
  have hn0 : ∀ n : Direction, (n : Space3) ≠ 0 := fun n => norm_ne_zero_iff.1 (by simp)
  have e1 : ∀ (k : ℝ) (e : Space3) (n : Direction), L.ampAt k e n = L.fullAmplitude k e n := fun k e n => by
    rw [← ampAt_smul k e n one_pos, one_smul]
  have cA := continuousOn_ampAt hR hD h.pos h.le
  have hmem : ∀ k ∈ Icc k₁ k₂, ∀ e : Direction, k • (e : Space3) ∈ {K : Space3 | ‖K‖ ∈ Icc k₁ k₂} := fun k hk e => by
    rw [mem_ofPred_eq, norm_ray (h.pos.trans_le hk.1)]; exact hk
  refine ⟨H, hH0, fun k hk e n => ?_, fun e n => ?_, fun k hk n => ?_⟩
  · rw [← e1]; exact (hH k hk e (norm_direction e) n).1
  · have h1 : ContinuousOn (fun k : ℝ => L.ampAt ‖k • (e : Space3)‖ (‖k • (e : Space3)‖⁻¹ • k • (e : Space3)) n)
        (Icc k₁ k₂) :=
      ContinuousOn.comp (g := fun y : Space3 × Space3 => L.ampAt ‖y.1‖ (‖y.1‖⁻¹ • y.1) y.2)
        (f := fun k : ℝ => (k • (e : Space3), (n : Space3))) cA
        (by fun_prop : Continuous fun k : ℝ => (k • (e : Space3), (n : Space3))).continuousOn
        fun k hk => ⟨hmem k hk e, hn0 n⟩
    refine h1.congr fun k hk => ?_
    have hk0 := h.pos.trans_le hk.1
    dsimp only
    rw [unit_ray hk0, norm_ray hk0, e1]
  · have hk0 := h.pos.trans_le hk.1
    have h1 : Continuous fun e : Direction =>
        L.ampAt ‖k • (e : Space3)‖ (‖k • (e : Space3)‖⁻¹ • k • (e : Space3)) n :=
      ContinuousOn.comp_continuous (g := fun y : Space3 × Space3 => L.ampAt ‖y.1‖ (‖y.1‖⁻¹ • y.1) y.2)
        (f := fun e : Direction => (k • (e : Space3), (n : Space3))) cA
        ((continuous_subtype_val.const_smul k).prodMk continuous_const) fun e => ⟨hmem k hk e, hn0 n⟩
    refine h1.congr fun e => ?_
    rw [unit_ray hk0, norm_ray hk0, e1]

/-- It is continuous in the wave number, and bounded for all directions at once. -/
lemma haloAmplitude_facts : (∀ n : Direction, ContinuousOn (L.haloAmplitude φ n) (Icc k₁ k₂)) ∧
    ∃ M, 0 ≤ M ∧ ∀ (n : Direction), ∀ k ∈ Icc k₁ k₂, ‖L.haloAmplitude φ n k‖ ≤ M := by
  obtain ⟨H, hH0, hH, c1, c2⟩ := amplitude_facts hR hD h
  obtain ⟨F, hF⟩ := (isCompact_shell k₁ k₂).exists_bound_of_continuousOn h.continuous.continuousOn
  have hF' : ∀ K, ‖φ K‖ ≤ |F| := fun K => by
    by_cases hK : K ∈ shell k₁ k₂
    · exact (hF K hK).trans (le_abs_self F)
    · rw [h.range K hK, norm_zero]; exact abs_nonneg F
  have hb : ∀ k ∈ Icc k₁ k₂, ∀ e n : Direction, ‖φ (k • (e : Space3)) * L.fullAmplitude k e n‖ ≤ |F| * H :=
    fun k hk e n => by rw [norm_mul]; exact mul_le_mul (hF' _) (hH k hk e n) (norm_nonneg _) (abs_nonneg _)
  constructor
  · intro n
    refine ContinuousOn.mul (by fun_prop : Continuous fun k : ℝ => ((k ^ 2 : ℝ) : ℂ)).continuousOn ?_
    refine continuousOn_of_dominated (bound := fun _ => |F| * H) (fun k hk => ?_)
      (fun k hk => ae_of_all _ fun e => hb k hk e n) (integrable_const _) (ae_of_all _ fun e => ?_)
    · exact ((h.continuous.comp (continuous_subtype_val.const_smul k)).mul (c2 k hk n)).aestronglyMeasurable
    · exact (h.continuous.comp (by fun_prop : Continuous fun k : ℝ => k • (e : Space3))).continuousOn.mul (c1 e n)
  · refine ⟨k₂ ^ 2 * (|F| * H * solidAngle.real univ), by positivity, fun n k hk => ?_⟩
    have hk0 := h.pos.trans_le hk.1
    rw [haloAmplitude, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg k)]
    have h1 := norm_integral_le_of_norm_le_const (μ := solidAngle) (ae_of_all _ fun e => hb k hk e n)
    have h2 := hk.2
    gcongr

/-- **Along a ray the scattered packet is a packet of outgoing waves.** -/
lemma scatteredPacket_ray (n : Direction) {r : ℝ} (hr : 0 < r) :
    L.scatteredPacket φ c t (r • (n : Space3)) = outPacket c k₁ k₂ (L.haloAmplitude φ n) t r / r := by
  have hx : r • (n : Space3) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_ray hr]; exact hr.ne')
  have hi := h.integrable_phase (c := c) (t := t) (continuousOn_outgoing hR hD h hx)
  rw [scatteredPacket, superpose, integral_space_eq hi, outPacket, intervalIntegral.integral_of_le h.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_div]
  -- outside of the range of the packet there is nothing
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  by_cases hk : k ∈ Icc k₁ k₂
  · have hk0 : 0 < k := h.pos.trans_le hk.1
    rw [indicator_of_mem hk, indicator_of_mem (show k ∈ Ioi (0 : ℝ) from hk0), haloAmplitude]
    have e1 : ∀ e : Direction, energyPhase c t ‖k • (e : Space3)‖ * (φ (k • (e : Space3)) *
        L.outgoing ‖k • (e : Space3)‖ (‖k • (e : Space3)‖⁻¹ • k • (e : Space3)) (r • (n : Space3))) =
        energyPhase c t k * Complex.exp (Complex.I * (k * r : ℝ)) / r *
          (φ (k • (e : Space3)) * L.fullAmplitude k e n) := fun e => by
      rw [unit_ray hk0, norm_ray hk0, outgoing, ampAt_smul k e n hr, norm_ray hr]
      ring
    rw [integral_congr_ae (ae_of_all _ e1), integral_const_mul, Complex.real_smul]
    ring
  · rw [indicator_of_notMem hk]
    by_cases hk0 : k ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hk0]
      have e1 : ∀ e : Direction, energyPhase c t ‖k • (e : Space3)‖ * (φ (k • (e : Space3)) *
          L.outgoing ‖k • (e : Space3)‖ (‖k • (e : Space3)‖⁻¹ • k • (e : Space3)) (r • (n : Space3))) = 0 := fun e => by
        rw [h.range _ (by rw [shell, mem_ofPred_eq, norm_ray hk0]; exact hk), zero_mul, mul_zero]
      rw [integral_congr_ae (ae_of_all _ e1), integral_zero, smul_zero]
    · rw [indicator_of_notMem hk0]

/-- The scattered packet in a cone beyond the core, as an integral over the directions. -/
lemma integral_scatteredPacket {C : Set Space3} (hC : IsCone C) :
    IntegrableOn (fun x => ‖L.scatteredPacket φ c t x‖ ^ 2) (C ∩ {x | L.core < ‖x‖}) ∧
      AEStronglyMeasurable (fun n : Direction => ∫ r in Ioi L.core, ‖outPacket c k₁ k₂ (L.haloAmplitude φ n) t r‖ ^ 2)
        (solidAngle.restrict {n : Direction | (n : Space3) ∈ C}) ∧
      ∫ x in C ∩ {x | L.core < ‖x‖}, ‖L.scatteredPacket φ c t x‖ ^ 2 =
        ∫ n in {n : Direction | (n : Space3) ∈ C},
          (∫ r in Ioi L.core, ‖outPacket c k₁ k₂ (L.haloAmplitude φ n) t r‖ ^ 2) ∂solidAngle := by
  have ho : IsOpen {x : Space3 | L.core < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hCo : MeasurableSet (C ∩ {x | L.core < ‖x‖}) := hC.measurable.inter ho.measurableSet
  have hS : MeasurableSet {n : Direction | (n : Space3) ∈ C} := measurable_subtype_coe hC.measurable
  obtain ⟨cA, M, hM0, hM⟩ := haloAmplitude_facts hR hD h
  obtain ⟨F, hF⟩ : ∃ F : Space3 → ℝ, F = (C ∩ {x | L.core < ‖x‖}).indicator fun x =>
      ‖L.scatteredPacket φ c t x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Direction → ℝ → ℝ, ∀ n r, G n r = ‖outPacket c k₁ k₂ (L.haloAmplitude φ n) t r‖ ^ 2 :=
    ⟨_, fun _ _ => rfl⟩
  have hGi : ∀ n, Integrable (G n) := fun n => by
    simp only [funext (hG n)]; exact (integral_outPacket (c := c) h.le (cA n) t).1
  have hF0 : ∀ x, 0 ≤ F x := fun x => by rw [hF]; exact indicator_nonneg (fun _ _ => sq_nonneg _) x
  have hsub : C ∩ {x | L.core < ‖x‖} ⊆ {x : Space3 | x ≠ 0} := fun x hx =>
    norm_ne_zero_iff.1 (L.core_nonneg.trans_lt hx.2).ne'
  have hm : AEStronglyMeasurable F := by
    rw [hF, aestronglyMeasurable_indicator_iff hCo]
    exact (((continuousOn_scatteredPacket hR hD h t).mono hsub).norm.pow 2).aestronglyMeasurable hCo
  -- along a ray
  have ray : ∀ n : Direction, ∀ r ∈ Ioi (0 : ℝ), r ^ 2 * F (r • (n : Space3)) =
      {n : Direction | (n : Space3) ∈ C}.indicator (fun n => (Ioi L.core).indicator (G n) r) n := fun n r hr => by
    have hr0 : 0 < r := hr
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    rw [hF]
    by_cases h1 : (n : Space3) ∈ C
    · rw [indicator_of_mem (show n ∈ {n : Direction | (n : Space3) ∈ C} from h1)]
      by_cases h2 : L.core < r
      · rw [indicator_of_mem (show r ∈ Ioi L.core from h2), indicator_of_mem
          (show r • (n : Space3) ∈ C ∩ {x | L.core < ‖x‖} from
            ⟨(hC.smul_mem_iff _ r hr0).2 h1, by rw [mem_ofPred_eq, norm_ray hr0]; exact h2⟩),
          scatteredPacket_ray hR hD h n hr0, hG, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        field_simp
      · rw [indicator_of_notMem (show r ∉ Ioi L.core from h2), indicator_of_notMem, mul_zero]
        rintro ⟨-, h3⟩
        rw [mem_ofPred_eq, norm_ray hr0] at h3
        exact h2 h3
    · rw [indicator_of_notMem (show n ∉ {n : Direction | (n : Space3) ∈ C} from h1), indicator_of_notMem, mul_zero]
      rintro ⟨h3, -⟩
      exact h1 ((hC.smul_mem_iff _ r hr0).1 h3)
  have hci : Ioi L.core ⊆ Ioi 0 := Ioi_subset_Ioi L.core_nonneg
  have rayI : ∀ n : Direction, ∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (n : Space3)) =
      {n : Direction | (n : Space3) ∈ C}.indicator (fun n => ∫ r in Ioi L.core, G n r) n := fun n => by
    rw [setIntegral_congr_fun measurableSet_Ioi (ray n)]
    by_cases h1 : (n : Space3) ∈ C
    · simp only [indicator_of_mem (show n ∈ {n : Direction | (n : Space3) ∈ C} from h1)]
      rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 hci]
    · simp only [indicator_of_notMem (show n ∉ {n : Direction | (n : Space3) ∈ C} from h1), integral_zero]
  have hle : ∀ n, ∫ r in Ioi L.core, G n r ≤ 2 * Real.pi * (M ^ 2 * (k₂ - k₁)) := fun n => by
    refine (setIntegral_le_integral (hGi n) (ae_of_all _ fun r => by rw [hG]; exact sq_nonneg _)).trans ?_
    simp only [hG]
    rw [(integral_outPacket (c := c) h.le (cA n) t).2]
    have hπ := Real.pi_pos
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := k₁) (b := k₂)
      (f := fun k => ‖L.haloAmplitude φ n k‖ ^ 2) (C := M ^ 2) fun k hk' => by
        rw [uIoc_of_le h.le] at hk'
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM n k ⟨hk'.1.le, hk'.2⟩) 2
    rw [abs_of_nonneg (sub_nonneg.2 h.le)] at h3
    exact (le_abs_self _).trans h3
  have hB0 : 0 ≤ 2 * Real.pi * (M ^ 2 * (k₂ - k₁)) := by
    have := Real.pi_pos
    have := sub_nonneg.2 h.le
    positivity
  obtain ⟨r1, r2, r3⟩ := integral_rays hF0 hm (fun n => by
    refine IntegrableOn.congr_fun ?_ (fun r hr => (ray n r hr).symm) measurableSet_Ioi
    by_cases h1 : (n : Space3) ∈ C
    · simp only [indicator_of_mem (show n ∈ {n : Direction | (n : Space3) ∈ C} from h1)]
      exact ((hGi n).indicator measurableSet_Ioi).integrableOn
    · simp only [indicator_of_notMem (show n ∉ {n : Direction | (n : Space3) ∈ C} from h1)]
      exact integrableOn_zero) (B := 2 * Real.pi * (M ^ 2 * (k₂ - k₁))) (fun n => by
    rw [rayI]
    exact indicator_le' (fun n _ => hle n) (fun _ _ => hB0) n)
  simp only [rayI] at r2 r3
  rw [hF, integrable_indicator_iff hCo] at r1
  rw [hF, integral_indicator hCo, integral_indicator hS] at r3
  rw [aestronglyMeasurable_indicator_iff hS] at r2
  simp only [hG] at r2 r3
  exact ⟨r1, r2, r3⟩

/-- **A narrow beam measures `|f|²`**: if `f` hardly changes over the packet, `‖f - f₀‖ ≤ δ`, the
amplitude in the direction `n` is `f₀ k² ∫ φ(ke) dΩ(e)`, up to `δ k² ∫ |φ(ke)| dΩ(e)`. This is a small part of
it if the beam does not cancel in the sum over its directions. -/
theorem norm_haloAmplitude_sub_le {f₀ : ℂ} {δ k : ℝ} (n : Direction) (hk : k ∈ Icc k₁ k₂)
    (hδ : ∀ e : Direction, φ (k • (e : Space3)) ≠ 0 → ‖L.fullAmplitude k e n - f₀‖ ≤ δ) :
    ‖L.haloAmplitude φ n k - f₀ * ((k ^ 2 : ℝ) * ∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle)‖ ≤
      δ * (k ^ 2 * ∫ e : Direction, ‖φ (k • (e : Space3))‖ ∂solidAngle) := by
  obtain ⟨-, -, -, -, c2⟩ := amplitude_facts hR hD h
  have cφ : Continuous fun e : Direction => φ (k • (e : Space3)) :=
    h.continuous.comp (continuous_subtype_val.const_smul k)
  have i1 : Integrable (fun e : Direction => φ (k • (e : Space3)) * L.fullAmplitude k e n) solidAngle :=
    integrable_direction (cφ.mul (c2 k hk n))
  have i2 := integrable_direction cφ
  have e1 : L.haloAmplitude φ n k - f₀ * ((k ^ 2 : ℝ) * ∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle) =
      (k ^ 2 : ℝ) * ∫ e : Direction, φ (k • (e : Space3)) * (L.fullAmplitude k e n - f₀) ∂solidAngle := by
    have e2 : ∫ e : Direction, φ (k • (e : Space3)) * (L.fullAmplitude k e n - f₀) ∂solidAngle =
        ∫ e : Direction, φ (k • (e : Space3)) * L.fullAmplitude k e n ∂solidAngle -
          (∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle) * f₀ := by
      rw [← integral_mul_const, ← integral_sub i1 (i2.mul_const f₀)]
      exact integral_congr_ae (ae_of_all _ fun e => by ring)
    rw [haloAmplitude, e2]
    ring
  rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg k), ← mul_assoc, mul_comm δ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (i2.norm.const_mul δ) (ae_of_all _ fun e => ?_)
  rw [norm_mul, mul_comm]
  by_cases h0 : φ (k • (e : Space3)) = 0
  · rw [h0]; simp
  · exact mul_le_mul_of_nonneg_right (hδ e h0) (norm_nonneg _)

/-- The integrals over the rays are bounded by the whole probability in that direction. -/
private lemma tendsto_directions {S : Set Direction} {T : Filter ℝ} [T.IsCountablyGenerated] {g : Direction → ℝ}
    (hm : ∀ t, AEStronglyMeasurable (fun n : Direction => ∫ r in Ioi L.core,
      ‖outPacket c k₁ k₂ (L.haloAmplitude φ n) t r‖ ^ 2) (solidAngle.restrict S))
    (hl : ∀ n : Direction, Tendsto (fun t => ∫ r in Ioi L.core,
      ‖outPacket c k₁ k₂ (L.haloAmplitude φ n) t r‖ ^ 2) T (𝓝 (g n))) :
    Tendsto (fun t => ∫ n in S, (∫ r in Ioi L.core,
      ‖outPacket c k₁ k₂ (L.haloAmplitude φ n) t r‖ ^ 2) ∂solidAngle) T (𝓝 (∫ n in S, g n ∂solidAngle)) := by
  obtain ⟨cA, M, hM0, hM⟩ := haloAmplitude_facts hR hD h
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * Real.pi * (M ^ 2 * (k₂ - k₁)))
    (Eventually.of_forall hm) (Eventually.of_forall fun t => ae_of_all _ fun n => ?_) (integrable_const _)
    (ae_of_all _ hl)
  obtain ⟨i1, j1⟩ := integral_outPacket (c := c) h.le (cA n) t
  rw [Real.norm_of_nonneg (integral_nonneg fun r => sq_nonneg _)]
  refine (setIntegral_le_integral i1 (ae_of_all _ fun r => sq_nonneg _)).trans (j1.le.trans ?_)
  have hπ := Real.pi_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := k₁) (b := k₂)
    (f := fun k => ‖L.haloAmplitude φ n k‖ ^ 2) (C := M ^ 2) fun k hk' => by
      rw [uIoc_of_le h.le] at hk'
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM n k ⟨hk'.1.le, hk'.2⟩) 2
  rw [abs_of_nonneg (sub_nonneg.2 h.le)] at h3
  exact (le_abs_self _).trans h3

/-- **How many atoms go into each direction**: at late times the scattered packet holds
`2π ∫ |k² ∫ φ(ke) f(k, e → n) dΩ(e)|² dk` per solid angle in the direction `n`. -/
theorem tendsto_scattered_late (hc : 0 < c) {C : Set Space3} (hC : IsCone C) :
    Tendsto (fun t => ∫ x in C ∩ {x | L.core < ‖x‖}, ‖L.scatteredPacket φ c t x‖ ^ 2) atTop
      (𝓝 (∫ n in {n : Direction | (n : Space3) ∈ C},
        (2 * Real.pi * ∫ k in k₁..k₂, ‖L.haloAmplitude φ n k‖ ^ 2) ∂solidAngle)) := by
  simp only [(integral_scatteredPacket hR hD h hC).2.2]
  exact tendsto_directions hR hD h (fun t => (integral_scatteredPacket hR hD h hC).2.1)
    fun n => tendsto_outPacket_late h.pos h.le hc ((haloAmplitude_facts hR hD h).1 n) L.core

/-- Before the collision there is no scattered packet. -/
theorem tendsto_scattered_early (hc : 0 < c) :
    Tendsto (fun t => ∫ x in {x : Space3 | L.core < ‖x‖}, ‖L.scatteredPacket φ c t x‖ ^ 2) atBot (𝓝 0) := by
  have e : ∀ t, ∫ x in {x : Space3 | L.core < ‖x‖}, ‖L.scatteredPacket φ c t x‖ ^ 2 =
      ∫ n in {n : Direction | (n : Space3) ∈ (univ : Set Space3)},
        (∫ r in Ioi L.core, ‖outPacket c k₁ k₂ (L.haloAmplitude φ n) t r‖ ^ 2) ∂solidAngle := fun t => by
    rw [← (integral_scatteredPacket hR hD h isCone_univ).2.2, univ_inter]
  simp only [e]
  have h0 : ∫ _n in {n : Direction | (n : Space3) ∈ (univ : Set Space3)}, (0 : ℝ) ∂solidAngle = 0 :=
    integral_zero _ _
  rw [← h0]
  exact tendsto_directions hR hD h (fun t => (integral_scatteredPacket hR hD h isCone_univ).2.1)
    fun n => tendsto_outPacket_early h.pos h.le hc ((haloAmplitude_facts hR hD h).1 n) L.core

end LongTail

end PhyslibColdAtoms.Scattering
