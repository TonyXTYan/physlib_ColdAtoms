/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PacketParts

/-!
# The colliding wave packet solves the equation of motion

## Overview

The packet of exact scattering waves solves the time-dependent equation of the relative motion,
`iħ ∂Ψ/∂t = (ħ²/2m_r)(-Δ + U)Ψ`, and vanishes at the core as the waves do. The equation is meant on
average over smooth functions `ζ`, because the potential may jump.

## Key results

* `LongTail.packet_equation` : **the equation of motion**.
* `LongTail.packet_core_uniform`, `LongTail.packet_core` : `|x| Ψ → 0` at the core, at all times at once.

## Hypotheses

Those of `PacketParts`. `OnlySolution` shows that there is no other solution with the same start.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff

namespace LongTail

variable {L : LongTail} {φ : Space3 → ℂ} {c : ℝ} {D R k₁ k₂ : ℝ}
  (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (h : IsPacket k₁ k₂ φ)
include hR hD h

/-- The exact waves of a range have one bound away from the core. -/
lemma exists_wave_bound {a : ℝ} (ha : L.core < a) : ∃ B, 0 ≤ B ∧ ∀ K ∈ shell k₁ k₂, ∀ x : Space3,
    a ≤ ‖x‖ → ‖L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x‖ ≤ B := by
  obtain ⟨H, hH0, hH⟩ := exists_range_bound hR hD h.pos h.le
  have ha0 := L.core_nonneg.trans_lt ha
  refine ⟨1 + H / a + H * 1 / a, by positivity, fun K hK x hx => ?_⟩
  have hx0 := ha0.trans_le hx
  obtain ⟨h1, h2⟩ := hH ‖K‖ hK _ (shell_facts h.pos hK).2 x
  have h3 := h2 (ha.trans_le hx)
  have e : L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x = Complex.exp (Complex.I * (inner ℝ (‖K‖ • ‖K‖⁻¹ • K) x : ℝ)) +
      L.outgoing ‖K‖ (‖K‖⁻¹ • K) x + L.rest ‖K‖ (‖K‖⁻¹ • K) x := by rw [rest]; ring
  rw [e]
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) (h3.trans ?_))
  · rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le
  · rw [outgoing, norm_div, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, norm_norm]
    gcongr
  · have h4 : (1 + ‖x‖) ^ (-(5 / 8) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    gcongr

/-- The exact waves at a place depend continuously on the wave vector. -/
lemma continuousOn_waveInSpace_vector {x : Space3} (hx : L.core < ‖x‖) :
    ContinuousOn (fun K : Space3 => L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x) (shell k₁ k₂) := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (L.core_nonneg.trans_lt hx).ne'
  have c1 : ContinuousOn (fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ))) (shell k₁ k₂) :=
    (by fun_prop : Continuous fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ))).continuousOn
  have c2 := continuousOn_outgoing hR hD h hx0
  have c3 : ContinuousOn (fun K : Space3 => L.rest ‖K‖ (‖K‖⁻¹ • K) x) (shell k₁ k₂) :=
    continuousOn_rest hR hD h.pos h.le hx
  refine ((c1.add c2).add c3).congr fun K hK => ?_
  have hk := h.pos.trans_le hK.1
  simp only [Pi.add_apply]
  rw [rest, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  ring

/-- **The order of the integrals**: over space with a weight that is zero close to the core and far away,
and over the wave vectors. -/
private lemma integral_packet {S : Set Space3} (hS : IsCompact S) (hcS : S ⊆ {x | L.core < ‖x‖}) {g : Space3 → ℝ}
    (hg : Measurable g) {G : ℝ} (hG : ∀ x, |g x| ≤ G) (hg0 : ∀ x ∉ S, g x = 0) (t : ℝ) :
    Integrable (fun K => energyPhase c t ‖K‖ * (φ K * ∫ x, g x • L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x)) ∧
      ∫ x, g x • L.packet φ c t x =
        superpose φ c t fun K => ∫ x, g x • L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  -- a distance between the core and `S`
  obtain ⟨a, ha, haS⟩ : ∃ a, L.core < a ∧ ∀ x ∈ S, a < ‖x‖ := by
    rcases S.eq_empty_or_nonempty with h0 | h0
    · exact ⟨L.core + 1, lt_add_one _, fun x hx => by rw [h0] at hx; exact absurd hx (notMem_empty x)⟩
    · obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn h0 continuous_norm.continuousOn
      obtain ⟨a, h1, h2⟩ := exists_between (show L.core < ‖z‖ from hcS hz)
      exact ⟨a, h1, fun x hx => h2.trans_le (hmin hx)⟩
  obtain ⟨B, hB0, hB⟩ := exists_wave_bound hR hD h ha
  obtain ⟨η, hη1, hη0, hηI⟩ := exists_continuous_one_zero_of_isCompact (s := S) (t := {x : Space3 | ‖x‖ ≤ a}) hS
    (isClosed_le continuous_norm continuous_const) (disjoint_left.2 fun x hx hx' => not_le.2 (haS x hx) hx')
  -- a function of the place and the wave vector together
  obtain ⟨u, hu⟩ : ∃ u : Space3 → Space3 → ℂ, ∀ x K, u x K = (η x : ℂ) * (φ K * L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x) :=
    ⟨_, fun _ _ => rfl⟩
  have m1 : ∀ K, Continuous fun x => u x K := fun K => by
    simp only [hu]
    by_cases hK : K ∈ shell k₁ k₂
    · obtain ⟨hk0, he⟩ := shell_facts h.pos hK
      have cw := (isScatteringWave_waveInSpace hR hD hk0 he).continuousOn
      refine continuous_iff_continuousAt.2 fun x => ?_
      rcases lt_or_ge ‖x‖ a with hx | hx
      · have h1 : (fun y : Space3 => (η y : ℂ) * (φ K * L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) y)) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
          have h2 : η y = 0 := hη0 (show ‖y‖ ≤ a from le_of_lt hy)
          rw [h2, Complex.ofReal_zero, zero_mul]
        exact continuousAt_const.congr h1.symm
      · have h1 : ContinuousAt (L.waveInSpace ‖K‖ (‖K‖⁻¹ • K)) x :=
          cw.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (ha.trans_le hx))
        exact (Complex.continuous_ofReal.comp η.continuous).continuousAt.mul (continuousAt_const.mul h1)
    · simp only [h.range K hK, zero_mul, mul_zero]; exact continuous_const
  have m2 : ∀ x, StronglyMeasurable (u x) := fun x => by
    rcases le_or_gt ‖x‖ a with hx | hx
    · have h1 : u x = fun _ => 0 := funext fun K => by
        have h2 : η x = 0 := hη0 hx
        rw [hu, h2, Complex.ofReal_zero, zero_mul]
      rw [h1]; exact stronglyMeasurable_const
    · classical
      have h1 : Measurable ((shell k₁ k₂).piecewise (u x) fun _ => 0) := by
        refine ContinuousOn.measurable_piecewise ?_ continuousOn_const (isClosed_shell k₁ k₂).measurableSet
        rw [funext (hu x)]
        exact continuousOn_const.mul (h.continuous.continuousOn.mul (continuousOn_waveInSpace_vector hR hD h (ha.trans hx)))
      have h2 : (shell k₁ k₂).piecewise (u x) (fun _ => 0) = u x := funext fun K => by
        by_cases hK : K ∈ shell k₁ k₂
        · rw [piecewise_eq_of_mem _ _ _ hK]
        · rw [piecewise_eq_of_notMem _ _ _ hK, hu, h.range K hK, zero_mul, mul_zero]
      rw [h2] at h1
      exact h1.stronglyMeasurable
  have m3 : StronglyMeasurable (Function.uncurry u) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable m1 m2
  have hgu : ∀ x K, (g x : ℂ) * u x K = (g x : ℂ) * (φ K * L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x) := fun x K => by
    by_cases hx : x ∈ S
    · have : η x = 1 := hη1 hx
      rw [hu, this, Complex.ofReal_one, one_mul]
    · rw [hg0 x hx, Complex.ofReal_zero, zero_mul, zero_mul]
  -- everything together
  have hint : Integrable (Function.uncurry fun (x K : Space3) => energyPhase c t ‖K‖ * ((g x : ℂ) * u x K))
      (volume.prod volume) := by
    have hbd : Integrable (fun y : Space3 × Space3 => (S.indicator (fun _ => G * B) y.1) * ‖φ y.2‖)
        (volume.prod volume) := by
      refine Integrable.mul_prod ?_ h.integrable.norm
      exact (integrable_indicator_iff hS.measurableSet).2 (integrableOn_const hS.measure_lt_top.ne)
    refine Integrable.mono' hbd ?_ (ae_of_all _ fun y => ?_)
    · refine AEStronglyMeasurable.mul ?_ (AEStronglyMeasurable.mul ?_ m3.aestronglyMeasurable)
      · exact ((continuous_energyPhase c t).comp (continuous_norm.comp continuous_snd)).aestronglyMeasurable
      · exact (Complex.measurable_ofReal.comp (hg.comp measurable_fst)).aestronglyMeasurable
    · obtain ⟨x, K⟩ := y
      simp only [Function.uncurry_apply_pair]
      rw [norm_mul, norm_energyPhase, one_mul, hgu, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        by_cases hK : K ∈ shell k₁ k₂
        · have h1 := hB K hK x (haS x hx).le
          have h2 := hG x
          calc |g x| * (‖φ K‖ * ‖L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x‖) ≤ G * (‖φ K‖ * B) := by gcongr
            _ = _ := by ring
        · rw [h.range K hK]; simp
      · rw [indicator_of_notMem hx, hg0 x hx]; simp
  have e1 : ∀ x, g x • L.packet φ c t x = ∫ K, energyPhase c t ‖K‖ * ((g x : ℂ) * u x K) := fun x => by
    simp only [hgu]
    rw [packet, superpose, Complex.real_smul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun K => by ring)
  have e2 : ∀ K, ∫ x, energyPhase c t ‖K‖ * ((g x : ℂ) * u x K) =
      energyPhase c t ‖K‖ * (φ K * ∫ x, g x • L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x) := fun K => by
    simp only [hgu]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Complex.real_smul]
    ring
  constructor
  · have h1 := hint.integral_prod_right
    simp only [Function.uncurry_apply_pair, e2] at h1
    exact h1
  · rw [integral_congr_ae (ae_of_all _ e1), integral_integral_swap hint, integral_congr_ae (ae_of_all _ e2)]
    rfl

/-- **The colliding packet solves the equation of motion** `iħ ∂Ψ/∂t = ħc(-Δ + U)Ψ` of the relative
motion, on average: for every smooth `ζ` that is zero except on a bounded region beyond the core,
`d/dt ∫ ζΨ = -ic ∫ (Uζ - Δζ)Ψ`. The potential may jump. -/
theorem packet_equation {ζ : Space3 → ℝ} (hζ : IsTestInSpace L.core ζ) (t : ℝ) :
    HasDerivAt (fun t => ∫ x, ζ x • L.packet φ c t x)
      (-(Complex.I * c) * ∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • L.packet φ c t x) t := by
  have cζ := hζ.smooth.continuous
  have cΔ := hζ.continuous_laplacian
  obtain ⟨G, hG⟩ := hζ.compact.exists_bound_of_continuous cζ
  obtain ⟨G', hG'⟩ := (HasCompactSupport.intro hζ.compact fun x hx =>
    laplacian_eq_zero_of_notMem hx).exists_bound_of_continuous cΔ
  have hU : Measurable L.U := L.boundedBy.meas
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hb0 := L.boundedBy.nonneg
  have b1 : ∀ x, |L.U ‖x‖ * ζ x - (Δ ζ) x| ≤ L.bound * G + G' := fun x => by
    have h1 := hG x
    have h2 := hG' x
    have h3 := L.boundedBy.abs_le ‖x‖
    rw [Real.norm_eq_abs] at h1 h2
    refine (abs_sub _ _).trans (add_le_add ?_ h2)
    rw [abs_mul]
    gcongr
  have s1 := fun t => integral_packet (c := c) hR hD h hζ.compact hζ.beyond cζ.measurable
    (fun x => (Real.norm_eq_abs _).symm.le.trans (hG x)) (fun x hx => image_eq_zero_of_notMem_tsupport hx) t
  have hm2 : Measurable fun x : Space3 => L.U ‖x‖ * ζ x - (Δ ζ) x := by
    have m1 : Measurable fun x : Space3 => L.U ‖x‖ := hU.comp measurable_norm
    have m2 : Measurable ζ := cζ.measurable
    have m3 : Measurable (Δ ζ) := cΔ.measurable
    exact (m1.mul m2).sub m3
  have s2 := integral_packet (c := c) hR hD h hζ.compact hζ.beyond
    (g := fun x => L.U ‖x‖ * ζ x - (Δ ζ) x) hm2 b1
    (fun x hx => by
      simp only [image_eq_zero_of_notMem_tsupport hx, laplacian_eq_zero_of_notMem hx, mul_zero, sub_zero]) t
  obtain ⟨P, hP⟩ : ∃ P : Space3 → ℂ, ∀ K, P K = ∫ x, ζ x • L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x := ⟨_, fun _ => rfl⟩
  -- each exact wave has its energy
  have hE : ∀ K ∈ shell k₁ k₂, ∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x =
      (‖K‖ ^ 2 : ℝ) * P K := fun K hK => by
    obtain ⟨hk0, he⟩ := shell_facts h.pos hK
    have hw := isScatteringWave_waveInSpace hR hD hk0 he
    have h1 := hw.equation ζ hζ
    have i1 := hζ.integrable (L.coeff_boundedBy ‖K‖) hw.continuousOn
    have i2 : Integrable fun x => ζ x • L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x := by
      refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ζ) fun x hx => ?_).1
        ((cζ.continuousOn.smul (hw.continuousOn.mono hζ.beyond)).integrableOn_compact hζ.compact)
      by_contra h2
      exact hx (by simp only [image_eq_zero_of_notMem_tsupport h2, zero_smul])
    have e : ∀ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x =
        ((‖K‖ ^ 2 : ℝ) : ℂ) * (ζ x • L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x) -
          ((Δ ζ) x - L.coeff ‖K‖ ‖x‖ * ζ x) • L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x := fun x => by
      simp only [Complex.real_smul, coeff]
      push_cast
      ring
    rw [integral_congr_ae (ae_of_all _ e), integral_sub (i2.const_mul _) i1, h1, sub_zero, integral_const_mul, hP]
  have hφP : Integrable fun K => φ K * P K := by
    have h1 := (s1 0).1
    simp only [← hP] at h1
    refine h1.congr (ae_of_all _ fun K => ?_)
    simp [energyPhase]
  simp only [(s1 _).2, s2.2, ← hP]
  have e3 : superpose φ c t (fun K => ∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x) =
      superpose φ c t fun K => (‖K‖ ^ 2 : ℝ) * P K := h.superpose_congr hE
  rw [e3, superpose, ← integral_const_mul]
  -- the slope under the integral
  have dph : ∀ K : Space3, ∀ s : ℝ, HasDerivAt (fun s => energyPhase c s ‖K‖ * (φ K * P K))
      (energyPhase c s ‖K‖ * (-(Complex.I * (c * ‖K‖ ^ 2 : ℝ))) * (φ K * P K)) s := fun K s => by
    have h1 : HasDerivAt (fun s : ℝ => -(Complex.I * ((c * ‖K‖ ^ 2 * s : ℝ) : ℂ)))
        (-(Complex.I * ((c * ‖K‖ ^ 2 : ℝ) : ℂ))) s := by
      have h2 : HasDerivAt (fun s : ℝ => c * ‖K‖ ^ 2 * s) (c * ‖K‖ ^ 2) s := by
        simpa using (hasDerivAt_id' s).const_mul (c * ‖K‖ ^ 2)
      exact (h2.ofReal_comp.const_mul Complex.I).neg
    exact h1.cexp.mul_const _
  have cph : ∀ s, Continuous fun K : Space3 => energyPhase c s ‖K‖ := fun s =>
    (continuous_energyPhase c s).comp continuous_norm
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := univ) (x₀ := t)
    (F := fun s K => energyPhase c s ‖K‖ * (φ K * P K))
    (F' := fun s K => energyPhase c s ‖K‖ * (-(Complex.I * (c * ‖K‖ ^ 2 : ℝ))) * (φ K * P K))
    (bound := fun K => |c| * k₂ ^ 2 * ‖φ K * P K‖) univ_mem
    (Eventually.of_forall fun s => (cph s).aestronglyMeasurable.mul hφP.aestronglyMeasurable)
    (hφP.bdd_mul (cph t).aestronglyMeasurable (ae_of_all _ fun K => (norm_energyPhase c t ‖K‖).le))
    (((cph t).mul (by fun_prop)).aestronglyMeasurable.mul hφP.aestronglyMeasurable)
    (ae_of_all _ fun K s _ => ?_) (hφP.norm.const_mul _) (ae_of_all _ fun K s _ => dph K s)).2
  · refine key.congr_deriv (integral_congr_ae (ae_of_all _ fun K => ?_))
    push_cast
    ring
  · rw [norm_mul, norm_mul, norm_energyPhase, one_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖K‖)]
    by_cases hK : K ∈ shell k₁ k₂
    · have := hK.2
      gcongr
    · rw [h.range K hK, zero_mul, norm_zero, mul_zero, mul_zero]

/-- Close to the core the distance times the exact waves of a range has one bound. -/
private lemma exists_near_bound : ∃ C, ∀ K ∈ shell k₁ k₂, ∀ x : Space3, L.core < ‖x‖ → ‖x‖ ≤ L.core + 1 →
    ‖x‖ * ‖L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x‖ ≤ C := by
  obtain ⟨H, hH0, hH⟩ := exists_range_bound hR hD h.pos h.le
  refine ⟨L.core + 1 + 2 * H, fun K hK x hx1 hx2 => ?_⟩
  have hx0 := L.core_nonneg.trans_lt hx1
  obtain ⟨h1, h2⟩ := hH ‖K‖ hK _ (shell_facts h.pos hK).2 x
  have h3 := h2 hx1
  have e : L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x = Complex.exp (Complex.I * (inner ℝ (‖K‖ • ‖K‖⁻¹ • K) x : ℝ)) +
      L.outgoing ‖K‖ (‖K‖⁻¹ • K) x + L.rest ‖K‖ (‖K‖⁻¹ • K) x := by rw [rest]; ring
  have h4 : (1 + ‖x‖) ^ (-(5 / 8) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h5 : ‖L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x‖ ≤ 1 + H / ‖x‖ + H / ‖x‖ := by
    rw [e]
    refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) (h3.trans ?_))
    · rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le
    · rw [outgoing, norm_div, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, norm_norm]
      gcongr
    · gcongr
      exact mul_le_of_le_one_right hH0 h4
  calc ‖x‖ * ‖L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x‖ ≤ ‖x‖ * (1 + H / ‖x‖ + H / ‖x‖) := by gcongr
    _ = ‖x‖ + 2 * H := by field_simp; ring
    _ ≤ _ := by linarith

/-- The distance times the packet vanishes at the core, at all times at once. -/
theorem packet_core_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : Space3 in comap norm (𝓝[>] L.core), ∀ c t, ‖x‖ * ‖L.packet φ c t x‖ ≤ ε := by
  obtain ⟨C, hC⟩ := exists_near_bound hR hD h
  have hev : ∀ᶠ x : Space3 in comap norm (𝓝[>] L.core), L.core < ‖x‖ ∧ ‖x‖ ≤ L.core + 1 := by
    refine Filter.Eventually.comap (p := fun r => L.core < r ∧ r ≤ L.core + 1) ?_ _
    filter_upwards [Ioo_mem_nhdsGT (lt_add_one L.core)] with r hr using ⟨hr.1, hr.2.le⟩
  have h0 : ∫ _K : Space3, (0 : ℝ) = 0 := integral_zero _ _
  have hm : ∀ x : Space3, L.core < ‖x‖ → Integrable fun K => ‖φ K * L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x‖ := fun x hx =>
    (h.integrable_mul (continuousOn_waveInSpace_vector hR hD h hx)).norm
  have hlim : Tendsto (fun x : Space3 => ∫ K, ‖x‖ * ‖φ K * L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x‖)
      (comap norm (𝓝[>] L.core)) (𝓝 0) := by
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun K => C * ‖φ K‖) ?_ ?_
      (h.integrable.norm.const_mul _) (ae_of_all _ fun K => ?_)
    · filter_upwards [hev] with x hx using ((hm x hx.1).const_mul _).aestronglyMeasurable
    · filter_upwards [hev] with x hx
      refine ae_of_all _ fun K => ?_
      rw [Real.norm_of_nonneg (by positivity), norm_mul]
      by_cases hK : K ∈ shell k₁ k₂
      · calc ‖x‖ * (‖φ K‖ * ‖L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x‖) =
            ‖x‖ * ‖L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x‖ * ‖φ K‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hC K hK x hx.1 hx.2) (norm_nonneg _)
      · rw [h.range K hK]; simp
    · by_cases hK : K ∈ shell k₁ k₂
      · obtain ⟨hk0, he⟩ := shell_facts h.pos hK
        have h1 := (isScatteringWave_waveInSpace hR hD hk0 he).core.const_mul ‖φ K‖
        rw [mul_zero] at h1
        exact h1.congr fun x => by rw [norm_mul]; ring
      · simp only [h.range K hK, zero_mul, norm_zero, mul_zero]; exact tendsto_const_nhds
  filter_upwards [hlim.eventually_lt_const hε, hev] with x hx hx1 c t
  refine le_trans ?_ hx.le
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine norm_integral_le_of_norm_le (hm x hx1.1) (ae_of_all _ fun K => ?_)
  rw [norm_mul, norm_energyPhase, one_mul]

/-- The distance times the packet vanishes at the core. -/
theorem packet_core (t : ℝ) :
    Tendsto (fun x => ‖x‖ * ‖L.packet φ c t x‖) (comap norm (𝓝[>] L.core)) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [packet_core_uniform hR hD h (half_pos hε)] with x hx
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  exact (hx c t).trans_lt (half_lt_self hε)

end LongTail

end PhyslibColdAtoms.Scattering
