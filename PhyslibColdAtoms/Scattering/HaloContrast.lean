/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PhyslibColdAtoms.Scattering.PacketBell
import PhyslibColdAtoms.Scattering.PacketScattering

/-!
# The contrast of a Bell test on a collision halo

## Overview

Two atoms collide as wave packets in a potential that depends on the distance only. Two selections
of the relative wave vector, `p + x` and `p' + x` with `|p| = |p'|` and `x` in a small region `B`,
are the two branches of a Bell test: a Bragg pulse carries `p + x` to `p' + x` on atom one and the
opposite one on atom two. `PacketBell` gives the contrast as the overlap of the two branches. Here
the collision itself gives the branches.

## Key results

* `halo_visibility_ge` : **the contrast after a collision of any two wave packets**, for every
  radial, bounded potential and to all orders. It is at least `1 - (A + ε)²/N`, where `N` is the
  weight of the two selections, `ε` is the bound of `norm_anisotropy_le` for everything beyond the
  s-wave, and `A` measures how much the wave changes across one selection when the offset is
  mirrored at the plane between the two directions.
* `norm_sq_offset_sub`, `radial_mismatch_le` : why `A` is small: the energies of `p + x` and of its
  mirror image differ by `2⟨p - p', x⟩`, the Doppler shift of the Bragg pulse.
* `gaussShell_visibility` : a closed formula for a Gaussian selection of width `w` on a halo whose
  thickness is `s`, for directions at the angle `ϑ`:
  `𝒱 = (1 + ρ² sin²ϑ/(4(1 + ρ)))^{-1/2}` with `ρ = w²/s²`. Opposite directions have full contrast;
  `gaussShell_violation_iff` : there is a violation iff `ρ² sin²ϑ < 4(1 + ρ)`.

## Hypotheses

The initial packet has no weight in the two selections. In the closed formula the halo is flat
across a selection.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. Two selections and a mirror between them -/

lemma norm_sq_toLp {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  have h := L2.inner_def (𝕜 := ℂ) (hf.toLp f) (hf.toLp f)
  simp only [inner_self_eq_norm_sq_to_K] at h
  have e : ∫ x, ((‖(hf.toLp f) x‖ : ℂ)) ^ 2 ∂ν = ((∫ x, ‖f x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]; push_cast; rfl
  have h' : ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖f x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [← e]; push_cast; exact h
  exact Complex.ofReal_injective h'

/-- The triangle inequality for the root of `∫|f|²`. -/
lemma sqrt_integral_add_le {X : Type*} [MeasurableSpace X] {ν : Measure X} {f g : X → ℂ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) : Real.sqrt (∫ x, ‖f x + g x‖ ^ 2 ∂ν) ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂ν) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂ν) := by
  have h1 := norm_add_le (hf.toLp f) (hg.toLp g)
  rw [← MemLp.toLp_add] at h1
  have e : ∀ {h : X → ℂ} (hh : MemLp h 2 ν), Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂ν) = ‖hh.toLp h‖ :=
    fun hh => by rw [← norm_sq_toLp hh, Real.sqrt_sq (norm_nonneg _)]
  rw [e hf, e hg]
  exact (e (hf.add hg)).le.trans h1

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

/-- The branch of a wave at the wave vectors `p + x`. -/
noncomputable def branch (D : Packet S) (p : S) (x : S) : ℂ := D (p + x)

lemma memLp_branch (D : Packet S) (p : S) (B : Set S) :
    MemLp (branch D p) 2 (volume.restrict B) :=
  ((Lp.memLp D).comp_measurePreserving (measurePreserving_add_left volume p)).restrict B

/-- **Two selections that a mirror `σ` exchanges.** If the wave changes under the mirror by at most
`ε`, the two branches overlap up to `ε` and the change across one selection. -/
theorem visibility_ge_of_mirror {σ : S ≃ₗᵢ[ℝ] S} (hσ : ∀ x, σ (σ x) = x) {D : Packet S} {ε : ℝ}
    (hε : ‖turnedOp σ D - D‖ ≤ ε) {p p' : S} (hp : σ p = p') {B : Set S} (hB : MeasurableSet B)
    (hσB : ∀ x ∈ B, σ x ∈ B) (h0 : 0 < branchWeight (volume.restrict B) (branch D p) (branch D p')) :
    1 - (Real.sqrt (∫ x in B, ‖D (p + x) - D (p + σ x)‖ ^ 2) + ε) ^ 2 /
        branchWeight (volume.restrict B) (branch D p) (branch D p') ≤
      visibility (volume.restrict B) (branch D p) (branch D p') := by
  have hu := memLp_branch D p B
  have hw := memLp_branch D p' B
  have mσ : MeasurePreserving σ (volume.restrict B) (volume.restrict B) := by
    have h1 := σ.measurePreserving.restrict_preimage hB
    have h2 : σ ⁻¹' B = B := Set.ext fun x => ⟨fun h => by
      have := hσB _ h
      rwa [hσ] at this, hσB x⟩
    rwa [h2] at h1
  have huσ : MemLp (fun x => D (p + σ x)) 2 (volume.restrict B) := hu.comp_measurePreserving mσ
  have hv := one_sub_le_visibility hu hw h0 0
  simp only [ph_zero, one_mul] at hv
  refine le_trans ?_ hv
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  -- the part that comes from the change of the wave under the mirror
  have h1 : ∫ x in B, ‖D (p + σ x) - D (p' + x)‖ ^ 2 ≤ ε ^ 2 := by
    have e1 : ∀ x, p' + x = σ (p + σ x) := fun x => by rw [map_add, hp, hσ]
    have e2 : ∫ x in B, ‖D (p + σ x) - D (p' + x)‖ ^ 2 =
        ∫ x in B, ‖D (p + x) - D (σ (p + x))‖ ^ 2 := by
      simp only [e1]
      exact mσ.integral_comp σ.toHomeomorph.measurableEmbedding
        fun x => ‖D (p + x) - D (σ (p + x))‖ ^ 2
    have i1 : Integrable fun k => ‖D k - D (σ k)‖ ^ 2 :=
      ((Lp.memLp D).sub ((Lp.memLp D).comp_measurePreserving σ.measurePreserving)).integrable_norm_pow
        (by norm_num)
    have i2 : Integrable fun x => ‖D (p + x) - D (σ (p + x))‖ ^ 2 := i1.comp_add_left p
    rw [e2]
    calc ∫ x in B, ‖D (p + x) - D (σ (p + x))‖ ^ 2 ≤ ∫ x, ‖D (p + x) - D (σ (p + x))‖ ^ 2 :=
          setIntegral_le_integral i2 (ae_of_all _ fun x => by positivity)
      _ = ∫ k, ‖D k - D (σ k)‖ ^ 2 := integral_add_left_eq_self (fun k => ‖D k - D (σ k)‖ ^ 2) p
      _ = ‖turnedOp σ D - D‖ ^ 2 := by
          rw [norm_sq_packet]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_turned_sub σ D] with k e
          rw [e, norm_sub_rev]
      _ ≤ ε ^ 2 := by gcongr
  have h2 : Real.sqrt (∫ x in B, ‖branch D p x - branch D p' x‖ ^ 2) ≤
      Real.sqrt (∫ x in B, ‖D (p + x) - D (p + σ x)‖ ^ 2) + ε := by
    have h3 := sqrt_integral_add_le (hu.sub huσ) (huσ.sub hw)
    simp only [Pi.sub_apply, sub_add_sub_cancel] at h3
    refine h3.trans (add_le_add le_rfl ?_)
    exact (Real.sqrt_le_sqrt h1).trans (Real.sqrt_sq hε0).le
  have h4 : ∫ x in B, ‖branch D p x - branch D p' x‖ ^ 2 ≤
      (Real.sqrt (∫ x in B, ‖D (p + x) - D (p + σ x)‖ ^ 2) + ε) ^ 2 := by
    refine (Real.sqrt_le_left (by positivity)).1 h2
  gcongr

variable {W ω : S → ℝ} {hW : Measurable W} {hω : Measurable ω} {C : ℝ} {hC : ∀ r, |W r| ≤ C}
  {φ : Packet S} {ħ : ℝ} {c : ℝ → Packet S}

/-- The mirror that exchanges two wave vectors of the same length. -/
noncomputable def mirror (p p' : S) : S ≃ₗᵢ[ℝ] S := (ℝ ∙ (p - p'))ᗮ.reflection

/-- **The contrast of a Bell test after a collision of wave packets.** The potential and the kinetic
energy depend on the length only; the potential acts to all orders; the initial packet `φ` is
arbitrary, but has no weight in the two selections `p + B` and `p' + B`. Then the contrast is at
least `1 - (A + ε)²/N` with `ε = (t/ħ)4π∫|k||φ|(∫W²|r|²)^{1/2}`. -/
theorem halo_visibility_ge (h : IsWave ħ (freeMotion ω hω) (potentialOp W hW C hC) φ c)
    (hħ : 0 < ħ) (hωr : ∀ k k', ‖k‖ = ‖k'‖ → ω k = ω k') (hWr : ∀ r r', ‖r‖ = ‖r'‖ → W r = W r')
    (h1 : Integrable φ) (hk : Integrable fun k => ‖k‖ * ‖φ k‖)
    (hr : Integrable fun r => W r ^ 2 * ‖r‖ ^ 2) {t : ℝ} (ht : 0 ≤ t) {p p' : S} (hp : ‖p‖ = ‖p'‖)
    {B : Set S} (hB : MeasurableSet B) (hσB : ∀ x ∈ B, mirror p p' x ∈ B)
    (h2 : ∀ᵐ x, x ∈ B → φ (p + x) = 0) (h2' : ∀ᵐ x, x ∈ B → φ (p' + x) = 0)
    (h0 : 0 < branchWeight (volume.restrict B) (branch (c t) p) (branch (c t) p')) :
    1 - (Real.sqrt (∫ x in B, ‖c t (p + x) - c t (p + mirror p p' x)‖ ^ 2) +
          t / ħ * (4 * Real.pi * (∫ k, ‖k‖ * ‖φ k‖) * Real.sqrt (∫ r, W r ^ 2 * ‖r‖ ^ 2))) ^ 2 /
        branchWeight (volume.restrict B) (branch (c t) p) (branch (c t) p') ≤
      visibility (volume.restrict B) (branch (c t) p) (branch (c t) p') := by
  set σ := mirror p p' with hσdef
  have hσ : ∀ x, σ (σ x) = x := fun x => Submodule.reflection_reflection _ x
  have hσp : σ p = p' := Submodule.reflection_sub hp
  have hε := norm_anisotropy_le σ h hħ (fun k => hωr _ _ (σ.norm_map k))
    (fun r => hWr _ _ (σ.norm_map r)) h1 hk hr ht
  -- in the selections the wave is the scattered wave
  have e : ∀ q : S, (∀ᵐ x, x ∈ B → φ (q + x) = 0) →
      ∀ᵐ x ∂(volume.restrict B), c t (q + x) = (c t - φ : Packet S) (q + x) := fun q hq => by
    rw [ae_restrict_iff' hB]
    filter_upwards [hq, (measurePreserving_add_left (volume : Measure S) q).quasiMeasurePreserving.ae
      (Lp.coeFn_sub (c t) φ)] with x hx hx' hxB
    rw [hx', Pi.sub_apply, hx hxB, sub_zero]
  have mσ : MeasurePreserving σ (volume.restrict B) (volume.restrict B) := by
    have h3 := σ.measurePreserving.restrict_preimage hB
    have h4 : σ ⁻¹' B = B := Set.ext fun x => ⟨fun h => by
      have := hσB _ h
      rwa [hσ] at this, hσB x⟩
    rwa [h4] at h3
  have ep := e p h2
  have ep' := e p' h2'
  have eσ := mσ.quasiMeasurePreserving.ae ep
  have eN : branchWeight (volume.restrict B) (branch (c t) p) (branch (c t) p') =
      branchWeight (volume.restrict B) (branch (c t - φ) p) (branch (c t - φ) p') := by
    refine integral_congr_ae ?_
    filter_upwards [ep, ep'] with x a b
    simp only [branch, a, b]
  have eO : branchOverlap (volume.restrict B) (branch (c t) p) (branch (c t) p') =
      branchOverlap (volume.restrict B) (branch (c t - φ) p) (branch (c t - φ) p') := by
    refine integral_congr_ae ?_
    filter_upwards [ep, ep'] with x a b
    simp only [branch, a, b]
  have eA : ∫ x in B, ‖c t (p + x) - c t (p + σ x)‖ ^ 2 =
      ∫ x in B, ‖(c t - φ : Packet S) (p + x) - (c t - φ : Packet S) (p + σ x)‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ep, eσ] with x a b
    rw [a, b]
  rw [eN] at h0
  have := visibility_ge_of_mirror hσ hε hσp hB hσB h0
  rw [visibility, eO, eN, eA]
  exact this

/-! ## B. How much the wave changes across a selection -/

omit [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] in
/-- The energies of `p + x` and of its mirror image differ by the Doppler shift `2⟨p - p', x⟩`. -/
theorem norm_sq_offset_sub {p p' : S} (hp : ‖p‖ = ‖p'‖) (x : S) :
    ‖p + x‖ ^ 2 - ‖p + mirror p p' x‖ ^ 2 = 2 * ⟪p - p', x⟫_ℝ := by
  have h1 : ⟪p, mirror p p' x⟫_ℝ = ⟪p', x⟫_ℝ := by
    rw [← (mirror p p').inner_map_map p, mirror, Submodule.reflection_reflection, Submodule.reflection_sub hp]
  rw [norm_add_sq_real, norm_add_sq_real, LinearIsometryEquiv.norm_map, h1, inner_sub_left]
  ring

/-- If the wave on the selection is a function `g` of the energy with the slope at most `L`, and the
selection reaches at most `η` along the Bragg momentum, the change across it is at most
`(2Lη)²` times its volume. -/
theorem radial_mismatch_le {D : Packet S} {g : ℝ → ℂ} {L η : ℝ} (hL : 0 ≤ L)
    (hg : ∀ a b, ‖g a - g b‖ ≤ L * |a - b|) {p p' : S} (hp : ‖p‖ = ‖p'‖) {B : Set S}
    (hBv : volume B ≠ ⊤)
    (hD : ∀ x ∈ B, D (p + x) = g (‖p + x‖ ^ 2)) (hσB : ∀ x ∈ B, mirror p p' x ∈ B)
    (hη : ∀ x ∈ B, |⟪p - p', x⟫_ℝ| ≤ η) :
    ∫ x in B, ‖D (p + x) - D (p + mirror p p' x)‖ ^ 2 ≤ (2 * L * η) ^ 2 * volume.real B := by
  have h1 : ∀ x ∈ B, ‖‖D (p + x) - D (p + mirror p p' x)‖ ^ 2‖ ≤ (2 * L * η) ^ 2 := fun x hx => by
    rw [Real.norm_of_nonneg (by positivity), hD x hx, hD _ (hσB x hx)]
    have h2 := hg (‖p + x‖ ^ 2) (‖p + mirror p p' x‖ ^ 2)
    rw [norm_sq_offset_sub hp, abs_mul, abs_two] at h2
    have h3 : L * (2 * |⟪p - p', x⟫_ℝ|) ≤ 2 * L * η := by
      have := mul_le_mul_of_nonneg_left (hη x hx) hL
      linarith
    have := h2.trans h3
    gcongr
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 hBv) h1

/-! ## C. A closed formula: Gaussian selections on a Gaussian halo -/

section Gauss

/-- One integration of a Gaussian in two variables. -/
lemma integral_gauss_inner (P Q : ℝ) {R : ℝ} (hR : 0 < R) (x : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-(P * x ^ 2 + 2 * Q * x * y + R * y ^ 2))) ∧
      ∫ y : ℝ, Real.exp (-(P * x ^ 2 + 2 * Q * x * y + R * y ^ 2)) =
        Real.sqrt (Real.pi / R) * Real.exp (-((P * R - Q ^ 2) / R) * x ^ 2) := by
  have e : (fun y : ℝ => Real.exp (-(P * x ^ 2 + 2 * Q * x * y + R * y ^ 2))) =
      fun y => Real.exp (-((P * R - Q ^ 2) / R) * x ^ 2) *
        Real.exp (-R * (y + Q * x / R) ^ 2) := by
    funext y
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [e]
  constructor
  · exact ((integrable_exp_neg_mul_sq hR).comp_add_right (Q * x / R)).const_mul _
  · rw [integral_const_mul, integral_add_right_eq_self (fun y => Real.exp (-R * y ^ 2)),
      integral_gaussian]
    ring

/-- `∫∫ e^{-(Px² + 2Qxy + Ry²)} = π/√(PR - Q²)`. -/
theorem integral_gauss_two {P Q R : ℝ} (hR : 0 < R) (hD : 0 < P * R - Q ^ 2) :
    Integrable (fun z : ℝ × ℝ => Real.exp (-(P * z.1 ^ 2 + 2 * Q * z.1 * z.2 + R * z.2 ^ 2))) ∧
      ∫ z : ℝ × ℝ, Real.exp (-(P * z.1 ^ 2 + 2 * Q * z.1 * z.2 + R * z.2 ^ 2)) =
        Real.pi / Real.sqrt (P * R - Q ^ 2) := by
  have hD' : 0 < (P * R - Q ^ 2) / R := by positivity
  have hm : AEStronglyMeasurable
      (fun z : ℝ × ℝ => Real.exp (-(P * z.1 ^ 2 + 2 * Q * z.1 * z.2 + R * z.2 ^ 2)))
      ((volume : Measure ℝ).prod volume) := by
    exact (by fun_prop : Continuous fun z : ℝ × ℝ =>
      Real.exp (-(P * z.1 ^ 2 + 2 * Q * z.1 * z.2 + R * z.2 ^ 2))).aestronglyMeasurable
  have hi : Integrable
      (fun z : ℝ × ℝ => Real.exp (-(P * z.1 ^ 2 + 2 * Q * z.1 * z.2 + R * z.2 ^ 2)))
      ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff hm).2 ⟨ae_of_all _ fun x => (integral_gauss_inner P Q hR x).1, ?_⟩
    simp only [Real.norm_eq_abs, Real.abs_exp, (integral_gauss_inner P Q hR _).2]
    exact (integrable_exp_neg_mul_sq hD').const_mul _
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  simp only [(integral_gauss_inner P Q hR _).2]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity)]
  rw [show Real.pi / R * (Real.pi / ((P * R - Q ^ 2) / R)) = Real.pi ^ 2 / (P * R - Q ^ 2) by
    field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq Real.pi_pos.le]

/-- The amplitude at the offset `(x, y)` from the centre of a selection. The offset lies in the plane
of the two directions, which are `(cos ϑ/2, ± sin ϑ/2)`. The selection has the Gaussian width `w`
and the halo the Gaussian thickness `s`; the sign `j` tells the two directions apart. -/
noncomputable def gaussShell (w s ϑ : ℝ) (j : ℝ) (z : ℝ × ℝ) : ℂ :=
  Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * w ^ 2) +
    (Real.cos (ϑ / 2) * z.1 + j * Real.sin (ϑ / 2) * z.2) ^ 2 / (4 * s ^ 2)))

variable {w s : ℝ}

lemma normSq_gaussShell (w s ϑ : ℝ) {j : ℝ} (hj : j ^ 2 = 1) (z : ℝ × ℝ) :
    ‖gaussShell w s ϑ j z‖ ^ 2 = Real.exp (-((1 / (2 * w ^ 2) + Real.cos (ϑ / 2) ^ 2 / (2 * s ^ 2)) *
      z.1 ^ 2 + 2 * (j * Real.cos (ϑ / 2) * Real.sin (ϑ / 2) / (2 * s ^ 2)) * z.1 * z.2 +
      (1 / (2 * w ^ 2) + Real.sin (ϑ / 2) ^ 2 / (2 * s ^ 2)) * z.2 ^ 2)) := by
  rw [gaussShell, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_nat_mul]
  congr 1
  push_cast
  linear_combination (-(Real.sin (ϑ / 2) ^ 2 * z.2 ^ 2 / (2 * s ^ 2))) * hj

lemma gauss_det (hw : 0 < w) (hs : 0 < s) (ϑ : ℝ) {j : ℝ} (hj : j ^ 2 = 1) :
    (1 / (2 * w ^ 2) + Real.cos (ϑ / 2) ^ 2 / (2 * s ^ 2)) *
      (1 / (2 * w ^ 2) + Real.sin (ϑ / 2) ^ 2 / (2 * s ^ 2)) -
      (j * Real.cos (ϑ / 2) * Real.sin (ϑ / 2) / (2 * s ^ 2)) ^ 2 =
      (1 + w ^ 2 / s ^ 2) / (2 * w ^ 2) ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq (ϑ / 2)
  field_simp
  linear_combination (s ^ 2 * w ^ 2) * h1 -
    (w ^ 4 * Real.cos (ϑ / 2) ^ 2 * Real.sin (ϑ / 2) ^ 2) * hj

lemma memLp_gaussShell (hw : 0 < w) (hs : 0 < s) (ϑ : ℝ) {j : ℝ} (hj : j ^ 2 = 1) :
    MemLp (gaussShell w s ϑ j) 2 := by
  refine (memLp_two_iff_integrable_sq_norm ?_).2 ?_
  · exact (by unfold gaussShell; fun_prop : Continuous (gaussShell w s ϑ j)).aestronglyMeasurable
  · simp only [normSq_gaussShell w s ϑ hj]
    exact (integral_gauss_two (by positivity) (by rw [gauss_det hw hs ϑ hj]; positivity)).1

lemma integral_normSq_gaussShell (hw : 0 < w) (hs : 0 < s) (ϑ : ℝ) {j : ℝ} (hj : j ^ 2 = 1) :
    ∫ z, ‖gaussShell w s ϑ j z‖ ^ 2 = Real.pi * (2 * w ^ 2) / Real.sqrt (1 + w ^ 2 / s ^ 2) := by
  simp only [normSq_gaussShell w s ϑ hj]
  rw [(integral_gauss_two (by positivity) (by rw [gauss_det hw hs ϑ hj]; positivity)).2,
    gauss_det hw hs ϑ hj, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

lemma branchWeight_gaussShell (hw : 0 < w) (hs : 0 < s) (ϑ : ℝ) :
    branchWeight volume (gaussShell w s ϑ 1) (gaussShell w s ϑ (-1)) =
      2 * (Real.pi * (2 * w ^ 2) / Real.sqrt (1 + w ^ 2 / s ^ 2)) := by
  rw [branchWeight, integral_add
    ((memLp_gaussShell hw hs ϑ (by norm_num)).integrable_norm_pow (by norm_num))
    ((memLp_gaussShell hw hs ϑ (by norm_num)).integrable_norm_pow (by norm_num)),
    integral_normSq_gaussShell hw hs ϑ (by norm_num),
    integral_normSq_gaussShell hw hs ϑ (by norm_num)]
  ring

/-- **The contrast for Gaussian selections on a halo of finite thickness**, for two directions at the
angle `ϑ`: `𝒱 = 1/√(1 + ρ² sin²ϑ/(4(1 + ρ)))` with `ρ = w²/s²`. -/
theorem gaussShell_visibility (hw : 0 < w) (hs : 0 < s) (ϑ : ℝ) :
    visibility volume (gaussShell w s ϑ 1) (gaussShell w s ϑ (-1)) =
      1 / Real.sqrt (1 + (w ^ 2 / s ^ 2) ^ 2 * Real.sin ϑ ^ 2 / (4 * (1 + w ^ 2 / s ^ 2))) := by
  set ρ := w ^ 2 / s ^ 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  set a := Real.cos (ϑ / 2) with ha
  set b := Real.sin (ϑ / 2) with hb
  have hab : b ^ 2 + a ^ 2 = 1 := Real.sin_sq_add_cos_sq (ϑ / 2)
  have hsin : Real.sin ϑ = 2 * b * a := by
    rw [hb, ha, ← Real.sin_two_mul]; congr 1; ring
  -- the overlap
  have hdet : (1 / (2 * w ^ 2) + a ^ 2 / (2 * s ^ 2)) * (1 / (2 * w ^ 2) + b ^ 2 / (2 * s ^ 2)) -
      0 ^ 2 = (1 + ρ + ρ ^ 2 * (a ^ 2 * b ^ 2)) / (2 * w ^ 2) ^ 2 := by
    rw [hρ]
    field_simp
    linear_combination (w ^ 2 * s ^ 2) * hab
  have h1 : branchOverlap volume (gaussShell w s ϑ 1) (gaussShell w s ϑ (-1)) =
      ((Real.pi * (2 * w ^ 2) / Real.sqrt (1 + ρ + ρ ^ 2 * (a ^ 2 * b ^ 2)) : ℝ) : ℂ) := by
    have e : ∀ z : ℝ × ℝ, conj (gaussShell w s ϑ 1 z) * gaussShell w s ϑ (-1) z =
        ((Real.exp (-((1 / (2 * w ^ 2) + a ^ 2 / (2 * s ^ 2)) * z.1 ^ 2 + 2 * 0 * z.1 * z.2 +
          (1 / (2 * w ^ 2) + b ^ 2 / (2 * s ^ 2)) * z.2 ^ 2)) : ℝ) : ℂ) := fun z => by
      rw [gaussShell, gaussShell, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    rw [branchOverlap]
    simp only [e]
    rw [integral_complex_ofReal,
      (integral_gauss_two (by positivity) (by rw [hdet]; positivity)).2, hdet,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    congr 1
    field_simp
  rw [visibility, h1, branchWeight_gaussShell hw hs, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), hsin, ← hρ]
  have e2 : 1 + ρ ^ 2 * (2 * b * a) ^ 2 / (4 * (1 + ρ)) =
      (1 + ρ + ρ ^ 2 * (a ^ 2 * b ^ 2)) / (1 + ρ) := by
    field_simp
    ring
  rw [e2, Real.sqrt_div (by positivity)]
  field_simp

/-- **Opposite directions on the halo keep the full contrast**, however thick the halo is. -/
theorem gaussShell_opposite (hw : 0 < w) (hs : 0 < s) :
    visibility volume (gaussShell w s Real.pi 1) (gaussShell w s Real.pi (-1)) = 1 := by
  rw [gaussShell_visibility hw hs]
  simp

/-- **When the momentum spread still allows a violation**: iff `ρ² sin²ϑ < 4(1 + ρ)`. -/
theorem gaussShell_violation_iff (hw : 0 < w) (hs : 0 < s) (ϑ : ℝ) :
    (∃ a₀ a₁ b₀ b₁, 2 < |bellS (fun φA φB => packetCorr volume (fun _ => splitter φA)
      (fun _ => splitter φB) (gaussShell w s ϑ 1) (gaussShell w s ϑ (-1))) a₀ a₁ b₀ b₁|) ↔
      (w ^ 2 / s ^ 2) ^ 2 * Real.sin ϑ ^ 2 < 4 * (1 + w ^ 2 / s ^ 2) := by
  rw [packet_violation_iff (memLp_gaussShell hw hs ϑ (by norm_num))
    (memLp_gaussShell hw hs ϑ (by norm_num))
    (by rw [branchWeight_gaussShell hw hs]; positivity), gaussShell_visibility hw hs,
    one_div_lt_one_div (by positivity) (by positivity), Real.sqrt_lt_sqrt_iff (by positivity),
    ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  norm_num

end Gauss

end PhyslibColdAtoms.Scattering
