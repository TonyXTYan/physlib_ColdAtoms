/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.OpticalTheorem
import PhyslibColdAtoms.Scattering.OutMomenta

/-!
# No atoms are lost in the collision

## Overview

Two atoms with a hard core and the whole tail `|U| ≤ D/r⁶` collide as a wave packet with the momentum
amplitudes `φ`. Afterwards they have the amplitudes `φ_out = φ + φ_sc` of `OutMomenta`. The two parts
interfere in the directions of the beam, and there the beam loses exactly the atoms that are scattered
out of it: `∫ |φ_out|² = ∫ |φ|²`. The scattering operator keeps the norm.

## Key results

* `LongTail.im_partialAmplitude` : `Im f_l = k|f_l|²` for every wave, with the core and the whole tail.
* `LongTail.optical_theorem` : `σ = ∫ |f(e → n)|² dΩ(n) = (4π/k) Im f(e → e)`, with every partial wave.
* `LongTail.integral_norm_sq_outMomenta_sphere` : the balance at each energy.
* `LongTail.integral_norm_sq_outMomenta` : **no atoms are lost**, `∫ |φ_out|² = ∫ |φ|²`.
* `LongTail.beam_loss` : what is missing from the beam is what is found in all other directions.
* `LongTail.atoms_before`, `LongTail.atoms_after` : the probability to find the exact packet anywhere
  beyond the core tends to the same number long before and long after the collision.

## Hypotheses

Those of `PacketParts`: a packet with momenta in a bounded range away from zero. The statements in time
are limits `t → ±∞`. That the exact packet holds the same number of atoms at every time in between is
not shown here, nor that every packet after the collision comes from one before it.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter TimeOfFlight
open scoped Topology

lemma IsPacket.integrable_norm_sq {k₁ k₂ : ℝ} {χ : Space3 → ℂ} (h : IsPacket k₁ k₂ χ) : Integrable fun K => ‖χ K‖ ^ 2 := by
  refine (h.continuous.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_shell k₁ k₂) fun K hK => ?_)
  simp only [Pi.pow_apply, h.range K hK, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

namespace LongTail

variable {L : LongTail} {φ : Space3 → ℂ} {c : ℝ} {D R k k₁ k₂ : ℝ}
  (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
include hR hD

/-! ## A. Every partial wave keeps its atoms -/

/-- **The optical theorem of each wave**, with the core and the whole tail: `Im f_l = k|f_l|²`. -/
theorem im_partialAmplitude (hk : 0 < k) (l : ℕ) :
    (L.partialAmplitude l k).im = k * ‖L.partialAmplitude l k‖ ^ 2 := by
  obtain ⟨-, -, hne⟩ := tendsto_factors hR hD hk l
  have h0 : L.farSin l k ^ 2 + L.farCos l k ^ 2 ≠ 0 := by
    rcases hne with h | h
    · have := sq_nonneg (L.farCos l k); positivity
    · have := sq_nonneg (L.farSin l k); positivity
  have h : ‖(L.farSin l k - Complex.I * L.farCos l k : ℂ)‖ ^ 2 = L.farSin l k ^ 2 + L.farCos l k ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [partialAmplitude, norm_div, div_pow, h, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.div_im,
    ← Complex.sq_norm, h]
  simp
  field_simp

/-- **The optical theorem in space**: a beam of the wavenumber `k` scatters into all directions together
`σ = ∫ |f(e → n)|² dΩ(n) = (4π/k) Im f(e → e)`. -/
theorem optical_theorem (hk : 0 < k) (e : Direction) :
    ∫ n, ‖L.fullAmplitude k e n‖ ^ 2 ∂solidAngle = 4 * Real.pi / k * (L.fullAmplitude k e e).im :=
  integral_norm_sq_waveSum (summable_partialAmplitude hR hD hk) hk (im_partialAmplitude hR hD hk) e

/-! ## B. The packet after the collision -/

variable (h : IsPacket k₁ k₂ φ)
include h

/-- On every sphere of momenta the beam and the scattered atoms hold what the beam held before. -/
theorem integral_norm_sq_outMomenta_sphere (hk : 0 < k) :
    ∫ n : Direction, ‖L.outMomenta φ (k • (n : Space3))‖ ^ 2 ∂solidAngle =
      ∫ n : Direction, ‖φ (k • (n : Space3))‖ ^ 2 ∂solidAngle := by
  have hg : Continuous fun n : Direction => φ (k • (n : Space3)) :=
    h.continuous.comp (continuous_subtype_val.const_smul k)
  have := integral_norm_sq_add_scattered (summable_partialAmplitude hR hD hk) hk (im_partialAmplitude hR hD hk) hg
  rw [← this]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  dsimp only
  rw [outMomenta, scatteredMomenta_smul φ n hk]
  rfl

/-- **No atoms are lost**: `∫ |φ_out|² = ∫ |φ|²`, the beam and the scattered atoms together. -/
theorem integral_norm_sq_outMomenta : ∫ K, ‖L.outMomenta φ K‖ ^ 2 = ∫ K, ‖φ K‖ ^ 2 := by
  rw [integral_space_eq (isPacket_outMomenta hR hD h).integrable_norm_sq, integral_space_eq h.integrable_norm_sq]
  refine setIntegral_congr_fun measurableSet_Ioi fun k hk => ?_
  simp only [smul_eq_mul]
  rw [integral_norm_sq_outMomenta_sphere hR hD h hk]

/-- **What the beam loses is what is scattered out of it**: with the beam in the directions `C`, the atoms
missing there are those found in all other directions. -/
theorem beam_loss {C : Set Space3} (hC : MeasurableSet C) (h0 : ∀ K ∉ C, φ K = 0) :
    (∫ K in C, ‖φ K‖ ^ 2) - ∫ K in C, ‖L.outMomenta φ K‖ ^ 2 = ∫ K in Cᶜ, ‖L.scatteredMomenta φ K‖ ^ 2 := by
  have e1 := integral_add_compl hC (isPacket_outMomenta hR hD h).integrable_norm_sq
  have e2 := integral_add_compl hC h.integrable_norm_sq
  have e3 : ∫ K in Cᶜ, ‖φ K‖ ^ 2 = 0 := by
    rw [setIntegral_congr_fun hC.compl (g := fun _ => (0 : ℝ)) fun K hK => by simp [h0 K hK]]; simp
  have e4 : ∫ K in Cᶜ, ‖L.outMomenta φ K‖ ^ 2 = ∫ K in Cᶜ, ‖L.scatteredMomenta φ K‖ ^ 2 :=
    setIntegral_congr_fun hC.compl fun K hK => by simp only [outMomenta, h0 K hK, zero_add]
  rw [integral_norm_sq_outMomenta hR hD h] at e1
  linarith

omit hR hD in
/-- A free packet holds the same number of atoms at all times. -/
lemma integral_norm_sq_freePacket (t : ℝ) :
    ∫ x, ‖freePacket φ c t x‖ ^ 2 = (2 * Real.pi) ^ 3 * ∫ K, ‖φ K‖ ^ 2 := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := spectrum_facts h
  have e := (integral_norm_sq_wave_spectrum (ħ := 2 * c) (m := 1) h1 h2 t).2
  have e2 := Measure.integral_comp_smul_of_nonneg (volume : Measure Space3) (fun K => ‖φ K‖ ^ 2) (2 * Real.pi)
    (hR := by positivity)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at e2
  have e3 : ∀ x, ‖freePacket φ c t x‖ ^ 2 = ((2 * Real.pi) ^ 3) ^ 2 *
      ‖TimeOfFlight.wave (2 * c) 1 (0 : Space3) (fun w => φ ((2 * Real.pi) • w)) x t‖ ^ 2 := fun x => by
    rw [IsPacket.freePacket_eq, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  simp only [e3]
  rw [integral_const_mul, e, e2]
  field_simp

/-- **Long before the collision** the packet holds the atoms of the beam. -/
theorem atoms_before (hc : 0 < c) : Tendsto (fun t => ∫ x, ‖L.wholePacket φ c t x‖ ^ 2) atBot
    (𝓝 ((2 * Real.pi) ^ 3 * ∫ K, ‖φ K‖ ^ 2)) := by
  have ho := measurableSet_beyond L.core
  have mf := fun t => memLp_freePacket (c := c) h t
  have mw := fun t => memLp_wholePacket (c := c) hR hD h t
  have sq : ∀ {f : Space3 → ℂ}, MemLp f 2 → Integrable fun x => ‖f x‖ ^ 2 := fun {f} hf =>
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have ew : ∀ t, ∫ x, ‖L.wholePacket φ c t x‖ ^ 2 = ∫ x in {x : Space3 | L.core < ‖x‖}, ‖L.wholePacket φ c t x‖ ^ 2 := fun t => by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [wholePacket, indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
  have e1 : ∀ t, ((2 * Real.pi) ^ 3 * ∫ K, ‖φ K‖ ^ 2) - ∫ x in {x : Space3 | L.core < ‖x‖}ᶜ, ‖freePacket φ c t x‖ ^ 2 =
      ∫ x in {x : Space3 | L.core < ‖x‖}, ‖freePacket φ c t x‖ ^ 2 := fun t => by
    have := integral_add_compl ho (sq (mf t))
    rw [integral_norm_sq_freePacket h] at this
    linarith
  have t1 := (tendsto_freePacket_core (c := c) h atBot_le_cocompact hc.ne' L.core).const_sub ((2 * Real.pi) ^ 3 * ∫ K, ‖φ K‖ ^ 2)
  rw [sub_zero] at t1
  have t2 := (packet_before hR hD h hc).congr fun t => setIntegral_congr_fun ho
    (g := fun x => ‖L.wholePacket φ c t x - freePacket φ c t x‖ ^ 2) fun x hx => by
      simp only [wholePacket, indicator_of_mem hx]
  simp only [ew]
  exact (tendsto_sq_of_sub (μ := volume.restrict {x : Space3 | L.core < ‖x‖}) (T := atBot)
    (f := fun t => L.wholePacket φ c t) (g := fun t => freePacket φ c t)
    (fun t => (mw t).aestronglyMeasurable.restrict) (fun t => (sq ((mw t).sub (mf t))).integrableOn)
    (fun t => (sq (mf t)).integrableOn) t2 (t1.congr e1)).2

/-- **Long after the collision as many atoms are found as the beam held**, in all of space. -/
theorem atoms_after (hc : 0 < c) : Tendsto (fun t => ∫ x, ‖L.wholePacket φ c t x‖ ^ 2) atTop
    (𝓝 ((2 * Real.pi) ^ 3 * ∫ K, ‖φ K‖ ^ 2)) := by
  have h1 := packet_in_every_cone (c := c) hR hD h hc isCone_univ
  simp only [Measure.restrict_univ] at h1
  rwa [integral_norm_sq_outMomenta hR hD h] at h1

end LongTail

end PhyslibColdAtoms.Scattering
