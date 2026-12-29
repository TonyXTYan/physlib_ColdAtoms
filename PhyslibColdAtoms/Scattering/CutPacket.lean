/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FreeDecay
import PhyslibColdAtoms.Scattering.SmoothWaves
import PhyslibColdAtoms.Scattering.RadialSwitch
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# A free packet that is set to zero near the core

## Overview

The free packet with the final momenta of a collision, multiplied by a smooth function that is zero near the core and one
farther out, solves the equation of motion of the two atoms up to a source. The source lives where the packet meets the
potential or the cut. The packet leaves that region at least as fast as `1/t²`, and so the source falls like `1/t²`.

## Key results

* `coreCut` : one beyond the core, zero near it, and smooth.
* `coreCutBound` bounds the cut and its derivatives, weighted by `(1 + r)⁶`, in terms of the radii.
* `farOut` : a square-integrable function that falls like `1/r⁴`.
* `LongTail.source_bound` gives the coefficient of `1/t²` in terms of these radii and the potential.
* `LongTail.exists_source_bound` : **the source falls like `1/t²`**, below a fixed square-integrable function.

## Hypotheses

A bounded potential with `|U| ≤ D/r⁶` from some distance on. The amplitude of the packet is zero except for wave numbers from
`k₁ > 0` to `k₂`, and it has two bounded slopes along each ray (`RayBounds`).
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff ComplexConjugate

/-! ## A. A cut near the core -/

/-- Zero up to the distance `a` and one beyond `b`. -/
noncomputable def coreCut {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : Space3) : ℂ :=
  radialSwitch ha hab x

section Cut

variable {a b : ℝ} (ha : 0 < a) (hab : a < b)

lemma smooth_coreCut : ContDiff ℝ ∞ (coreCut ha hab) := smooth_radialSwitch ha hab

lemma coreCut_near {x : Space3} (hx : ‖x‖ ≤ a) : coreCut ha hab x = 0 :=
  radialSwitch_near ha hab hx

lemma norm_coreCut_le (x : Space3) : ‖coreCut ha hab x‖ ≤ 1 :=
  norm_radialSwitch_le ha hab x

lemma tsupport_coreCut_mul {c : ℝ} (hc : c < a) (f : Space3 → ℂ) : tsupport (fun x => coreCut ha hab x * f x) ⊆ {x | c < ‖x‖} := by
  have h1 : tsupport (fun x => coreCut ha hab x * f x) ⊆ {x : Space3 | a ≤ ‖x‖} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const continuous_norm)
    by_contra h
    exact hx (by beta_reduce; rw [coreCut_near ha hab (not_le.1 h).le, zero_mul])
  exact fun x hx => hc.trans_le (h1 hx)

/-- A common bound for the weighted cutoff, its slopes and Laplacian.
The radial switch makes all three bounds explicit in the two radii. -/
noncomputable def coreCutBound (_ha : 0 < a) (_hab : a < b) : ℝ :=
  let c := 3 / (b ^ 2 - a ^ 2)
  max 1 (max (2 * c * b) (4 * c ^ 2 * b ^ 2 + 6 * c)) * (1 + b) ^ 6

/-- The common weighted bound for the radii used for a unit hard sphere. -/
lemma coreCutBound_two_three :
    coreCutBound (a := 2) (b := 3) (by norm_num) (by norm_num) ≤ 70000 := by
  norm_num [coreCutBound]

/-- Weighted estimates on the entire space. All three quantities vanish beyond `b`. -/
lemma coreCut_bound : 0 ≤ coreCutBound ha hab ∧ ∀ x,
    ‖1 - coreCut ha hab x‖ * (1 + ‖x‖) ^ 6 ≤ coreCutBound ha hab ∧
    (∀ i, ‖fderiv ℝ (coreCut ha hab) x (axis i)‖ * (1 + ‖x‖) ^ 6 ≤ coreCutBound ha hab) ∧
    ‖(Δ (coreCut ha hab)) x‖ * (1 + ‖x‖) ^ 6 ≤ coreCutBound ha hab := by
  let c := 3 / (b ^ 2 - a ^ 2)
  have hb := ha.trans hab
  have hc : 0 < c := div_pos (by norm_num) (by nlinarith)
  let B := max 1 (max (2 * c * b) (4 * c ^ 2 * b ^ 2 + 6 * c))
  have hb₀ : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have h₀ : 0 ≤ coreCutBound ha hab := mul_nonneg hb₀ (by positivity)
  refine ⟨h₀, fun x => ?_⟩
  rcases le_total ‖x‖ b with hx | hx
  · have weight {y : ℝ} (hy : y ≤ B) : y * (1 + ‖x‖) ^ 6 ≤ coreCutBound ha hab :=
      (mul_le_mul_of_nonneg_right hy (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add le_rfl hx) 6) hb₀)
    refine ⟨weight ((norm_one_sub_radialSwitch_le ha hab x).trans (le_max_left _ _)),
      fun i => weight ?_, weight ?_⟩
    · exact (norm_fderiv_radialSwitch_le ha hab x i).trans
        ((mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * c)).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
    · refine (norm_laplacian_radialSwitch_le ha hab x).trans
        (le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _)))
      change 4 * c ^ 2 * ‖x‖ ^ 2 + 6 * c ≤ 4 * c ^ 2 * b ^ 2 + 6 * c
      gcongr
  · unfold coreCut
    simp only [radialSwitch_far ha hab hx, fderiv_radialSwitch_far ha hab hx,
      laplacian_radialSwitch_far ha hab hx, sub_self, norm_zero, zero_mul]
    exact ⟨h₀, fun _ => h₀, h₀⟩

/-- One bound for the cut, its slopes and its curvature. -/
lemma exists_coreCut_bound : ∃ B, 0 ≤ B ∧ ∀ x, ‖1 - coreCut ha hab x‖ * (1 + ‖x‖) ^ 6 ≤ B ∧
    (∀ i, ‖fderiv ℝ (coreCut ha hab) x (axis i)‖ * (1 + ‖x‖) ^ 6 ≤ B) ∧
    ‖(Δ (coreCut ha hab)) x‖ * (1 + ‖x‖) ^ 6 ≤ B := ⟨_, coreCut_bound ha hab⟩

end Cut

/-! ## B. The source -/

/-- A square-integrable function that falls like `1/r⁴`. -/
noncomputable def farOut (x : Space3) : ℝ := ((1 + ‖x‖) ^ 4)⁻¹

lemma farOut_nonneg (x : Space3) : 0 ≤ farOut x := by unfold farOut; positivity

lemma memLp_farOut : MemLp farOut 2 (volume : Measure Space3) := by
  have hc : Continuous farOut := by
    unfold farOut
    exact ((continuous_const.add continuous_norm).pow 4).inv₀ fun x => pow_ne_zero 4 (by rw [Pi.add_apply]; positivity)
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  have h1 := integrable_one_add_norm (E := Space3) (μ := volume) (r := 8) (by simp; norm_num)
  refine h1.congr (ae_of_all _ fun x => ?_)
  have h2 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  beta_reduce
  rw [Real.rpow_neg h2.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, farOut, inv_pow, ← pow_mul]

/-- What falls like `1/r⁶` still falls like `1/r⁴` after it is multiplied by `r²`. -/
lemma mul_sq_le_farOut {y B : ℝ} {x : Space3} (h : y * (1 + ‖x‖) ^ 6 ≤ B) : y * (1 + ‖x‖) ^ 2 ≤ B * farOut x := by
  have h2 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  rw [farOut, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ = y * (1 + ‖x‖) ^ 6 := by ring
    _ ≤ B := h

namespace LongTail

variable {L : LongTail} {D R : ℝ}

/-- Bounds the potential up to `max R 1` and the tail beyond it, weighted by `(1 + r)⁶`. -/
noncomputable def potentialBound (L : LongTail) (R D : ℝ) : ℝ :=
  L.bound * (1 + max R 1) ^ 6 + 64 * |D|

/-- Multiply by the sixth power of one plus the radius to obtain a uniform bound. -/
lemma potential_bound (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) :
    0 ≤ L.potentialBound R D ∧ ∀ r, 0 ≤ r → |L.U r| * (1 + r) ^ 6 ≤ L.potentialBound R D := by
  have b0 := L.bound_nonneg
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = max R 1 := ⟨_, rfl⟩
  have ρ1 : 1 ≤ ρ := hρ ▸ le_max_right _ _
  rw [potentialBound, ← hρ]
  refine ⟨by positivity, fun r hr => ?_⟩
  rcases le_or_gt r ρ with h | h
  · calc _ ≤ L.bound * (1 + ρ) ^ 6 := by gcongr; exact L.boundedBy.abs_le r
      _ ≤ _ := by linarith [abs_nonneg D]
  · have r1 : 1 < r := ρ1.trans_lt h
    have h1 := hD r ((hρ ▸ le_max_left _ _ : R ≤ ρ).trans_lt h)
    have h2 := (abs_nonneg _).trans h1
    calc _ ≤ D / r ^ 6 * (2 * r) ^ 6 := by gcongr; linarith
      _ = 64 * D := by field_simp; ring
      _ ≤ _ := by linarith [le_abs_self D, mul_nonneg b0 (by positivity : 0 ≤ (1 + ρ) ^ 6)]

/-- The potential far out. -/
lemma exists_potential_bound (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) : ∃ B, 0 ≤ B ∧ ∀ r, 0 ≤ r → |L.U r| * (1 + r) ^ 6 ≤ B :=
  ⟨_, L.potential_bound hD⟩

/-- The coefficient of `M / t²` in the pointwise estimates for the source and the part cut off.
The three terms come from the first derivatives, the Laplacian and the potential. -/
noncomputable def sourceBound (L : LongTail) (R D c k₁ k₂ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ℝ :=
  let B := coreCutBound ha hab
  |decay c k₁ k₂ * (2 * (3 * (B * (k₂ + 2))) + B + L.potentialBound R D)|

/-- A common pointwise bound for the source of the cut wave and the omitted part. -/
lemma source_bound (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) {a b c k₁ k₂ : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) :
    let B := L.sourceBound R D c k₁ k₂ ha hab
    ∀ {θ : Space3 → ℂ} {M t : ℝ}, IsPacket k₁ k₂ θ → RayBounds M θ → 0 < t → ∀ x,
      ‖-(2 * ∑ i, fderiv ℝ (coreCut ha hab) x (axis i) * fderiv ℝ (freePacket θ c t) x (axis i)) - (Δ (coreCut ha hab)) x * freePacket θ c t x +
        L.U ‖x‖ * (coreCut ha hab x * freePacket θ c t x)‖ ≤ B * M / t ^ 2 * farOut x ∧
      ‖freePacket θ c t x - coreCut ha hab x * freePacket θ c t x‖ ≤ B * M / t ^ 2 * farOut x := by
  intro B θ M t h hθ ht x
  have k0' : 0 ≤ k₂ := h.pos.le.trans h.le
  let B₁ := coreCutBound ha hab
  let B₂ := L.potentialBound R D
  obtain ⟨b1, h1⟩ := coreCut_bound ha hab
  obtain ⟨b2, h2⟩ := L.potential_bound hD
  obtain ⟨d, hd⟩ : ∃ d, d = decay c k₁ k₂ := ⟨_, rfl⟩
  have d0 : 0 ≤ d := hd ▸ h.decay_nonneg
  have hB : B = d * (2 * (3 * (B₁ * (k₂ + 2))) + B₁ + B₂) := by
    rw [hd]
    exact abs_of_nonneg (mul_nonneg h.decay_nonneg (by positivity))
  rw [hB]
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hθ.size 0)
  have f0 := farOut_nonneg x
  obtain ⟨p1, p2, p3⟩ := h1 x
  have q0 : ‖freePacket θ c t x‖ ≤ d * M / t ^ 2 * (1 + ‖x‖) ^ 2 := (h.norm_freePacket_le hc hθ ht x).trans_eq (by rw [hd]; ring)
  have q1 : ∀ i, ‖fderiv ℝ (freePacket θ c t) x (axis i)‖ ≤ d * M / t ^ 2 * (k₂ + 2) * (1 + ‖x‖) ^ 2 := fun i => by
    rw [h.fderiv_freePacket]
    exact ((h.slopeAmp i).norm_freePacket_le hc (h.axis_bounds hθ i) ht x).trans_eq (by rw [hd]; ring)
  have e0 : 0 ≤ d * M / t ^ 2 := by positivity
  -- a small factor times the packet
  have key : ∀ {y : ℂ} {z : ℂ} {B e : ℝ}, 0 ≤ e → ‖y‖ * (1 + ‖x‖) ^ 6 ≤ B → ‖z‖ ≤ e * (1 + ‖x‖) ^ 2 → ‖y * z‖ ≤ e * (B * farOut x) := fun {y z B e} he hy hz => by
    rw [norm_mul]
    calc _ ≤ ‖y‖ * (e * (1 + ‖x‖) ^ 2) := by gcongr
      _ = e * (‖y‖ * (1 + ‖x‖) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_sq_le_farOut hy) he
  have s1 : ‖∑ i, fderiv ℝ (coreCut ha hab) x (axis i) * fderiv ℝ (freePacket θ c t) x (axis i)‖ ≤ 3 * (d * M / t ^ 2 * (k₂ + 2) * (B₁ * farOut x)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => key (by positivity) (p2 i) (q1 i)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num [B₁]
  have s2 := key e0 p3 q0
  have s3 : ‖(L.U ‖x‖ : ℂ) * (coreCut ha hab x * freePacket θ c t x)‖ ≤ d * M / t ^ 2 * (B₂ * farOut x) := by
    refine key e0 (by rw [Complex.norm_real]; exact h2 _ (norm_nonneg x)) ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_coreCut_le ha hab x)).trans q0
  constructor
  · refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl s2)) s3).trans ?_)
    rw [norm_neg, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := mul_le_mul_of_nonneg_left s1 two_pos.le
    refine (add_le_add (add_le_add this le_rfl) le_rfl).trans (le_of_eq ?_)
    ring
  · rw [show freePacket θ c t x - coreCut ha hab x * freePacket θ c t x = (1 - coreCut ha hab x) * freePacket θ c t x by ring]
    refine (key e0 p1 q0).trans ?_
    rw [show d * (2 * (3 * (B₁ * (k₂ + 2))) + B₁ + B₂) * M / t ^ 2 * farOut x = d * M / t ^ 2 * (B₁ * farOut x) +
      d * M / t ^ 2 * ((2 * (3 * (B₁ * (k₂ + 2))) + B₂) * farOut x) by ring]
    exact le_add_of_nonneg_right (by positivity)

/-- **The source falls like `1/t²`**: how far a free packet that is set to zero near the core is from a solution. -/
lemma exists_source_bound (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) {a b c k₁ k₂ : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) : ∃ B, 0 ≤ B ∧
    ∀ {θ : Space3 → ℂ} {M t : ℝ}, IsPacket k₁ k₂ θ → RayBounds M θ → 0 < t → ∀ x,
      ‖-(2 * ∑ i, fderiv ℝ (coreCut ha hab) x (axis i) * fderiv ℝ (freePacket θ c t) x (axis i)) - (Δ (coreCut ha hab)) x * freePacket θ c t x +
        L.U ‖x‖ * (coreCut ha hab x * freePacket θ c t x)‖ ≤ B * M / t ^ 2 * farOut x ∧
      ‖freePacket θ c t x - coreCut ha hab x * freePacket θ c t x‖ ≤ B * M / t ^ 2 * farOut x :=
  ⟨L.sourceBound R D c k₁ k₂ ha hab, abs_nonneg _, L.source_bound hD ha hab hc⟩

end LongTail

end PhyslibColdAtoms.Scattering
