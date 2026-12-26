/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FreeDecay
import PhyslibColdAtoms.Scattering.SmoothWaves
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# A free packet that is set to zero near the core

## Overview

The free packet with the final momenta of a collision, multiplied by a smooth function that is zero near the core and one
farther out, solves the equation of motion of the two atoms up to a source. The source lives where the packet meets the
potential or the cut. The packet leaves that region at least as fast as `1/t²`, and so the source falls like `1/t²`.

## Key results

* `coreCut` : one beyond the core, zero near it, and smooth.
* `farOut` : a square-integrable function that falls like `1/r⁴`.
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
noncomputable def coreCut {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : Space3) : ℂ := 1 - ((⟨a, b, ha, hab⟩ : ContDiffBump (0 : Space3)) x : ℝ)

section Cut

variable {a b : ℝ} (ha : 0 < a) (hab : a < b)

lemma smooth_coreCut : ContDiff ℝ ∞ (coreCut ha hab) := contDiff_const.sub (Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _))

lemma coreCut_near {x : Space3} (hx : ‖x‖ ≤ a) : coreCut ha hab x = 0 := by
  rw [coreCut, ContDiffBump.one_of_mem_closedBall _ (by rwa [mem_closedBall_zero_iff]), Complex.ofReal_one, sub_self]

lemma norm_coreCut_le (x : Space3) : ‖coreCut ha hab x‖ ≤ 1 := by
  obtain ⟨β, hβ⟩ : ∃ β : ContDiffBump (0 : Space3), β = ⟨a, b, ha, hab⟩ := ⟨_, rfl⟩
  have h1 := β.nonneg (x := x)
  have h2 := β.le_one (x := x)
  rw [coreCut, ← hβ, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

lemma tsupport_coreCut_mul {c : ℝ} (hc : c < a) (f : Space3 → ℂ) : tsupport (fun x => coreCut ha hab x * f x) ⊆ {x | c < ‖x‖} := by
  have h1 : tsupport (fun x => coreCut ha hab x * f x) ⊆ {x : Space3 | a ≤ ‖x‖} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const continuous_norm)
    by_contra h
    exact hx (by beta_reduce; rw [coreCut_near ha hab (not_le.1 h).le, zero_mul])
  exact fun x hx => hc.trans_le (h1 hx)

/-- What a function of a bounded region is at most, far out. -/
private lemma exists_far_bound {f : Space3 → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) : ∃ B, 0 ≤ B ∧ ∀ x, ‖f x‖ * (1 + ‖x‖) ^ 6 ≤ B := by
  have h1 : Continuous fun x : Space3 => f x * (((1 + ‖x‖) ^ 6 : ℝ) : ℂ) := hf.mul (by fun_prop)
  obtain ⟨B, hB⟩ := hs.mul_right (f' := fun x : Space3 => (((1 + ‖x‖) ^ 6 : ℝ) : ℂ)) |>.exists_bound_of_continuous h1
  refine ⟨B, (norm_nonneg _).trans (hB 0), fun x => ?_⟩
  have h2 := hB x
  rwa [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2

/-- One bound for the cut, its slopes and its curvature. -/
lemma exists_coreCut_bound : ∃ B, 0 ≤ B ∧ ∀ x, ‖1 - coreCut ha hab x‖ * (1 + ‖x‖) ^ 6 ≤ B ∧
    (∀ i, ‖fderiv ℝ (coreCut ha hab) x (axis i)‖ * (1 + ‖x‖) ^ 6 ≤ B) ∧ ‖(Δ (coreCut ha hab)) x‖ * (1 + ‖x‖) ^ 6 ≤ B := by
  obtain ⟨β, hβ⟩ : ∃ β : Space3 → ℂ, β = fun x => (((⟨a, b, ha, hab⟩ : ContDiffBump (0 : Space3)) x : ℝ) : ℂ) := ⟨_, rfl⟩
  have sβ : ContDiff ℝ ∞ β := hβ ▸ Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)
  have cβ : HasCompactSupport β := hβ ▸ (ContDiffBump.hasCompactSupport _).comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  have e0 : ∀ x, 1 - coreCut ha hab x = β x := fun x => by rw [hβ, coreCut]; ring
  have e1 : ∀ x i, fderiv ℝ (coreCut ha hab) x (axis i) = -fderiv ℝ β x (axis i) := fun x i => by
    have h1 : coreCut ha hab = fun x => 1 - β x := funext fun x => by rw [← e0]; ring
    rw [h1, fderiv_const_sub]; rfl
  have e2 : ∀ x, (Δ (coreCut ha hab)) x = -(Δ β) x := fun x => by
    rw [laplacian_axes' (smooth_coreCut ha hab), laplacian_axes' sβ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun y => fderiv ℝ (coreCut ha hab) y (axis i)) = fun y => -fderiv ℝ β y (axis i) from funext fun y => e1 y i, fderiv_fun_neg]; rfl
  obtain ⟨B₀, b0, h0⟩ := exists_far_bound sβ.continuous cβ
  have h1 := fun i => exists_far_bound (contDiff_along sβ (axis i)).continuous (compact_along cβ (axis i))
  choose B₁ b1 h1 using h1
  obtain ⟨B₂, b2, h2⟩ := exists_far_bound (continuous_laplacian_smooth sβ) (HasCompactSupport.intro cβ fun x hx => laplacian_eq_zero_outside hx)
  have hS : 0 ≤ ∑ i, B₁ i := Finset.sum_nonneg fun i _ => b1 i
  refine ⟨B₀ + ∑ i, B₁ i + B₂, by positivity, fun x => ⟨?_, fun i => ?_, ?_⟩⟩
  · rw [e0]; linarith [h0 x]
  · rw [e1, norm_neg]
    linarith [h1 i x, Finset.single_le_sum (f := B₁) (fun i _ => b1 i) (Finset.mem_univ i)]
  · rw [e2, norm_neg]; linarith [h2 x]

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

/-- The potential far out. -/
lemma exists_potential_bound (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) : ∃ B, 0 ≤ B ∧ ∀ r, 0 ≤ r → |L.U r| * (1 + r) ^ 6 ≤ B := by
  have b0 := L.bound_nonneg
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = max R 1 := ⟨_, rfl⟩
  have ρ1 : 1 ≤ ρ := hρ ▸ le_max_right _ _
  refine ⟨L.bound * (1 + ρ) ^ 6 + 64 * |D|, by positivity, fun r hr => ?_⟩
  rcases le_or_gt r ρ with h | h
  · calc _ ≤ L.bound * (1 + ρ) ^ 6 := by gcongr; exact L.boundedBy.abs_le r
      _ ≤ _ := by linarith [abs_nonneg D]
  · have r1 : 1 < r := ρ1.trans_lt h
    have h1 := hD r ((hρ ▸ le_max_left _ _ : R ≤ ρ).trans_lt h)
    have h2 := (abs_nonneg _).trans h1
    calc _ ≤ D / r ^ 6 * (2 * r) ^ 6 := by gcongr; linarith
      _ = 64 * D := by field_simp; ring
      _ ≤ _ := by linarith [le_abs_self D, mul_nonneg b0 (by positivity : 0 ≤ (1 + ρ) ^ 6)]

/-- **The source falls like `1/t²`**: how far a free packet that is set to zero near the core is from a solution. -/
lemma exists_source_bound (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) {a b c k₁ k₂ : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) : ∃ B, 0 ≤ B ∧
    ∀ {θ : Space3 → ℂ} {M t : ℝ}, IsPacket k₁ k₂ θ → RayBounds M θ → 0 < t → ∀ x,
      ‖-(2 * ∑ i, fderiv ℝ (coreCut ha hab) x (axis i) * fderiv ℝ (freePacket θ c t) x (axis i)) - (Δ (coreCut ha hab)) x * freePacket θ c t x +
        L.U ‖x‖ * (coreCut ha hab x * freePacket θ c t x)‖ ≤ B * M / t ^ 2 * farOut x ∧
      ‖freePacket θ c t x - coreCut ha hab x * freePacket θ c t x‖ ≤ B * M / t ^ 2 * farOut x := by
  by_cases hk : 0 < k₁ ∧ k₁ ≤ k₂
  swap
  · exact ⟨0, le_rfl, fun h => absurd ⟨h.pos, h.le⟩ hk⟩
  obtain ⟨k0, hk⟩ := hk
  have k0' : 0 ≤ k₂ := k0.le.trans hk
  obtain ⟨B₁, b1, h1⟩ := exists_coreCut_bound ha hab
  obtain ⟨B₂, b2, h2⟩ := L.exists_potential_bound hD
  obtain ⟨d, hd⟩ : ∃ d, d = decay c k₁ k₂ := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by
    have := sub_nonneg.2 hk
    have hπ := Real.pi_pos
    rw [hd, decay]; positivity
  refine ⟨d * (2 * (3 * (B₁ * (k₂ + 2))) + B₁ + B₂), by positivity, fun {θ M t} h hθ ht x => ?_⟩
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
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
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

end LongTail

end PhyslibColdAtoms.Scattering
