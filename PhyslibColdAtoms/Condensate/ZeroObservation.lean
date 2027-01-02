/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ZeroDensity

/-!
# Observing the orientation of a simple zero

## Overview

A field and its complex conjugate have identical densities everywhere in a
single image. All spatial derivatives of the density agree. At a simple zero,
the two spatial Jacobian determinants have opposite signs, so even complete
knowledge of that density cannot distinguish the orientations.

A controlled comparison adds information. Suppose a prescribed change
`-b R J eₓ` of the partial time derivative acts at a simple zero with spatial
derivative `J`. Multiply the transverse velocity change by the signed parameter
`b`. Its sign gives the orientation when `b` is nonzero. This remains valid
for a measured change whose absolute value exceeds the bound on its error.

The orientation here is the sign of the determinant. Relating it to a
sampled phase winding and bounding errors in measured instantaneous velocities
require separate arguments.

## Key results

* `conjugate_density`, `conjugate_derivatives` and `conjugate_orientation`
  show precisely what changes under conjugation.
* `no_density_rule` rules out a single-image classifier on any class containing
  a conjugate pair with a simple zero.
* `Motion.measured_orientation` gives a sufficient margin for identification
  using a controlled change. `overlapping_responses` gives an ambiguous example.
-/

noncomputable section

namespace PhyslibColdAtoms.ZeroMotion

/-- Complex conjugation in real coordinates. -/
def conjugation : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The complete density image is unchanged by complex conjugation. -/
theorem conjugate_density (f : Plane → Plane) : density (conjugation ∘ f) = density f := by
  funext p
  simp [density, Complex.sq_norm, Complex.normSq_apply, conjugation]

/-- All iterated spatial derivatives of the density are unchanged, at
every order at which they exist. -/
theorem conjugate_derivatives (f : Plane → Plane) (n : ℕ) :
    iteratedFDeriv ℝ n (density (conjugation ∘ f)) = iteratedFDeriv ℝ n (density f) := by
  rw [conjugate_density]

/-- Conjugating the field reverses the signed area of the derivative columns. -/
theorem conjugate_det (J : Plane →L[ℝ] Plane) :
    jacobian (conjugation.comp J) = -jacobian J := by
  simp [jacobian, conjugation]
  ring

variable {f : Plane → Plane} {x : Plane} {J : Plane →L[ℝ] Plane}

/-- At the same zero of the conjugate field both the derivative and its
orientation follow by the chain rule. The two signs differ at a simple zero. -/
theorem conjugate_orientation (h0 : f x = 0) (hd : HasFDerivAt f J x) :
    (conjugation ∘ f) x = 0 ∧ HasFDerivAt (conjugation ∘ f) (conjugation.comp J) x ∧
      Real.sign (jacobian (conjugation.comp J)) = -Real.sign (jacobian J) := by
  exact ⟨by simp [h0], conjugation.hasFDerivAt.comp x hd,
    by rw [conjugate_det, Real.sign_neg]⟩

/-- A single-image rule is given the whole density and the exact location
of the zero. It must return the sign of the determinant at every simple zero
of every field in the specified class. -/
def Identifies (S : Set (Plane → Plane)) (rule : (Plane → ℝ) → Plane → ℝ) : Prop :=
  ∀ g ∈ S, ∀ p L, g p = 0 → HasFDerivAt g L p → jacobian L ≠ 0 →
    rule (density g) p = Real.sign (jacobian L)

/-- On any class containing both a field with a simple zero and its conjugate,
no single-image rule identifies all orientations. -/
theorem no_density_rule {S : Set (Plane → Plane)} (hf : f ∈ S) (hc : conjugation ∘ f ∈ S)
    (h0 : f x = 0) (hd : HasFDerivAt f J x) (h : jacobian J ≠ 0) :
    ¬ ∃ rule, Identifies S rule := by
  rintro ⟨rule, good⟩
  obtain ⟨hz, hd', hs⟩ := conjugate_orientation h0 hd
  have e := good _ hc x _ hz hd' (by rw [conjugate_det]; exact neg_ne_zero.mpr h)
  rw [conjugate_density, good _ hf x J h0 hd h, hs] at e
  exact h (Real.sign_eq_zero_iff.mp (by linarith))

/-- The impossibility already holds on linear fields through the origin,
as witnessed by the identity and its conjugate. -/
theorem linear_ambiguity :
    ¬ ∃ rule, Identifies {g | ∃ L : Plane →L[ℝ] Plane, g = ⇑L} rule := by
  let I := ContinuousLinearMap.id ℝ Plane
  exact no_density_rule (f := ⇑I) (x := 0) ⟨I, rfl⟩ ⟨conjugation, rfl⟩
    (map_zero I) I.hasFDerivAt (by simp [jacobian, I])

variable {b y ε : ℝ}

/-- For a calibrated nonzero perturbation the transverse response times
the signed perturbation has the sign of the spatial Jacobian determinant. -/
theorem response_orientation (h : jacobian J ≠ 0) (hb : b ≠ 0) :
    Real.sign (b * (response J b).2) = Real.sign (jacobian J) := by
  have hn : J (1, 0) ≠ 0 := fun e =>
    h (by simp [jacobian, e])
  have hp : 0 < (J (1, 0)).1 ^ 2 + (J (1, 0)).2 ^ 2 := by
    rcases eq_or_ne (J (1, 0)).1 0 with h₁ | h₁
    · have h₂ : (J (1, 0)).2 ≠ 0 := fun h₂ => hn (Prod.ext h₁ h₂)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)
  have he : 0 < b * (response J b).2 * jacobian J := by
    rw [mul_assoc, response, div_mul_cancel₀ _ h, ← mul_assoc, ← sq]
    exact mul_pos (sq_pos_of_ne_zero hb) hp
  rcases mul_pos_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [Real.sign_of_pos h₁, Real.sign_of_pos h₂]
  · rw [Real.sign_of_neg h₁, Real.sign_of_neg h₂]

private theorem measured_sign {u v : ℝ} (h : |u - v| < |u|) :
    Real.sign u = Real.sign v := by
  rcases lt_or_ge u 0 with hn | hp
  · rw [abs_of_neg hn, abs_lt] at h
    rw [Real.sign_of_neg hn, Real.sign_of_neg (by linarith : v < 0)]
  · rw [abs_of_nonneg hp, abs_lt] at h
    rw [Real.sign_of_pos (by linarith : 0 < u), Real.sign_of_pos (by linarith : 0 < v)]

/-- With absolute error at most `ε`, a measured transverse response `y`
whose magnitude exceeds `ε` gives the correct orientation for either
sign of the calibrated perturbation. -/
theorem orientation_of_margin (h : jacobian J ≠ 0) (hb : b ≠ 0)
    (herr : |y - (response J b).2| ≤ ε) (hm : ε < |y|) :
    Real.sign (b * y) = Real.sign (jacobian J) := by
  refine Eq.trans (measured_sign ?_) (response_orientation h hb)
  rw [← mul_sub, abs_mul, abs_mul]
  exact mul_lt_mul_of_pos_left (herr.trans_lt hm) (abs_pos.mpr hb)

/-- A true response exceeding twice the error bound guarantees that the
measured magnitude clears the margin for every admissible error. -/
theorem margin_of_signal {z : ℝ} (herr : |y - z| ≤ ε) (hs : 2 * ε < |z|) :
    ε < |y| := by
  have htri : |z| ≤ |y| + |y - z| := by
    simpa using abs_sub y (y - z)
  linarith

/-- A controlled comparison of two moving zeros determines orientation if
the measured difference in transverse velocities clears the error margin.
The hypotheses include the perturbation law and a bound on that measurement. -/
theorem Motion.measured_orientation {F G : ℝ × Plane → Plane} {r q : ℝ → Plane}
    {t : ℝ} {A B : (ℝ × Plane) →L[ℝ] Plane} {v w : Plane}
    (m : Motion F r t A v) (n : Motion G q t B w)
    (hs : spatial B = spatial A) (h : jacobian (spatial A) ≠ 0)
    (ht : B (1, 0) - A (1, 0) = -(b • turn (spatial A (1, 0)))) (hb : b ≠ 0)
    (herr : |y - (w - v).2| ≤ ε) (hm : ε < |y|) :
    Real.sign (b * y) = Real.sign (jacobian (spatial A)) := by
  rw [m.response_eq n hs h ht] at herr
  exact orientation_of_margin h hb herr hm

/-- For a unit perturbation, two conjugate tilted cores have transverse
responses `1` and `-1`. The same reading of zero fits both if the allowed
absolute error is one. -/
theorem overlapping_responses :
    ∃ J K : Plane →L[ℝ] Plane, K = conjugation.comp J ∧
      0 < jacobian J ∧ jacobian K < 0 ∧
      |0 - (response J 1).2| ≤ 1 ∧ |0 - (response K 1).2| ≤ 1 := by
  refine ⟨spatial (tilted 2 0), spatial (tilted (-2) 0), ?_, ?_⟩
  · ext <;> simp [tilted, spatial, conjugation]
  · obtain ⟨ha, hb⟩ := tilted_response (s := 2) (by norm_num)
    obtain ⟨hc, hd⟩ := tilted_response (s := -2) (by norm_num)
    rw [ha, hb, hc, hd]
    norm_num

end PhyslibColdAtoms.ZeroMotion
