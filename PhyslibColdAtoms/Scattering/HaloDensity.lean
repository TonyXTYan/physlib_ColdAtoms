/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HighEnergy
import PhyslibColdAtoms.Scattering.WholePair

/-!
# How dense the momenta of two colliding Gaussian atoms are

## Overview

Two Gaussian atoms with the widths `l s₁` and `l s₂` in space collide. Their momenta before the collision fill a volume of about `1/l³` each. The scattered atoms fill the halo, a shell of the thickness `1/l`. How often do two atoms of
*different* pairs fit together like a pair? Each of them alone has a momentum near a given one of the halo with a density of about `1/l⁷`, when that momentum isn't in the beam. A pair has it about as often. So there are about `1/l` as many
accidental coincidences as true ones: **wide atoms have a thin halo, and there an accidental partner rarely fits.**

## Key results

* `LongTail.exists_scattered_le` : the scattered amplitude of a narrow beam is at most `C/l²` at every momentum, at all energies.
* `exists_density_le` : the density of the momenta away from the beam is at most `C/l⁷`.
* `SixTail.exists_selected_ge` : a pair of slow atoms has the selected momenta with a density of at least `c/l⁷`.
* `SixTail.exists_accidental_le` : **the accidental coincidences are at most the part `C/l` of the true ones**, for one other pair.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. Gaussians of width `1/l` -/

/-- A Gaussian that is `l` times as narrow has a volume `l³` times as small. -/
lemma integral_exp_scale (a : ℝ) {l : ℝ} (hl : 0 < l) (q : Space3) : ∫ x : Space3, Real.exp (-(a * l ^ 2 * ‖x - q‖ ^ 2)) = (l ^ 3)⁻¹ * ∫ x : Space3, Real.exp (-(a * ‖x‖ ^ 2)) := by
  rw [integral_sub_right_eq_self (fun x : Space3 => Real.exp (-(a * l ^ 2 * ‖x‖ ^ 2))) q]
  have h := Measure.integral_comp_smul (volume : Measure Space3) (fun x => Real.exp (-(a * ‖x‖ ^ 2))) l
  rw [show Module.finrank ℝ Space3 = 3 by simp [Space3], abs_of_pos (by positivity), smul_eq_mul] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [norm_smul, mul_pow, Real.norm_of_nonneg hl.le, mul_assoc]

lemma integral_exp_pos {a : ℝ} (ha : 0 < a) : 0 < ∫ x : Space3, Real.exp (-(a * ‖x‖ ^ 2)) := by
  have hi := integrable_exp_sq ha 0
  simp only [sub_zero] at hi
  refine (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).2 ?_
  have e : (Function.support fun Q : Space3 => Real.exp (-(a * ‖Q‖ ^ 2))) = univ := Set.eq_univ_of_forall fun Q => (Real.exp_pos _).ne'
  rw [e]; exact isOpen_univ.measure_pos _ univ_nonempty

lemma exp_neg_le_inv {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ y⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ hy (by linarith [Real.add_one_le_exp y])

section Wave

variable {s₁ s₂ μ₁ μ₂ : ℝ}

lemma pairExponent_scale (l : ℝ) (Q D : Space3) : pairExponent (l * s₁) (l * s₂) μ₁ μ₂ Q D = l ^ 2 * pairExponent s₁ s₂ μ₁ μ₂ Q D := by
  unfold pairExponent; ring

/-- The exponent of two Gaussian atoms grows at least like the squares of both offsets. -/
lemma le_pairExponent (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (Q D : Space3) : min (s₁ ^ 2) (s₂ ^ 2) / 4 * (‖Q‖ ^ 2 + ‖D‖ ^ 2) ≤ pairExponent s₁ s₂ μ₁ μ₂ Q D := by
  obtain ⟨A, hA⟩ : ∃ A, A = μ₁ • Q + D := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = μ₂ • Q - D := ⟨_, rfl⟩
  have h3 : μ₂ = 1 - μ₁ := by linarith
  have e1 : Q = A + B := by rw [hA, hB, h3]; module
  have e2 : D = μ₂ • A - μ₁ • B := by rw [hA, hB, h3]; module
  have m0 : 0 < min (s₁ ^ 2) (s₂ ^ 2) := lt_min (by positivity) (by positivity)
  have b1 : ‖Q‖ ≤ ‖A‖ + ‖B‖ := by rw [e1]; exact norm_add_le _ _
  have b2 : ‖D‖ ≤ ‖A‖ + ‖B‖ := by
    rw [e2]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
    · rw [Real.norm_of_nonneg hμ₂]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    · rw [Real.norm_of_nonneg hμ₁]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have c1 := pow_le_pow_left₀ (norm_nonneg _) b1 2
  have c2 := pow_le_pow_left₀ (norm_nonneg _) b2 2
  have c3 := sq_nonneg (‖A‖ - ‖B‖)
  rw [pairExponent, ← hA, ← hB]
  calc _ ≤ min (s₁ ^ 2) (s₂ ^ 2) / 4 * (4 * (‖A‖ ^ 2 + ‖B‖ ^ 2)) := by gcongr; linarith
    _ = min (s₁ ^ 2) (s₂ ^ 2) * ‖A‖ ^ 2 + min (s₁ ^ 2) (s₂ ^ 2) * ‖B‖ ^ 2 := by ring
    _ ≤ _ := by gcongr; exacts [min_le_left _ _, min_le_right _ _]

/-- ... and at most like them. -/
lemma pairExponent_le (hμ : μ₁ + μ₂ = 1) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (Q D : Space3) : pairExponent s₁ s₂ μ₁ μ₂ Q D ≤ 2 * (s₁ ^ 2 + s₂ ^ 2) * (‖Q‖ ^ 2 + ‖D‖ ^ 2) := by
  have one : ∀ {μ : ℝ} (X : Space3), 0 ≤ μ → μ ≤ 1 → ‖X‖ ≤ ‖μ • Q‖ + ‖D‖ → ‖X‖ ^ 2 ≤ 2 * (‖Q‖ ^ 2 + ‖D‖ ^ 2) := fun {μ} X h0 h1 h => by
    rw [norm_smul, Real.norm_of_nonneg h0] at h
    have h2 : ‖X‖ ≤ ‖Q‖ + ‖D‖ := h.trans (by gcongr; exact mul_le_of_le_one_left (norm_nonneg _) h1)
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith [sq_nonneg (‖Q‖ - ‖D‖)]
  have a := one (μ₁ • Q + D) hμ₁ (by linarith) (norm_add_le _ _)
  have b := one (μ₂ • Q - D) hμ₂ (by linarith) (norm_sub_le _ _)
  rw [pairExponent]
  calc _ ≤ s₁ ^ 2 * (2 * (‖Q‖ ^ 2 + ‖D‖ ^ 2)) + s₂ ^ 2 * (2 * (‖Q‖ ^ 2 + ‖D‖ ^ 2)) := by gcongr
    _ = _ := by ring

lemma pairAmp_scale_le (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (q₁ q₂ : Space3) (l : ℝ) (P K : Space3) :
    pairAmp (l * s₁) (l * s₂) μ₁ μ₂ q₁ q₂ P K ≤ Real.exp (-(min (s₁ ^ 2) (s₂ ^ 2) / 4 * l ^ 2 * (‖P - (q₁ + q₂)‖ ^ 2 + ‖K - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2))) := by
  rw [pairAmp, Real.exp_le_exp, neg_le_neg_iff, pairExponent_scale]
  calc _ = l ^ 2 * (min (s₁ ^ 2) (s₂ ^ 2) / 4 * (‖P - (q₁ + q₂)‖ ^ 2 + ‖K - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_pairExponent h₁ h₂ hμ hμ₁ hμ₂ _ _) (sq_nonneg l)

/-- **How many pairs there are**: at least `c/l⁶`. -/
lemma exists_whole_ge (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (q₁ q₂ x₁ x₂ : Space3) :
    ∃ c > (0 : ℝ), ∀ l > (0 : ℝ), c * (l ^ 6)⁻¹ ≤ ∫ P, ∫ K, ‖twoAtomsAt (l * s₁) (l * s₂) μ₁ μ₂ q₁ q₂ x₁ x₂ P K‖ ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = 4 * (s₁ ^ 2 + s₂ ^ 2) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x : Space3, Real.exp (-(S * ‖x‖ ^ 2)) := ⟨_, rfl⟩
  have I0 : 0 < I := by rw [hI]; exact integral_exp_pos S0
  refine ⟨I ^ 2, by positivity, fun l hl => ?_⟩
  have pw := isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) hμ q₁ q₂ x₁ x₂
  have Sl : 0 < S * l ^ 2 := by positivity
  have low : ∀ P K, Real.exp (-(S * l ^ 2 * ‖P - (q₁ + q₂)‖ ^ 2)) * Real.exp (-(S * l ^ 2 * ‖K - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2)) ≤ ‖twoAtomsAt (l * s₁) (l * s₂) μ₁ μ₂ q₁ q₂ x₁ x₂ P K‖ ^ 2 := fun P K => by
    rw [norm_twoAtomsAt hμ, pairAmp, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, pairExponent_scale]
    have := mul_le_mul_of_nonneg_left (pairExponent_le (s₁ := s₁) (s₂ := s₂) hμ hμ₁ hμ₂ (P - (q₁ + q₂)) (K - (μ₂ • q₁ - μ₁ • q₂))) (sq_nonneg l)
    rw [hS]; push_cast; linarith
  calc _ = ∫ P : Space3, Real.exp (-(S * l ^ 2 * ‖P - (q₁ + q₂)‖ ^ 2)) * ((l ^ 3)⁻¹ * I) := by
        rw [integral_mul_const, integral_exp_scale S hl, ← hI]; field_simp
    _ ≤ _ := by
        refine integral_mono ((integrable_exp_sq Sl _).mul_const _) pw.sq fun P => ?_
        dsimp only
        rw [hI, ← integral_exp_scale S hl (μ₂ • q₁ - μ₁ • q₂), ← integral_const_mul]
        exact integral_mono ((integrable_exp_sq Sl _).const_mul _) ((memLp_two_iff_integrable_sq_norm (pw.memLp P).aestronglyMeasurable).1 (pw.memLp P)) fun K => low P K

end Wave

/-! ## B. The scattered amplitude of a narrow beam -/

/-- **A narrow beam meets a sphere** in a spot of the size `1/l²`, or it misses it. The first factor is left over for amplitudes that grow with the energy. -/
lemma integral_beam_sphere_le {ω k : ℝ} (hω : 0 < ω) (hk : 0 < k) (n₀ : Direction) {l r : ℝ} (hl : 1 ≤ l) (hr : 0 < r) :
    ∫ e : Direction, Real.exp (-(ω * l ^ 2 * ‖r • (e : Space3) - k • (n₀ : Space3)‖ ^ 2)) ∂solidAngle ≤ Real.exp (-(ω * (r - k) ^ 2 / 2)) * (32 * Real.pi / (ω * k ^ 2) * (l ^ 2)⁻¹) := by
  have hπ := Real.pi_pos
  have l0 : 0 < l := by linarith
  have l2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  obtain ⟨x, hx⟩ : ∃ x, x = Real.sqrt (ω * l ^ 2 * (r * k)) := ⟨_, rfl⟩
  have x2 : x ^ 2 = ω * l ^ 2 * (r * k) := by rw [hx, Real.sq_sqrt (by positivity)]
  have x0 : x ≠ 0 := by rw [hx]; exact (Real.sqrt_pos.2 (by positivity)).ne'
  have e : ∀ e : Direction, Real.exp (-(ω * l ^ 2 * ‖r • (e : Space3) - k • (n₀ : Space3)‖ ^ 2)) = Real.exp (-(ω * l ^ 2 * (r - k) ^ 2)) * Real.exp (-(x ^ 2 * ‖(e : Space3) - n₀‖ ^ 2)) := fun e => by
    have h1 : ‖r • (e : Space3) - k • (n₀ : Space3)‖ ^ 2 = (r - k) ^ 2 + r * k * ‖(e : Space3) - n₀‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hk.le]; simp; ring
    rw [h1, x2, ← Real.exp_add]; congr 1; ring
  simp only [e, integral_const_mul]
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ e : Direction, Real.exp (-(x ^ 2 * ‖(e : Space3) - n₀‖ ^ 2)) ∂solidAngle := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by rw [hJ]; exact integral_nonneg fun _ => (Real.exp_pos _).le
  have J1 : J ≤ 4 * Real.pi := by
    rw [hJ]
    refine (integral_mono (integrable_direction (by fun_prop)) (integrable_const (1 : ℝ)) fun e => Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))).trans (le_of_eq ?_)
    rw [integral_const, solidAngle_univ, smul_eq_mul, mul_one]
  have J2 : J ≤ Real.pi / (ω * l ^ 2 * (r * k)) := by
    rw [hJ, integral_exp_beam x0, ← x2]
    gcongr
    exact mul_le_of_le_one_right hπ.le (by linarith [Real.exp_pos (-(4 * x ^ 2))])
  rw [← hJ]
  rcases le_or_gt (k / 2) r with h | h
  · refine mul_le_mul (Real.exp_le_exp.2 (neg_le_neg ?_)) (J2.trans ?_) J0 (Real.exp_pos _).le
    · have := mul_le_mul_of_nonneg_right l2 (by positivity : 0 ≤ ω * (r - k) ^ 2)
      nlinarith [mul_nonneg hω.le (sq_nonneg (r - k))]
    · have : ω * l ^ 2 * (k / 2 * k) ≤ ω * l ^ 2 * (r * k) := by gcongr
      calc _ ≤ Real.pi / (ω * l ^ 2 * (k / 2 * k)) := by gcongr
        _ = 2 * Real.pi / (ω * k ^ 2) * (l ^ 2)⁻¹ := by field_simp
        _ ≤ _ := by gcongr; norm_num
  · have h2 : k ^ 2 / 4 ≤ (r - k) ^ 2 := by nlinarith
    have h3 : Real.exp (-(ω * l ^ 2 * (r - k) ^ 2)) ≤ Real.exp (-(ω * (r - k) ^ 2 / 2)) * (ω * l ^ 2 * k ^ 2 / 8)⁻¹ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_neg_le_inv (by positivity)) (Real.exp_pos _).le)
      rw [← Real.exp_add, Real.exp_le_exp]
      have a1 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ω * l ^ 2 / 2)
      have a2 := mul_le_mul_of_nonneg_right l2 (by positivity : 0 ≤ ω * (r - k) ^ 2 / 2)
      nlinarith
    calc _ ≤ Real.exp (-(ω * (r - k) ^ 2 / 2)) * (ω * l ^ 2 * k ^ 2 / 8)⁻¹ * (4 * Real.pi) := mul_le_mul h3 J1 J0 (by positivity)
      _ = _ := by field_simp; ring

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
include hR hD

/-- **The scattered amplitude of a narrow beam** is at most `C/l²`, at every momentum. -/
theorem exists_scattered_le {ω k : ℝ} (hω : 0 < ω) (hk : 0 < k) (n₀ : Direction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l → ∀ {φ : Space3 → ℂ} {A : ℝ}, Continuous φ → 0 ≤ A →
    (∀ K, ‖φ K‖ ≤ A * Real.exp (-(ω * l ^ 2 * ‖K - k • (n₀ : Space3)‖ ^ 2))) → ∀ K : Space3, K ≠ 0 → ‖L.scatteredMomenta φ K‖ ≤ C * (l ^ 2)⁻¹ * A := by
  have hπ := Real.pi_pos
  obtain ⟨D', hD'⟩ := exists_tail_const hR hD
  obtain ⟨g, ⟨C₀, C00, hg⟩, amp⟩ := LongTail.expBound_amplitude hD'
  refine ⟨1 / (2 * Real.pi) * (C₀ * Real.exp (C₀ * k + C₀ ^ 2 / (2 * ω))) * (32 * Real.pi / (ω * k ^ 2)), by positivity, fun l hl φ A cφ A0 hφ K hK => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ‖K‖ := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact norm_pos_iff.2 hK
  obtain ⟨n, hn⟩ : ∃ n : Direction, K = r • (n : Space3) := ⟨⟨r⁻¹ • K, by simp [norm_smul, ← hr, abs_of_pos r0, r0.ne']⟩, by simp [smul_smul, r0.ne']⟩
  obtain ⟨g0, hamp⟩ := amp r r0
  have gr := (le_abs_self _).trans (hg r r0)
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ e : Direction, Real.exp (-(ω * l ^ 2 * ‖r • (e : Space3) - k • (n₀ : Space3)‖ ^ 2)) ∂solidAngle := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by rw [hJ]; exact integral_nonneg fun _ => (Real.exp_pos _).le
  have hJ2 : J ≤ _ := hJ.trans_le (integral_beam_sphere_le hω hk n₀ hl r0)
  have h1 : ‖∫ e : Direction, φ (r • (e : Space3)) * L.fullAmplitude r e n ∂solidAngle‖ ≤ A * (g r / r) * J := by
    rw [hJ, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_direction (by fun_prop)) (ae_of_all _ fun e => ?_)
    have a := hamp e (by simp) n
    rw [norm_mul]
    calc _ ≤ A * Real.exp (-(ω * l ^ 2 * ‖r • (e : Space3) - k • (n₀ : Space3)‖ ^ 2)) * (g r / r) := mul_le_mul (hφ _) ((le_div_iff₀ r0).2 (by linarith)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 : g r * J ≤ C₀ * Real.exp (C₀ * k + C₀ ^ 2 / (2 * ω)) * (32 * Real.pi / (ω * k ^ 2) * (l ^ 2)⁻¹) := by
    have h3 : Real.exp (C₀ * r) * Real.exp (-(ω * (r - k) ^ 2 / 2)) ≤ Real.exp (C₀ * k + C₀ ^ 2 / (2 * ω)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h4 : 0 ≤ (ω * (r - k) - C₀) ^ 2 / (2 * ω) := by positivity
      have h5 : (ω * (r - k) - C₀) ^ 2 / (2 * ω) = ω * (r - k) ^ 2 / 2 - C₀ * (r - k) + C₀ ^ 2 / (2 * ω) := by field_simp; ring
      rw [h5] at h4; linarith
    calc _ ≤ C₀ * Real.exp (C₀ * r) * (Real.exp (-(ω * (r - k) ^ 2 / 2)) * (32 * Real.pi / (ω * k ^ 2) * (l ^ 2)⁻¹)) := mul_le_mul gr hJ2 J0 (by positivity)
      _ = C₀ * (Real.exp (C₀ * r) * Real.exp (-(ω * (r - k) ^ 2 / 2))) * (32 * Real.pi / (ω * k ^ 2) * (l ^ 2)⁻¹) := by ring
      _ ≤ _ := by gcongr
  rw [hn, scatteredMomenta_smul φ n r0, norm_mul]
  have e1 : ‖Complex.I * r / (2 * Real.pi)‖ = r / (2 * Real.pi) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg r0.le, Real.norm_of_nonneg hπ.le]; simp
  rw [e1]
  calc _ ≤ r / (2 * Real.pi) * (A * (g r / r) * J) := by gcongr
    _ = 1 / (2 * Real.pi) * A * (g r * J) := by field_simp
    _ ≤ 1 / (2 * Real.pi) * A * (C₀ * Real.exp (C₀ * k + C₀ ^ 2 / (2 * ω)) * (32 * Real.pi / (ω * k ^ 2) * (l ^ 2)⁻¹)) := by gcongr
    _ = _ := by ring

end LongTail

/-! ## C. The density of the momenta away from the beam -/

/-- A bound for the amplitude after the collision: the beam about `(P₀, K₀)` and the halo. -/
noncomputable def haloBound (ω C l : ℝ) (P₀ K₀ : Space3) (y : Space3 × Space3) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(ω * l ^ 2 * (‖y.1 - P₀‖ ^ 2 + ‖y.2 - K₀‖ ^ 2))) + C * (l ^ 2)⁻¹ * Real.exp (-(ω * l ^ 2 * ‖y.1 - P₀‖ ^ 2)))

lemma measurable_haloBound (ω C l : ℝ) (P₀ K₀ : Space3) : Measurable (haloBound ω C l P₀ K₀) := by
  unfold haloBound; exact (Continuous.measurable (by fun_prop)).ennreal_ofReal

/-- **The density away from the beam.** On any family of momenta `(P, T P)` that keeps the distance `d` from the beam there are at most `C'/l⁷` atoms. -/
theorem exists_density_le {ω d C : ℝ} (hω : 0 < ω) (hd : 0 < d) (hC : 0 ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ l : ℝ, 1 ≤ l → ∀ (P₀ K₀ : Space3) (T : Space3 → Space3), (∀ P, d ≤ ‖P - P₀‖ + ‖T P - K₀‖) →
    ∫⁻ P, haloBound ω C l P₀ K₀ (P, T P) ^ 2 ≤ ENNReal.ofReal (C' * (l ^ 7)⁻¹) := by
  obtain ⟨A, hA⟩ : ∃ A, A = 4 / (ω * d ^ 2) + C := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x : Space3, Real.exp (-(ω * ‖x‖ ^ 2)) := ⟨_, rfl⟩
  have I0 : 0 < I := by rw [hI]; exact integral_exp_pos hω
  refine ⟨A ^ 2 * I, by positivity, fun l hl P₀ K₀ T hT => ?_⟩
  have l0 : 0 < l := by linarith
  have ωl : 0 < ω * l ^ 2 := by positivity
  have key : ∀ P, haloBound ω C l P₀ K₀ (P, T P) ^ 2 ≤ ENNReal.ofReal (A ^ 2 * (l ^ 4)⁻¹ * Real.exp (-(ω * l ^ 2 * ‖P - P₀‖ ^ 2))) := fun P => by
    obtain ⟨u, hu⟩ : ∃ u, u = ‖P - P₀‖ := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = ‖T P - K₀‖ := ⟨_, rfl⟩
    have huv := hT P
    rw [haloBound, ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only
    rw [← hu, ← hv] at huv ⊢
    have u0 : 0 ≤ u := by rw [hu]; exact norm_nonneg _
    have v0 : 0 ≤ v := by rw [hv]; exact norm_nonneg _
    have g1 : Real.exp (-(ω * l ^ 2 * (u ^ 2 + v ^ 2))) ≤ Real.exp (-(ω * l ^ 2 * u ^ 2 / 2)) * (4 / (ω * d ^ 2) * (l ^ 2)⁻¹) := by
      have h1 : d ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
      have h2 := exp_neg_le_inv (by positivity : 0 < ω * l ^ 2 * d ^ 2 / 4)
      have h3 : (ω * l ^ 2 * d ^ 2 / 4)⁻¹ = 4 / (ω * d ^ 2) * (l ^ 2)⁻¹ := by field_simp
      rw [← h3]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
      rw [← Real.exp_add, Real.exp_le_exp]
      have h4 := mul_le_mul_of_nonneg_left h1 ωl.le
      nlinarith [mul_nonneg ωl.le (sq_nonneg v)]
    have g2 : Real.exp (-(ω * l ^ 2 * u ^ 2)) ≤ Real.exp (-(ω * l ^ 2 * u ^ 2 / 2)) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg ωl.le (sq_nonneg u)])
    have g3 : Real.exp (-(ω * l ^ 2 * u ^ 2 / 2)) ^ 2 = Real.exp (-(ω * l ^ 2 * u ^ 2)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc _ ≤ (Real.exp (-(ω * l ^ 2 * u ^ 2 / 2)) * (4 / (ω * d ^ 2) * (l ^ 2)⁻¹) + C * (l ^ 2)⁻¹ * Real.exp (-(ω * l ^ 2 * u ^ 2 / 2))) ^ 2 := by gcongr
      _ = A ^ 2 * (l ^ 4)⁻¹ * Real.exp (-(ω * l ^ 2 * u ^ 2 / 2)) ^ 2 := by rw [hA]; field_simp
      _ = _ := by rw [g3]
  refine (lintegral_mono key).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_sq ωl P₀).const_mul _) (ae_of_all _ fun P => by positivity), integral_const_mul, integral_exp_scale ω l0, ← hI]
  congr 1; field_simp

/-! ## D. True and accidental coincidences -/

namespace SixTail

variable {L : LongTail} {D R κ₀ : ℝ} (H : SixTail L D R κ₀)
include H

/-- **How densely a pair has the selected momenta**: at least `c/l⁷`, in each of the two directions together. -/
theorem exists_selected_ge (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ {s₁ s₂ μ₁ μ₂ : ℝ}, 0 < s₁ → 0 < s₂ → μ₁ + μ₂ = 1 → 0 ≤ μ₁ → 0 ≤ μ₂ → ∀ (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ}, 0 < w → μ₂ • q₁ - μ₁ • q₂ = k • (n₀ : Space3) →
      n ≠ n₀ → n' ≠ n₀ → (x₁ ≠ x₂ → w < k) → ∃ c > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ l : ℝ, l₀ < l →
        c * (l ^ 7)⁻¹ ≤ ∫ P in Metric.ball (q₁ + q₂) w, (‖L.outMomenta (twoAtomsAt (l * s₁) (l * s₂) μ₁ μ₂ q₁ q₂ x₁ x₂ P) (k • (n : Space3))‖ ^ 2 +
          ‖L.outMomenta (twoAtomsAt (l * s₁) (l * s₂) μ₁ μ₂ q₁ q₂ x₁ x₂ P) (k • (n' : Space3))‖ ^ 2) := by
  have hπ := Real.pi_pos
  have ha' : 0 < |L.scatteringLength| := abs_pos.2 ha
  obtain ⟨k₀, ε, -, -, -, -, hk₀, hslow⟩ := H.exists_slow_pair h0 ha 2 (β := 1 / 2) (δ := 1) (by norm_num) (by norm_num) one_pos
  refine ⟨k₀, hk₀, fun k hk s₁ s₂ μ₁ μ₂ h₁ h₂ hμ hμ₁ hμ₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hq hn hn' hwk => ?_⟩
  have hk0 := hk.1
  obtain ⟨l₁, hl₁, hshare⟩ := exists_narrow_share ha h₁ h₂ hμ hk0 hn hn' (show (0 : ℝ) < 1 / 2 * ((1 - 1 / 2) * (1 - 1 / 2)) by norm_num)
  obtain ⟨l₂, hl₂⟩ := eventually_atTop.1 (eventually_window h₁ h₂ hμ hw one_half_pos)
  obtain ⟨l₃, hl₃⟩ := exists_wide_enough h₁ h₂ hk0 x₁ x₂ hwk
  obtain ⟨u, hu⟩ : ∃ u, u = k / (2 * Real.pi) * |L.scatteringLength| := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  obtain ⟨y₁, hy₁⟩ : ∃ y, y = (s₁ ^ 2 + s₂ ^ 2) * k ^ 2 := ⟨_, rfl⟩
  have y10 : 0 < y₁ := by rw [hy₁]; positivity
  obtain ⟨E₁, hE₁⟩ : ∃ E, E = 1 - Real.exp (-(4 * y₁)) := ⟨_, rfl⟩
  have E10 : 0 < E₁ := by rw [hE₁, sub_pos, Real.exp_lt_one_iff]; linarith
  have N10 := pairNumber_pos h₁ h₂ hμ
  refine ⟨2 * (20 / 21 * (1 - 1 / 2) * u) ^ 2 * (pairNumber s₁ s₂ μ₁ μ₂ * (1 / 4 * (Real.pi * E₁ / y₁)) ^ 2), by positivity, max 1 (max l₁ (max l₂ l₃)), by positivity, fun l hl => ?_⟩
  have l1 : 1 < l := (le_max_left _ _).trans_lt hl
  have hl' := (le_max_right _ _).trans_lt hl
  have l0 : 0 < l := by linarith
  obtain ⟨b1, b2⟩ := hshare l ((le_max_left _ _).trans_lt hl')
  have hl'' := (le_max_right _ _).trans_lt hl'
  have g₁ := mul_pos l0 h₁
  have g₂ := mul_pos l0 h₂
  have pw := isPairWave_twoAtomsAt g₁ g₂ hμ q₁ q₂ x₁ x₂
  have e2 := norm_twoAtomsAt (s₁ := l * s₁) (s₂ := l * s₂) hμ q₁ q₂ x₁ x₂
  obtain ⟨hA, win⟩ := twoAtomsAt_window g₁ g₂ hμ q₁ q₂ x₁ x₂ hk0 hq hμ₁ hμ₂ (ν := 1 / 2) (θ := 1 / 2) (by norm_num) (by norm_num) (hl₃ l ((le_max_right _ _).trans hl''.le)) hw.le (by norm_num)
    (hl₂ l ((le_max_left _ _).trans hl''.le))
  have pw' : IsPairWave ((volume : Measure Space3).restrict (Metric.ball (q₁ + q₂) w)) (twoAtomsAt (l * s₁) (l * s₂) μ₁ μ₂ q₁ q₂ x₁ x₂) := by
    obtain ⟨b, h3, h4⟩ := pw.bound
    exact ⟨pw.cont, pw.memLp, pw.cont_toLp, pw.sq.integrableOn, b, h3.integrableOn, h4⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2 := ⟨_, rfl⟩
  have yl : y = l ^ 2 * y₁ := by rw [hy, hy₁]; ring
  have hy0 : 0 < y := by rw [yl]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = 1 - Real.exp (-(4 * y)) := ⟨_, rfl⟩
  have EE : E₁ ≤ E := by
    have : y₁ ≤ y := by rw [yl]; exact le_mul_of_one_le_left y10.le (one_le_pow₀ l1.le)
    rw [hE, hE₁]; gcongr
  have hE0 : 0 < E := E10.trans_le EE
  obtain ⟨J, hJ⟩ : ∃ J, J = (1 - 1 / 2) * (1 - 1 / 2) * (Real.pi * E / y) := ⟨_, rfl⟩
  have hJ0 : 0 < J := by rw [hJ]; positivity
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ P in Metric.ball (q₁ + q₂) w, ‖∫ e : Direction, twoAtomsAt (l * s₁) (l * s₂) μ₁ μ₂ q₁ q₂ x₁ x₂ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 := ⟨_, rfl⟩
  have Nl : pairNumber (l * s₁) (l * s₂) μ₁ μ₂ = (l ^ 3)⁻¹ * pairNumber s₁ s₂ μ₁ μ₂ := by
    rw [pairNumber, pairNumber, ← integral_exp_scale _ l0 0]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [sub_zero]; congr 1; ring
  have N0 := pairNumber_pos g₁ g₂ hμ
  have hNI : pairNumber (l * s₁) (l * s₂) μ₁ μ₂ * J ^ 2 ≤ I := by rw [hI, hJ, hE, hy]; exact win
  have hI0 : 0 < I := lt_of_lt_of_le (by positivity) hNI
  have uJ : 2 * y * (u * J) = (1 - 1 / 2) * (1 - 1 / 2) * (k * |L.scatteringLength| * E) := by rw [hu, hJ]; field_simp
  rw [← hy, ← hE] at b1 b2
  have share : ∀ m : Direction, 2 * y * Real.exp (-(relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ * k ^ 2 * ‖(m : Space3) - n₀‖ ^ 2)) ≤ 1 / 2 * ((1 - 1 / 2) * (1 - 1 / 2)) * (k * |L.scatteringLength| * E) →
      ∫ P in Metric.ball (q₁ + q₂) w, ‖twoAtomsAt (l * s₁) (l * s₂) μ₁ μ₂ q₁ q₂ x₁ x₂ P (k • (m : Space3))‖ ^ 2 ≤ (1 / 2 * u) ^ 2 * I := fun m h3 => by
    simp only [e2]
    refine (setIntegral_le_integral (integrable_pairAmp_sq g₁ g₂ hμ q₁ q₂ _) (ae_of_all _ fun P => sq_nonneg _)).trans ?_
    rw [integral_beam g₁ g₂ hμ q₁ q₂ hk0 hq]
    have h4 : Real.exp (-(relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ * k ^ 2 * ‖(m : Space3) - n₀‖ ^ 2)) ≤ 1 / 2 * (u * J) := by
      refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) (by positivity : 0 < 2 * y)
      linear_combination (-(1 / 2 : ℝ)) * uJ
    calc _ ≤ pairNumber (l * s₁) (l * s₂) μ₁ μ₂ * (1 / 2 * (u * J)) ^ 2 := by gcongr
      _ = (1 / 2 * u) ^ 2 * (pairNumber (l * s₁) (l * s₂) μ₁ μ₂ * J ^ 2) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨-, -, low, -⟩ := hslow pw' k hk (by rw [← hI]; exact hI0) (by norm_num at hA ⊢; exact hA) n n' (by rw [← hI, ← hu]; exact share n b1) (by rw [← hI, ← hu]; exact share n' b2)
  rw [← hI, ← hu] at low
  refine le_trans ?_ low
  calc _ = 2 * (20 / 21 * (1 - 1 / 2) * u) ^ 2 * ((l ^ 3)⁻¹ * pairNumber s₁ s₂ μ₁ μ₂ * ((1 - 1 / 2) * (1 - 1 / 2) * (Real.pi * E₁ / (l ^ 2 * y₁))) ^ 2) := by field_simp; ring
    _ ≤ 2 * (20 / 21 * (1 - 1 / 2) * u) ^ 2 * (pairNumber (l * s₁) (l * s₂) μ₁ μ₂ * J ^ 2) := by rw [Nl, hJ, yl]; gcongr
    _ ≤ _ := by gcongr

/-- **The accidental coincidences of two Gaussian atoms**, for one other pair, are at most the part `C/l` of the true ones: `C` doesn't depend on the widths `l s₁`, `l s₂` of the atoms or on the size `η` of the selection. The beam must be
outside the window of total momenta around the selected directions. -/
theorem exists_accidental_le (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ}, 0 < w → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) →
      w < ‖k • (n : Space3) - k • (n₀ : Space3)‖ → w < ‖k • (n' : Space3) - k • (n₀ : Space3)‖ → (x₁ ≠ x₂ → w < k) → ∃ C : ℝ, 0 ≤ C ∧ ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀,
        ∀ {F : Space3 → SquareIntegrable} (_ : F = fun P => ((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))
          (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : LongTail.IsFinal H.core_lt H.tail_le M F G) (mE : MeasurableSet (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)))
          {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (_ : f = fun i => (LongTail.memLp_near_final H.core_lt H.tail_le M hF2 hG (k • (n : Space3)) (k • (n' : Space3)) mE i).toLp _) {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂],
          accidental (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (LongTail.wholeFinal H.core_lt H.tail_le M hF2 hG (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)))) (M.selected (Metric.closedBall (q₁ + q₂) w) (Metric.closedBall 0 η)) ≤
            C / l * (sizeOf₂ f ^ 2 * sizeOf₂ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (LongTail.wholeFinal H.core_lt H.tail_le M hF2 hG (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)))) ^ 2) := by
  obtain ⟨k₀, hk₀, hsel⟩ := H.exists_selected_ge h0 ha
  refine ⟨k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hq hn hn' hwk => ?_⟩
  have hk0 := hk.1
  have hμ₁ : 0 < M.μ₁ := div_pos M.m₁_pos M.total_pos
  have hμ₂ : 0 < M.μ₂ := div_pos M.m₂_pos M.total_pos
  have ne : ∀ {m : Direction}, w < ‖k • (m : Space3) - k • (n₀ : Space3)‖ → m ≠ n₀ := fun {m} h h' => by rw [h', sub_self, norm_zero] at h; linarith
  obtain ⟨ω, hω⟩ : ∃ ω, ω = min (s₁ ^ 2) (s₂ ^ 2) / 4 := ⟨_, rfl⟩
  have ω0 : 0 < ω := by rw [hω]; exact div_pos (lt_min (by positivity) (by positivity)) (by norm_num)
  obtain ⟨d, hd⟩ : ∃ d, d = (min ‖k • (n : Space3) - k • (n₀ : Space3)‖ ‖k • (n' : Space3) - k • (n₀ : Space3)‖ - w) / 2 := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; exact half_pos (sub_pos.2 (lt_min hn hn'))
  obtain ⟨C₂, C20, scat⟩ := LongTail.exists_scattered_le H.core_lt H.tail_le ω0 hk0 n₀
  obtain ⟨C₃, C30, dens⟩ := exists_density_le ω0 d0 C20
  obtain ⟨c, c0, l₀, hl₀, sel⟩ := hsel k hk h₁ h₂ M.μ_add hμ₁.le hμ₂.le q₁ q₂ x₁ x₂ n₀ n n' hw hq (ne hn) (ne hn') hwk
  obtain ⟨c', c'0, whole⟩ := exists_whole_ge h₁ h₂ M.μ_add hμ₁.le hμ₂.le q₁ q₂ x₁ x₂
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real (Metric.closedBall (q₁ + q₂) w) := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [hV]; exact measureReal_nonneg
  refine ⟨32 * C₃ ^ 2 * V / (c * c'), by positivity, max 1 l₀, by positivity, fun {l} hl hlt => ?_⟩
  have l1 : 1 ≤ l := ((le_max_left _ _).trans_lt hlt).le
  have pw := isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂
  have pw' : IsPairWave ((volume : Measure Space3).restrict (Metric.ball (q₁ + q₂) w)) (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂) := by
    obtain ⟨b, h3, h4⟩ := pw.bound
    exact ⟨pw.cont, pw.memLp, pw.cont_toLp, pw.sq.integrableOn, b, h3.integrableOn, h4⟩
  have low := sel l ((le_max_right _ _).trans_lt hlt)
  obtain ⟨b, hb2, hφ⟩ := pw'.bound
  have t2 := (LongTail.tendsto_sel_ball H.core_lt H.tail_le pw' hk0 n n' (q := fun _ => 1) continuous_const (fun _ => zero_le_one) (by simpa only [one_mul] using hb2) hφ).2
  simp only [one_mul] at t2
  have cl : 0 < c * (l ^ 7)⁻¹ := by positivity
  obtain ⟨η₁, hη₁, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (t2.eventually (lt_mem_nhds ((half_lt_self cl).trans_le low)))
  refine ⟨min η₁ d, lt_min hη₁ d0, fun η hη F hF hF2 G hG mE f hf ρ₁ ρ₂ _ _ => ?_⟩
  have η0 := hη.1
  have h5 : c * (l ^ 7)⁻¹ / 2 < (volume.real (Metric.ball (0 : Space3) η))⁻¹ • ∫ P in Metric.ball (q₁ + q₂) w, selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) (L.outMomenta (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)) := hs ⟨η0, hη.2.trans_le (min_le_left _ _)⟩
  have hηd : η ≤ d := (hη.2.trans_le (min_le_right _ _)).le
  obtain ⟨U, hU⟩ : ∃ U, U = volume.real (Metric.ball (0 : Space3) η) := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ η0).ne' measure_ball_lt_top.ne
  obtain ⟨W, hW⟩ : ∃ W : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3), W = extend (LongTail.wholeFinal H.core_lt H.tail_le M hF2 hG (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3))) := ⟨_, rfl⟩
  have out : ∀ P, LongTail.scatteringOperator H.core_lt H.tail_le (F P) =ᵐ[volume] L.outMomenta (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P) := fun P => by
    rw [hF]; exact LongTail.scatteringOperator_continuous H.core_lt H.tail_le (LongTail.continuous_slice pw P) (pw.memLp P)
  -- the selected part
  have sf : U * (c * (l ^ 7)⁻¹ / 2) ≤ sizeOf₂ f ^ 2 := by
    refine le_trans ?_ (LongTail.selected_size H.core_lt H.tail_le M hF2 hG (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) mE hf)
    simp only [fun P => (sel_congr (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) (out P)).2]
    rw [smul_eq_mul, ← hU, ← div_eq_inv_mul, lt_div_iff₀ U0] at h5
    linarith
  -- the whole
  have sW : c' * (l ^ 6)⁻¹ ≤ sizeOf₂ W ^ 2 := by
    refine (whole l hl).trans (le_trans (le_of_eq ?_) (hW ▸ LongTail.wholeFinal_size H.core_lt H.tail_le M hF2 hG (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3))))
    rw [hF]; simp only [norm_toLp_sq]
  -- the accidental coincidences
  have bound : ∀ P, ∀ᵐ K, ‖LongTail.scatteringOperator H.core_lt H.tail_le (F P) K‖ₑ ≤ haloBound ω C₂ l (q₁ + q₂) (k • (n₀ : Space3)) (P, K) := fun P => by
    have hne : ∀ᵐ K : Space3, K ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [out P, hne] with K a1 a2
    have a3 : ∀ K', ‖twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P K'‖ ≤ Real.exp (-(ω * l ^ 2 * (‖P - (q₁ + q₂)‖ ^ 2 + ‖K' - k • (n₀ : Space3)‖ ^ 2))) := fun K' => by
      rw [norm_twoAtomsAt M.μ_add, ← hq, hω]; exact pairAmp_scale_le h₁ h₂ M.μ_add hμ₁.le hμ₂.le q₁ q₂ l P K'
    have a4 := scat l l1 (φ := twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P) (LongTail.continuous_slice pw P) (Real.exp_pos (-(ω * l ^ 2 * ‖P - (q₁ + q₂)‖ ^ 2))).le (fun K' => by
      rw [← Real.exp_add, ← neg_add, ← mul_add]; exact a3 K') K a2
    rw [a1, haloBound, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (add_le_add (a3 K) a4))
  have far : ∀ (a : Fin 2) (P X Y : Space3) (μ : ℝ), 0 < μ → μ ≤ 1 → ‖Y‖ ≤ μ * w + η → site (k • (n : Space3)) (k • (n' : Space3)) a - k • (n₀ : Space3) = X - k • (n₀ : Space3) + Y + μ • P →
      d ≤ ‖P‖ + ‖X - k • (n₀ : Space3)‖ := fun a P X Y μ m0 m1 hY e => by
    have g1 : min ‖k • (n : Space3) - k • (n₀ : Space3)‖ ‖k • (n' : Space3) - k • (n₀ : Space3)‖ ≤ ‖site (k • (n : Space3)) (k • (n' : Space3)) a - k • (n₀ : Space3)‖ := by
      fin_cases a; exacts [min_le_left _ _, min_le_right _ _]
    have g2 := (norm_add_le (X - k • (n₀ : Space3) + Y) (μ • P)).trans (add_le_add_left (norm_add_le _ _) _)
    rw [e] at g1
    have g4 : ‖μ • P‖ ≤ ‖P‖ := by rw [norm_smul, Real.norm_of_nonneg m0.le]; exact mul_le_of_le_one_left (norm_nonneg _) m1
    have g3 : μ * w ≤ w := mul_le_of_le_one_left hw.le m1
    linarith
  have hμa := M.μ_add
  have ac := LongTail.wholeFinal_accidental (ρ₁ := ρ₁) (ρ₂ := ρ₂) H.core_lt H.tail_le M hF2 hG (measurable_haloBound ω C₂ l (q₁ + q₂) (k • (n₀ : Space3))) bound (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3))
    measurableSet_closedBall measurableSet_closedBall (isCompact_selected M (q₁ + q₂) w η).measurableSet (closed_selected_subset M (q₁ + q₂) w η) (D₁ := ENNReal.ofReal (C₃ * (l ^ 7)⁻¹)) (D₂ := ENNReal.ofReal (C₃ * (l ^ 7)⁻¹))
    (fun a κ hκ => dens l l1 (q₁ + q₂) (k • (n₀ : Space3)) (fun P => site (k • (n : Space3)) (k • (n' : Space3)) a + κ - M.μ₁ • P) fun P => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hκ
      exact far a (P - (q₁ + q₂)) _ (-(κ - M.μ₁ • (q₁ + q₂))) M.μ₁ hμ₁ (by linarith) (by rwa [norm_neg]) (by module))
    (fun a κ hκ => dens l l1 (q₁ + q₂) (k • (n₀ : Space3)) (fun P => site (k • (n : Space3)) (k • (n' : Space3)) a - κ + M.μ₂ • P) fun P => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hκ
      rw [← norm_neg (P - (q₁ + q₂))]
      exact far a (-(P - (q₁ + q₂))) _ (κ - M.μ₂ • (q₁ + q₂)) M.μ₂ hμ₂ (by linarith) hκ (by module))
  have vk : volume (M.selected (Metric.closedBall (q₁ + q₂) w) (Metric.closedBall 0 η)) = ENNReal.ofReal (V * U) := by
    rw [volume_selected, hV, hU, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, measureReal_def, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne, ENNReal.ofReal_toReal measure_ball_lt_top.ne, Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : Space3) η]
  rw [← hW, vk, show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at ac
  rw [← hW]
  refine ac.trans ?_
  calc _ = 32 * C₃ ^ 2 * V / (c * c') / l * (U * (c * (l ^ 7)⁻¹ / 2) * (c' * (l ^ 6)⁻¹)) := by field_simp; ring
    _ ≤ _ := by gcongr

end SixTail

end PhyslibColdAtoms.Scattering
