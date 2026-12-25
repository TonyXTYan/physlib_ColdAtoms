/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.Directions
import PhyslibColdAtoms.Scattering.Legendre

/-!
# The partial waves do not mix over the directions

## Overview

Two beams along `m` and `e` have the partial waves `P_l(n·m)` and `P_l(n·e)` in the direction `n`. Over
all directions `n` only waves with the same `l` have something in common.

The proof turns the frame about `m`: an average of `P_l(n·e)` with a weight in `n·m` solves Legendre's
equation in the angle between `m` and `e` (`hasDerivAt_axisAverage'`), and this equation has only one
solution that is regular at `e = m` (`eq_zero_of_angular`).

## Key results

* `integral_mul_legendre` : `∫ g(n·m) P_l(n·e) dΩ(n) = (∫ g(n·m) P_l(n·m) dΩ(n)) P_l(m·e)`, for any
  continuous `g` (the formula of Funk and Hecke in space).
* `integral_legendre_mul_of_ne` : `∫ P_j(n·m) P_l(n·e) dΩ(n) = 0` for `j ≠ l`.
* `integral_legendre_mul_self` : `∫ P_l(n·m) P_l(n·e) dΩ(n) = 4π/(2l+1) P_l(m·e)`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Module
open scoped Topology

/-! ## A. Frames -/

/-- A frame with two given perpendicular axes. -/
lemma exists_frame {m w : Space3} (hm : ‖m‖ = 1) (hw : ‖w‖ = 1) (h : inner ℝ m w = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ Space3, b 0 = m ∧ b 1 = w := by
  have h' : inner ℝ w m = 0 := by rw [real_inner_comm]; exact h
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict ![m, w, 0]) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [h, h', hm, hw, Subtype.ext_iff]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, by simpa using hb 0 (by simp), by simpa using hb 1 (by simp)⟩

/-- Every direction is in the plane of a frame that starts with a given one. -/
lemma exists_frame_angle (m e : Direction) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ Space3) (θ : ℝ), θ ∈ Icc 0 Real.pi ∧ b 0 = m ∧
      (e : Space3) = Real.cos θ • b 0 + Real.sin θ • b 1 := by
  obtain ⟨t, ht⟩ : ∃ t, t = inner ℝ (m : Space3) (e : Space3) := ⟨_, rfl⟩
  have h1 : |t| ≤ 1 := by
    rw [ht]; simpa using abs_real_inner_le_norm (m : Space3) (e : Space3)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have hmm : inner ℝ (m : Space3) (m : Space3) = 1 := by rw [real_inner_self_eq_norm_sq]; simp
  have hee : inner ℝ (e : Space3) (e : Space3) = 1 := by rw [real_inner_self_eq_norm_sq]; simp
  have hem : inner ℝ (e : Space3) (m : Space3) = t := by rw [real_inner_comm, ht]
  obtain ⟨q, hq⟩ : ∃ q, q = (e : Space3) - t • (m : Space3) := ⟨_, rfl⟩
  have hmq : inner ℝ (m : Space3) q = 0 := by
    rw [hq, inner_sub_right, real_inner_smul_right, hmm, ← ht]; ring
  have hqq : ‖q‖ ^ 2 = 1 - t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hmm, hee, hem, ← ht]
    ring
  have hs : Real.sin (Real.arccos t) = ‖q‖ := by
    rw [Real.sin_arccos, ← hqq, Real.sqrt_sq (norm_nonneg _)]
  have hang : Real.arccos t ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  by_cases h0 : q = 0
  · obtain ⟨b, hb⟩ := (show Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => (m : Space3)) from by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      rcases hi with rfl; rcases hj with rfl
      simp).exists_orthonormalBasis_extension_of_card_eq (by simp)
    refine ⟨b, Real.arccos t, hang, hb 0 rfl, ?_⟩
    rw [hs, h0, norm_zero, zero_smul, add_zero, hb 0 rfl, Real.cos_arccos h2 h3]
    rw [h0] at hq
    exact (sub_eq_zero.1 hq.symm)
  · have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 h0
    obtain ⟨b, hb0, hb1⟩ := exists_frame (m := (m : Space3)) (w := ‖q‖⁻¹ • q) (by simp)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]) (by rw [real_inner_smul_right, hmq, mul_zero])
    refine ⟨b, Real.arccos t, hang, hb0, ?_⟩
    rw [hs, hb0, hb1, smul_smul, mul_inv_cancel₀ hn, one_smul, Real.cos_arccos h2 h3, hq]
    abel

/-- The components of a direction in a frame. -/
noncomputable def coord (b : OrthonormalBasis (Fin 3) ℝ Space3) (i : Fin 3) (n : Direction) : ℝ :=
  inner ℝ (n : Space3) (b i)

lemma coord_def (b : OrthonormalBasis (Fin 3) ℝ Space3) (i : Fin 3) (n : Direction) :
    coord b i n = inner ℝ (n : Space3) (b i) := rfl

lemma continuous_coord (b : OrthonormalBasis (Fin 3) ℝ Space3) (i : Fin 3) : Continuous (coord b i) :=
  continuous_inner_direction (b i)

lemma sum_coord_sq (b : OrthonormalBasis (Fin 3) ℝ Space3) (n : Direction) :
    coord b 0 n ^ 2 + coord b 1 n ^ 2 + coord b 2 n ^ 2 = 1 := by
  have := b.sum_sq_norm_inner_left (n : Space3)
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three] at this
  rw [coord, coord, coord, this]; simp

/-- An integral over all directions is the same in every frame. -/
lemma integral_frame (b b' : OrthonormalBasis (Fin 3) ℝ Space3) (F : ℝ → ℝ → ℝ → ℝ) :
    ∫ n : Direction, F (coord b 0 n) (coord b 1 n) (coord b 2 n) ∂solidAngle =
      ∫ n : Direction, F (coord b' 0 n) (coord b' 1 n) (coord b' 2 n) ∂solidAngle := by
  have h : ∀ i, b.equiv b' (Equiv.refl _) (b i) = b' i := fun i => by simp
  rw [← integral_turn (b.equiv b' (Equiv.refl _)) fun n : Direction => F (coord b' 0 n)
    (coord b' 1 n) (coord b' 2 n)]
  simp only [coord, coe_turn, ← h, LinearIsometryEquiv.inner_map_map]

/-- The frame turned about its first axis. -/
lemma exists_frame_turn (b : OrthonormalBasis (Fin 3) ℝ Space3) (ψ : ℝ) :
    ∃ b' : OrthonormalBasis (Fin 3) ℝ Space3, b' 0 = b 0 ∧ b' 1 = Real.cos ψ • b 1 + Real.sin ψ • b 2 ∧
      b' 2 = -Real.sin ψ • b 1 + Real.cos ψ • b 2 := by
  have hb : ∀ i j, inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 := orthonormal_iff_ite.1 b.orthonormal
  have hv : Orthonormal ℝ ((univ : Set (Fin 3)).domRestrict
      ![b 0, Real.cos ψ • b 1 + Real.sin ψ • b 2, -Real.sin ψ • b 1 + Real.cos ψ • b 2]) := by
    have hc := Real.sin_sq_add_cos_sq ψ
    have h1 : ‖Real.cos ψ • b 1 + Real.sin ψ • b 2‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hb]
      norm_num; linarith
    have h2 : ‖-Real.sin ψ • b 1 + Real.cos ψ • b 2‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hb]
      norm_num; linarith
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    fin_cases i <;> fin_cases j <;> first
      | (simp [Subtype.ext_iff, h1]; done)
      | (simp [-neg_smul, Subtype.ext_iff, h2]; done)
      | (simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hb, Subtype.ext_iff, mul_comm])
  obtain ⟨b', hb'⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b', by simpa using hb' 0 trivial, by simpa using hb' 1 trivial, by simpa using hb' 2 trivial⟩

/-! ## B. Derivatives of integrals over the directions -/

lemma hasDerivAt_integral_direction {F F' : ℝ → Direction → ℝ} (hF : ∀ s, Continuous (F s))
    (hF' : Continuous fun y : ℝ × Direction => F' y.1 y.2) (h : ∀ s n, HasDerivAt (fun s => F s n) (F' s n) s) (s : ℝ) :
    HasDerivAt (fun s => ∫ n, F s n ∂solidAngle) (∫ n, F' s n ∂solidAngle) s := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := s - 1) (b := s + 1)).prod (isCompact_univ (X := Direction))).exists_bound_of_continuousOn
    hF'.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := solidAngle) (F := F) (F' := F') (bound := fun _ => M)
    (s := Icc (s - 1) (s + 1)) (Icc_mem_nhds (by linarith) (by linarith)) (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    (integrable_direction (hF s)) (hF'.comp (by fun_prop : Continuous fun n : Direction => (s, n))).aestronglyMeasurable
    (ae_of_all _ fun n t ht => hM (t, n) ⟨ht, mem_univ _⟩) (integrable_const _) (ae_of_all _ fun n t _ => h t n)).2

lemma continuous_legendre' (l : ℕ) : Continuous (legendre' l) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_legendre' l x).continuousAt

lemma continuous_legendre'' (l : ℕ) : Continuous (legendre'' l) :=
  (Polynomial.derivative (Polynomial.derivative (legendreP l))).continuous

/-- The slope of an average along a turn, for the value of a function. -/
lemma hasDerivAt_turn_value {g x y : Direction → ℝ} {p p' : ℝ → ℝ} (hg : Continuous g) (hx : Continuous x)
    (hy : Continuous y) (hp' : Continuous p') (h : ∀ u, HasDerivAt p (p' u) u) (s : ℝ) :
    HasDerivAt (fun s => ∫ n, g n * p (Real.cos s * x n + Real.sin s * y n) ∂solidAngle)
      (∫ n, g n * ((-Real.sin s * x n + Real.cos s * y n) * p' (Real.cos s * x n + Real.sin s * y n)) ∂solidAngle) s := by
  have hp : Continuous p := continuous_iff_continuousAt.2 fun u => (h u).continuousAt
  refine hasDerivAt_integral_direction (F := fun s n => g n * p (Real.cos s * x n + Real.sin s * y n))
    (F' := fun s n => g n * ((-Real.sin s * x n + Real.cos s * y n) * p' (Real.cos s * x n + Real.sin s * y n)))
    (fun s => by fun_prop) (by fun_prop) (fun s n => ?_) s
  have hu : HasDerivAt (fun s => Real.cos s * x n + Real.sin s * y n) (-Real.sin s * x n + Real.cos s * y n) s :=
    ((Real.hasDerivAt_cos s).mul_const (x n)).add ((Real.hasDerivAt_sin s).mul_const (y n))
  refine (((h _).comp s hu).const_mul (g n)).congr_deriv ?_
  ring

/-- The slope of an average along a turn, for the slope of a function. -/
lemma hasDerivAt_turn_slope {g w x y : Direction → ℝ} {p p' : ℝ → ℝ} (a : ℝ) (hg : Continuous g) (hw : Continuous w)
    (hx : Continuous x) (hy : Continuous y) (hp' : Continuous p') (h : ∀ u, HasDerivAt p (p' u) u) (s : ℝ) :
    HasDerivAt (fun s => ∫ n, g n * ((-Real.sin s * x n + Real.cos s * y n) *
        p (w n + a * (Real.cos s * x n + Real.sin s * y n))) ∂solidAngle)
      (∫ n, g n * ((-Real.cos s * x n - Real.sin s * y n) * p (w n + a * (Real.cos s * x n + Real.sin s * y n)) +
        a * (-Real.sin s * x n + Real.cos s * y n) ^ 2 * p' (w n + a * (Real.cos s * x n + Real.sin s * y n)))
        ∂solidAngle) s := by
  have hp : Continuous p := continuous_iff_continuousAt.2 fun u => (h u).continuousAt
  refine hasDerivAt_integral_direction (F := fun s n => g n * ((-Real.sin s * x n + Real.cos s * y n) *
        p (w n + a * (Real.cos s * x n + Real.sin s * y n))))
    (F' := fun s n => g n * ((-Real.cos s * x n - Real.sin s * y n) * p (w n + a * (Real.cos s * x n + Real.sin s * y n)) +
        a * (-Real.sin s * x n + Real.cos s * y n) ^ 2 * p' (w n + a * (Real.cos s * x n + Real.sin s * y n))))
    (fun s => by fun_prop) (by fun_prop) (fun s n => ?_) s
  have hu : HasDerivAt (fun s => w n + a * (Real.cos s * x n + Real.sin s * y n))
      (a * (-Real.sin s * x n + Real.cos s * y n)) s :=
    ((((Real.hasDerivAt_cos s).mul_const (x n)).add ((Real.hasDerivAt_sin s).mul_const (y n))).const_mul a).const_add (w n)
  have hv : HasDerivAt (fun s => -Real.sin s * x n + Real.cos s * y n) (-Real.cos s * x n + -Real.sin s * y n) s :=
    ((Real.hasDerivAt_sin s).neg.mul_const (x n)).add ((Real.hasDerivAt_cos s).mul_const (y n))
  refine ((hv.mul ((h _).comp s hu)).const_mul (g n)).congr_deriv ?_
  simp only [Function.comp]
  ring

/-! ## C. The angular equation for an average -/

section Average

variable {f : ℝ → ℝ} (hf : Continuous f) (b : OrthonormalBasis (Fin 3) ℝ Space3) (l : ℕ)
include hf

/-- Turning about the first axis changes nothing. -/
lemma integral_turn_axis (θ : ℝ) :
    ∫ n : Direction, f (coord b 0 n) * (coord b 1 n *
        legendre' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n)) ∂solidAngle =
      Real.sin θ * ∫ n : Direction, f (coord b 0 n) * (coord b 2 n ^ 2 *
        legendre'' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n)) ∂solidAngle := by
  have c0 := continuous_coord b 0
  have c1 := continuous_coord b 1
  have c2 := continuous_coord b 2
  have cl' := continuous_legendre' l
  have cl'' := continuous_legendre'' l
  have h2 := hasDerivAt_turn_slope (g := fun n => f (coord b 0 n)) (w := fun n => Real.cos θ * coord b 0 n)
    (Real.sin θ) (hf.comp c0) (continuous_const.mul c0) c1 c2 cl'' (hasDerivAt_legendre' l) 0
  have h1 : ∀ ψ, ∫ n, f (coord b 0 n) * ((-Real.sin ψ * coord b 1 n + Real.cos ψ * coord b 2 n) *
      legendre' l (Real.cos θ * coord b 0 n + Real.sin θ * (Real.cos ψ * coord b 1 n + Real.sin ψ * coord b 2 n)))
        ∂solidAngle = ∫ n, f (coord b 0 n) * (coord b 2 n * legendre' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n))
        ∂solidAngle := fun ψ => by
    obtain ⟨b', e0, e1, e2⟩ := exists_frame_turn b ψ
    have h := integral_frame b' b fun x y z => f x * (z * legendre' l (Real.cos θ * x + Real.sin θ * y))
    have e0' : ∀ n, coord b' 0 n = coord b 0 n := fun n => by rw [coord_def, e0, coord_def]
    have e1' : ∀ n, coord b' 1 n = Real.cos ψ * coord b 1 n + Real.sin ψ * coord b 2 n := fun n => by
      rw [coord_def, e1, inner_add_right, real_inner_smul_right, real_inner_smul_right, coord_def, coord_def]
    have e2' : ∀ n, coord b' 2 n = -Real.sin ψ * coord b 1 n + Real.cos ψ * coord b 2 n := fun n => by
      rw [coord_def, e2, inner_add_right, real_inner_smul_right, real_inner_smul_right, coord_def, coord_def]
    simp only [e0', e1', e2'] at h
    exact h
  generalize (∫ n, f (coord b 0 n) * (coord b 2 n * legendre' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n))
        ∂solidAngle) = J at h1
  rw [funext h1] at h2
  have h3 := h2.unique (hasDerivAt_const (0 : ℝ) J)
  simp only [Real.sin_zero, Real.cos_zero, zero_mul, one_mul, neg_zero, zero_add, add_zero, sub_zero] at h3
  have h4 : ∀ n, f (coord b 0 n) * (-1 * coord b 1 n * legendre' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n) +
      Real.sin θ * coord b 2 n ^ 2 * legendre'' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n)) =
      Real.sin θ * (f (coord b 0 n) * (coord b 2 n ^ 2 *
        legendre'' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n))) -
      f (coord b 0 n) * (coord b 1 n * legendre' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n)) := fun n => by ring
  simp only [h4] at h3
  have iQ : Integrable (fun n => f (coord b 0 n) * (coord b 2 n ^ 2 *
      legendre'' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n))) solidAngle := integrable_direction (by fun_prop)
  have iT : Integrable (fun n => f (coord b 0 n) * (coord b 1 n *
      legendre' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n))) solidAngle := integrable_direction (by fun_prop)
  rw [integral_sub (iQ.const_mul _) iT, integral_const_mul] at h3
  linarith

/-- The average of `P_l` over the directions, with a weight that depends on the angle to the first axis. -/
noncomputable def axisAverage (f : ℝ → ℝ) (b : OrthonormalBasis (Fin 3) ℝ Space3) (l : ℕ) (θ : ℝ) : ℝ :=
  ∫ n : Direction, f (coord b 0 n) *
    legendre l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n) ∂solidAngle

/-- Its slope. -/
noncomputable def axisAverage' (f : ℝ → ℝ) (b : OrthonormalBasis (Fin 3) ℝ Space3) (l : ℕ) (θ : ℝ) : ℝ :=
  ∫ n : Direction, f (coord b 0 n) *
    ((-Real.sin θ * coord b 0 n + Real.cos θ * coord b 1 n) *
    legendre' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n)) ∂solidAngle

lemma hasDerivAt_axisAverage (θ : ℝ) : HasDerivAt (axisAverage f b l) (axisAverage' f b l θ) θ :=
  hasDerivAt_turn_value (hf.comp (continuous_coord b 0)) (continuous_coord b 0) (continuous_coord b 1)
    (continuous_legendre' l) (hasDerivAt_legendre l) θ

/-- **The average solves the angular equation.** -/
lemma hasDerivAt_axisAverage' {θ : ℝ} (hθ : Real.sin θ ≠ 0) : HasDerivAt (axisAverage' f b l)
    (-(Real.cos θ / Real.sin θ) * axisAverage' f b l θ - l * (l + 1) * axisAverage f b l θ) θ := by
  have c0 := continuous_coord b 0
  have c1 := continuous_coord b 1
  have c2 := continuous_coord b 2
  have cl := continuous_legendre l
  have cl' := continuous_legendre' l
  have cl'' := continuous_legendre'' l
  have h := hasDerivAt_turn_slope (w := fun _ => 0) 1 (hf.comp c0) continuous_const c0 c1 cl'' (hasDerivAt_legendre' l) θ
  simp only [zero_add, one_mul, Function.comp] at h
  refine h.congr_deriv ?_
  have key := integral_turn_axis hf b l θ
  obtain ⟨T, hT⟩ : ∃ T : Direction → ℝ, T = fun n => f (coord b 0 n) * (coord b 1 n *
        legendre' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Direction → ℝ, Q = fun n => f (coord b 0 n) * (coord b 2 n ^ 2 *
        legendre'' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n)) := ⟨_, rfl⟩
  have key' : (∫ n, T n ∂solidAngle) / Real.sin θ = ∫ n, Q n ∂solidAngle := by
    rw [hT, hQ, key]; field_simp
  have iT : Integrable T solidAngle := integrable_direction (by rw [hT]; fun_prop)
  have iQ : Integrable Q solidAngle := integrable_direction (by rw [hQ]; fun_prop)
  rw [axisAverage', axisAverage, ← integral_const_mul, ← integral_const_mul]
  have i1 : Integrable (fun n => -(Real.cos θ / Real.sin θ) * (f (coord b 0 n) *
      ((-Real.sin θ * coord b 0 n + Real.cos θ * coord b 1 n) *
      legendre' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n)))) solidAngle := integrable_direction (by fun_prop)
  have i2 : Integrable (fun n => l * (l + 1) * (f (coord b 0 n) *
      legendre l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n))) solidAngle := integrable_direction (by fun_prop)
  have i3 : Integrable (fun n => f (coord b 0 n) * ((-Real.cos θ * coord b 0 n - Real.sin θ * coord b 1 n) *
      legendre' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n) +
      (-Real.sin θ * coord b 0 n + Real.cos θ * coord b 1 n) ^ 2 *
      legendre'' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n))) solidAngle := integrable_direction (by fun_prop)
  rw [← integral_sub i1 i2]
  have h0 : ∫ n, (T n / Real.sin θ - Q n) ∂solidAngle = 0 := by
    rw [integral_sub (iT.div_const _) iQ, integral_div, key', sub_self]
  have i4 := i1.sub i2
  simp only [Pi.sub_def] at i4
  rw [← sub_eq_zero, ← integral_sub i3 i4, ← h0]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  have hn := sum_coord_sq b n
  have hode := legendre_ode l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n)
  have hsc := Real.sin_sq_add_cos_sq θ
  simp only [hT, hQ]
  generalize coord b 0 n = x at *
  generalize coord b 1 n = y at *
  generalize coord b 2 n = z at *
  generalize legendre'' l (Real.cos θ * x + Real.sin θ * y) = p2 at *
  generalize legendre' l (Real.cos θ * x + Real.sin θ * y) = p1 at *
  generalize legendre l (Real.cos θ * x + Real.sin θ * y) = p0 at *
  generalize Real.cos θ = c at *
  generalize Real.sin θ = s at *
  field_simp
  have e1 : 1 - (c * x + s * y) ^ 2 = (-(s * x) + c * y) ^ 2 + z ^ 2 := by
    linear_combination (-x ^ 2 - y ^ 2) * hsc - hn
  rw [e1] at hode
  linear_combination (f x * s) * hode + (f x * y * p1) * hsc

end Average

/-! ## D. Its only regular solution -/

private lemma antitoneOn_of_slope {F : ℝ → ℝ} {a b : ℝ} (hF : Continuous F)
    (h : ∀ x ∈ Ioo a b, ∃ s, HasDerivAt F s x ∧ s ≤ 0) : AntitoneOn F (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hF.continuousOn (fun x hx => ?_) fun x hx => ?_ <;>
    rw [interior_Icc] at hx <;> obtain ⟨s, h1, h2⟩ := h x hx
  · exact h1.differentiableAt.differentiableWithinAt
  · rw [h1.deriv]; exact h2

/-- A regular solution of the angular equation that starts at zero is zero. -/
lemma eq_zero_of_angular {D D' : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ θ, HasDerivAt D (D' θ) θ)
    (h' : ∀ θ, Real.sin θ ≠ 0 → HasDerivAt D' (-(Real.cos θ / Real.sin θ) * D' θ - c * D θ) θ)
    (hcD : Continuous D') (h0 : D 0 = 0) (h0' : D' 0 = 0) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) : D θ = 0 := by
  have hπ := Real.pi_pos
  have cD : Continuous D := continuous_iff_continuousAt.2 fun x => (h x).continuousAt
  have hq : ∀ x, Real.sin x ≠ 0 → HasDerivAt (fun x => D' x ^ 2 + c * D x ^ 2)
      (2 * D' x * (-(Real.cos x / Real.sin x) * D' x - c * D x) + c * (2 * D x * D' x)) x := fun x hx => by
    have h1 : HasDerivAt (fun x => D' x ^ 2) (2 * D' x * (-(Real.cos x / Real.sin x) * D' x - c * D x)) x :=
      ((h' x hx).fun_pow 2).congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun x => D x ^ 2) (2 * D x * D' x) x := ((h x).fun_pow 2).congr_deriv (by push_cast; ring)
    exact h1.fun_add (h2.const_mul c)
  have cE : Continuous fun x => D' x ^ 2 + c * D x ^ 2 := (hcD.pow 2).add (continuous_const.mul (cD.pow 2))
  have a1 : AntitoneOn (fun x => D' x ^ 2 + c * D x ^ 2) (Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_slope cE fun x hx => ⟨_, hq x ?_, ?_⟩
    · exact (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])).ne'
    · have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
      have hk := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
      have : 0 ≤ 2 * (Real.cos x / Real.sin x) * D' x ^ 2 := by positivity
      linarith
  have a2 : AntitoneOn (fun x => Real.sin x ^ 2 * (D' x ^ 2 + c * D x ^ 2)) (Icc (Real.pi / 2) Real.pi) := by
    refine antitoneOn_of_slope ((Real.continuous_sin.pow 2).mul cE) fun x hx =>
      ⟨2 * c * Real.sin x * Real.cos x * D x ^ 2, ?_, ?_⟩
    · have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) hx.2
      have h1 : HasDerivAt (fun x => Real.sin x ^ 2) (2 * Real.sin x * Real.cos x) x :=
        ((Real.hasDerivAt_sin x).fun_pow 2).congr_deriv (by push_cast; ring)
      refine (h1.fun_mul (hq x hs.ne')).congr_deriv ?_
      have := hs.ne'
      field_simp; ring
    · have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) hx.2
      have hk := Real.cos_nonpos_of_pi_div_two_le_of_le hx.1.le (by linarith [hx.2])
      have : 0 ≤ 2 * c * Real.sin x * D x ^ 2 := by positivity
      nlinarith
  have e1 : ∀ x ∈ Icc 0 (Real.pi / 2), D' x ^ 2 + c * D x ^ 2 ≤ 0 := fun x hx => by
    have := a1 (left_mem_Icc.2 (by linarith)) hx hx.1
    simpa [h0, h0'] using this
  have e2 : ∀ x ∈ Ico 0 Real.pi, D' x = 0 := fun x hx => by
    rcases le_total x (Real.pi / 2) with h1 | h1
    · have h2 := e1 x ⟨hx.1, h1⟩
      have h3 : 0 ≤ c * D x ^ 2 := by positivity
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    · have h2 := a2 (left_mem_Icc.2 (by linarith)) ⟨h1, hx.2.le⟩ h1
      simp only [Real.sin_pi_div_two, one_pow, one_mul] at h2
      have h4 := h2.trans (e1 _ ⟨by linarith, le_rfl⟩)
      have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith) hx.2
      have h5 : D' x ^ 2 + c * D x ^ 2 ≤ 0 := by
        by_contra h6
        push Not at h6
        exact absurd h4 (not_le.2 (by positivity))
      have h3 : 0 ≤ c * D x ^ 2 := by positivity
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  rw [constant_of_has_deriv_right_zero cD.continuousOn (fun x hx => by
    have := (h x).hasDerivWithinAt (s := Ici x)
    rwa [e2 x hx] at this) θ hθ, h0]

/-! ## E. The projections -/

variable {f : ℝ → ℝ}

/-- **A weight that depends on the angle to one axis only keeps every partial wave** (Funk and Hecke):
`∫ g(n·m) P_l(n·e) dΩ(n) = (∫ g(n·m) P_l(n·m) dΩ(n)) P_l(m·e)`. -/
theorem integral_mul_legendre (hf : Continuous f) (l : ℕ) (m e : Direction) :
    ∫ n : Direction, f (inner ℝ (n : Space3) (m : Space3)) * legendre l (inner ℝ (n : Space3) (e : Space3)) ∂solidAngle =
      (∫ n : Direction, f (inner ℝ (n : Space3) (m : Space3)) * legendre l (inner ℝ (n : Space3) (m : Space3)) ∂solidAngle) *
        legendre l (inner ℝ (m : Space3) (e : Space3)) := by
  obtain ⟨b, θ, hθ, hm, he⟩ := exists_frame_angle m e
  have hb : ∀ i j, inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 := orthonormal_iff_ite.1 b.orthonormal
  have hme : inner ℝ (m : Space3) (e : Space3) = Real.cos θ := by
    rw [he, ← hm, inner_add_right, real_inner_smul_right, real_inner_smul_right, hb, hb]; simp
  have e1 : ∀ n : Direction, inner ℝ (n : Space3) (m : Space3) = coord b 0 n := fun n => by rw [coord_def, hm]
  have e2 : ∀ n : Direction, inner ℝ (n : Space3) (e : Space3) = Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n := fun n => by
    rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right, coord_def, coord_def]
  rw [hme]
  simp only [e1, e2]
  obtain ⟨G, hG⟩ : ∃ G, G = ∫ n : Direction, f (coord b 0 n) * legendre l (coord b 0 n) ∂solidAngle := ⟨_, rfl⟩
  rw [← hG]
  have hG0 : axisAverage f b l 0 = G := by
    rw [hG, axisAverage]; simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
  have hG1 : axisAverage' f b l 0 = 0 := by
    have := integral_turn_axis hf b l 0
    simp only [Real.sin_zero, Real.cos_zero, zero_mul, one_mul] at this
    rw [axisAverage']
    simp only [Real.cos_zero, Real.sin_zero, neg_zero, one_mul, zero_mul, zero_add]
    exact this
  have c0 := continuous_coord b 0
  have c1 := continuous_coord b 1
  have cl' := continuous_legendre' l
  have cA : Continuous (axisAverage' f b l) := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_turn_slope (w := fun _ => 0) 1 (hf.comp c0) continuous_const c0 c1 (continuous_legendre'' l)
      (hasDerivAt_legendre' l) x).continuousAt.congr (Eventually.of_forall fun y => by
        simp only [zero_add, one_mul, Function.comp]; rfl)
  have h := eq_zero_of_angular (D := fun θ => axisAverage f b l θ - G * legendre l (Real.cos θ))
    (D' := fun θ => axisAverage' f b l θ - G * (legendre' l (Real.cos θ) * -Real.sin θ)) (c := l * (l + 1)) (by positivity)
    (fun θ => (hasDerivAt_axisAverage hf b l θ).sub (((hasDerivAt_legendre l _).comp θ (Real.hasDerivAt_cos θ)).const_mul G))
    (fun θ hs => by
      refine ((hasDerivAt_axisAverage' hf b l hs).sub ((((hasDerivAt_legendre' l _).comp θ (Real.hasDerivAt_cos θ)).mul
        (Real.hasDerivAt_sin θ).neg).const_mul G)).congr_deriv ?_
      have ho := legendre_ode l (Real.cos θ)
      rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by rw [Real.sin_sq]] at ho
      simp only [Function.comp, Pi.neg_apply]
      field_simp
      linear_combination (-(G * Real.sin θ)) * ho)
    (by fun_prop) (by simp only [hG0, Real.cos_zero, legendre_at_one]; ring) (by simp [hG1]) hθ
  exact sub_eq_zero.1 h

/-- An average that depends on the angle to one axis only is the same for every axis. -/
lemma integral_axis_eq (g : ℝ → ℝ) (m e : Direction) :
    ∫ n : Direction, g (inner ℝ (n : Space3) (m : Space3)) ∂solidAngle =
      ∫ n : Direction, g (inner ℝ (n : Space3) (e : Space3)) ∂solidAngle := by
  obtain ⟨b, -, -, hb, -⟩ := exists_frame_angle m m
  obtain ⟨b', -, -, hb', -⟩ := exists_frame_angle e e
  have h := integral_frame b b' fun x _ _ => g x
  simpa only [coord_def, hb, hb'] using h

/-- There is a direction at every angle to a given one. -/
lemma exists_direction_inner (m : Direction) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ e : Direction, inner ℝ (m : Space3) (e : Space3) = t := by
  obtain ⟨b, -, -, hm, -⟩ := exists_frame_angle m m
  obtain ⟨b', -, h1, -⟩ := exists_frame_turn b 0
  have hb : ∀ i j, inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 := orthonormal_iff_ite.1 b.orthonormal
  have hs : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hn : ‖t • b 0 + √(1 - t ^ 2) • b 1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hb]
    norm_num
    rw [Real.mul_self_sqrt hs]; ring
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
  change inner ℝ (m : Space3) (t • b 0 + √(1 - t ^ 2) • b 1) = t
  rw [← hm, inner_add_right, real_inner_smul_right, real_inner_smul_right, hb, hb]; simp

/-- Two different partial waves have nothing in common along one axis. -/
lemma integral_legendre_mul_axis {j l : ℕ} (hjl : j ≠ l) (m : Direction) :
    ∫ n : Direction, legendre j (inner ℝ (n : Space3) (m : Space3)) * legendre l (inner ℝ (n : Space3) (m : Space3))
      ∂solidAngle = 0 := by
  by_contra h0
  have h1 : ∀ t ∈ Icc (-1 : ℝ) 1, legendre l t = legendre j t := fun t ht => by
    obtain ⟨e, he⟩ := exists_direction_inner m ht
    have e1 := integral_mul_legendre (continuous_legendre j) l m e
    have e2 := integral_mul_legendre (continuous_legendre l) j e m
    rw [integral_axis_eq (fun x => legendre l x * legendre j x) e m, real_inner_comm, he] at e2
    rw [he] at e1
    simp only [mul_comm (legendre l _) (legendre j _)] at e2
    exact mul_left_cancel₀ h0 (e1.symm.trans e2)
  have h2 : legendreP l = legendreP j := Polynomial.eq_of_infinite_eval_eq _ _
    ((Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht => by
      have := h1 t ht
      unfold legendre at this
      exact this)
  have o1 := legendre_ode l 1
  have o2 := legendre_ode j 1
  have e1 : legendre' l 1 = legendre' j 1 := by unfold legendre'; rw [h2]
  rw [legendre_at_one] at o1 o2
  rw [e1] at o1
  have h3 : ((l : ℝ) - j) * (l + j + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact hjl (by exact_mod_cast (sub_eq_zero.1 h4).symm)
  · have : (0 : ℝ) < l + j + 1 := by positivity
    exact this.ne' h4

/-- `∫ P_l(n·m)² dΩ(n) = 4π/(2l+1)`. -/
lemma integral_legendre_sq (l : ℕ) (m : Direction) :
    ∫ n : Direction, legendre l (inner ℝ (n : Space3) (m : Space3)) * legendre l (inner ℝ (n : Space3) (m : Space3))
      ∂solidAngle = 4 * Real.pi / (2 * l + 1) := by
  have cx := continuous_inner_direction (m : Space3)
  have cl := continuous_legendre
  have hI : ∀ i j : ℕ, Integrable (fun n : Direction => legendre i (inner ℝ (n : Space3) (m : Space3)) *
      legendre j (inner ℝ (n : Space3) (m : Space3))) solidAngle := fun i j =>
    integrable_direction (((cl i).comp cx).mul ((cl j).comp cx))
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℕ → ℝ, X = fun i j => ∫ n : Direction, inner ℝ (n : Space3) (m : Space3) *
      (legendre i (inner ℝ (n : Space3) (m : Space3)) * legendre j (inner ℝ (n : Space3) (m : Space3))) ∂solidAngle := ⟨_, rfl⟩
  have hXI : ∀ i j : ℕ, Integrable (fun n : Direction => inner ℝ (n : Space3) (m : Space3) *
      (legendre i (inner ℝ (n : Space3) (m : Space3)) * legendre j (inner ℝ (n : Space3) (m : Space3)))) solidAngle :=
    fun i j => integrable_direction (cx.mul (((cl i).comp cx).mul ((cl j).comp cx)))
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ → ℝ, N = fun i j => ∫ n : Direction, legendre i (inner ℝ (n : Space3) (m : Space3)) *
      legendre j (inner ℝ (n : Space3) (m : Space3)) ∂solidAngle := ⟨_, rfl⟩
  have hrec : ∀ i j : ℕ, (i + 2) * N (i + 2) j = (2 * i + 3) * X (i + 1) j - (i + 1) * N i j := fun i j => by
    simp only [hN, hX]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hXI _ _).const_mul _) ((hI _ _).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    have := legendre_add_two i (inner ℝ (n : Space3) (m : Space3))
    linear_combination (legendre j (inner ℝ (n : Space3) (m : Space3))) * this
  have hoff : ∀ i j, i ≠ j → N i j = 0 := fun i j h => by rw [hN]; exact integral_legendre_mul_axis h m
  have hsymm : ∀ i j, X i j = X j i := fun i j => by
    simp only [hX]; congr 1; funext n; ring
  have r1 : ∀ i : ℕ, (2 * i + 3) * X (i + 1) i = (i + 1) * N i i := fun i => by
    have := hrec i i
    rw [hoff _ _ (by omega : i + 2 ≠ i)] at this
    linarith
  have r2 : ∀ i : ℕ, (i + 2) * N (i + 2) (i + 2) = (2 * i + 3) * X (i + 1) (i + 2) := fun i => by
    have := hrec i (i + 2)
    rw [hoff _ _ (by omega : i ≠ i + 2)] at this
    linarith
  have h0 : N 0 0 = 4 * Real.pi := by
    simp only [hN, legendre_zero, mul_one, integral_const, smul_eq_mul]
    exact solidAngle_univ
  have h1 : N 1 1 = 4 * Real.pi / 3 := by
    have e : N 1 1 = X 1 0 := by simp only [hN, hX, legendre_zero, legendre_one, mul_one]
    have := r1 0
    rw [e]; push_cast at this; linarith
  have main : ∀ i : ℕ, N i i = 4 * Real.pi / (2 * i + 1) := fun i => by
    induction i with
    | zero => rw [h0]; simp
    | succ i ih =>
      cases i with
      | zero => rw [h1]; norm_num
      | succ i =>
        have a := r2 i
        have b := r1 (i + 1)
        rw [hsymm] at a
        rw [ih] at b
        push_cast at a b ⊢
        have p1 : (0 : ℝ) < 2 * i + 3 := by positivity
        have p2 : (0 : ℝ) < 2 * i + 5 := by positivity
        have p3 : (0 : ℝ) < i + 2 := by positivity
        have e1 : X (i + 1 + 1) (i + 1) = (i + 2) * (4 * Real.pi) / ((2 * i + 3) * (2 * i + 5)) := by
          rw [eq_div_iff (by positivity)]
          have : 2 * ((i : ℝ) + 1) + 1 = 2 * i + 3 := by ring
          rw [this] at b
          field_simp at b
          linear_combination b
        rw [show i + 2 = i + 1 + 1 by rfl, e1] at a
        have e2 : N (i + 1 + 1) (i + 1 + 1) = 4 * Real.pi / (2 * i + 5) := by
          have p4 := p3.ne'
          apply mul_left_cancel₀ p4
          rw [a]; field_simp
        rw [e2]; congr 1; ring
  have := main l
  rwa [hN] at this

/-- **Different partial waves do not mix over the directions**: `∫ P_j(n·m) P_l(n·e) dΩ(n) = 0`. -/
theorem integral_legendre_mul_of_ne {j l : ℕ} (hjl : j ≠ l) (m e : Direction) :
    ∫ n : Direction, legendre j (inner ℝ (n : Space3) (m : Space3)) * legendre l (inner ℝ (n : Space3) (e : Space3))
      ∂solidAngle = 0 := by
  rw [integral_mul_legendre (continuous_legendre j), integral_legendre_mul_axis hjl, zero_mul]

/-- **One partial wave repeats itself**: `∫ P_l(n·m) P_l(n·e) dΩ(n) = 4π/(2l+1) P_l(m·e)`. -/
theorem integral_legendre_mul_self (l : ℕ) (m e : Direction) :
    ∫ n : Direction, legendre l (inner ℝ (n : Space3) (m : Space3)) * legendre l (inner ℝ (n : Space3) (e : Space3))
      ∂solidAngle = 4 * Real.pi / (2 * l + 1) * legendre l (inner ℝ (m : Space3) (e : Space3)) := by
  rw [integral_mul_legendre (continuous_legendre l), integral_legendre_sq]

end PhyslibColdAtoms.Scattering
