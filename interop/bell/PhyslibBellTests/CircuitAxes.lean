/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CircuitReadout
import PhyslibQuantumMechanics.Nonlocality.SpinTensor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Retuning the circuit after phase noise

Each wire independently receives a Pauli Z with the same probability p.
The longitudinal part of the correlation survives and the transverse
part is reduced by v = (1 − 2p)². Alice keeps her original settings.
Bob replaces ±π/4 by ±arctan v. This attains the unrestricted maximum,
even when the original four circuits give a local table.
-/

namespace PhyslibBellTests.CircuitAxes

open PhyslibQuantumMechanics TwoQubit Circuit.Noise Real InnerProductSpace

noncomputable section

/-- Correlation tensor in X,Y,Z order, with a negative Y component for Φ⁺. -/
def channel (v : ℝ) : Tensor where
  toFun b := !₂[v * b 0, -v * b 1, b 2]
  map_add' := by intros; ext i; fin_cases i <;> simp [mul_add]
  map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring

variable {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)

/-- All measurement angles, including nonzero azimuths, give the
Born table specified by the diagonal tensor and zero local means. -/
theorem cell (θ φ η ψ : ℝ) (a b : Bool) :
    Circuit.Noise.prob (dephasing p hp) (dephasing p hp) θ φ η ψ a b =
    (1 + Circuit.sign a * Circuit.sign b *
      ⟪SpinBell.axis θ φ, channel ((1 - 2*p)^2) (SpinBell.axis η ψ)⟫_ℝ) / 4 := by
  rw [Circuit.Noise.probability, EuclideanSpace.inner_eq_star_dotProduct]
  simp [fringe, offset, longitudinal, transverse, gain, dephasing, channel,
    SpinBell.axis, dotProduct, Fin.sum_univ_three, cos_add]
  left
  ring

private theorem image_sq (v : ℝ) (i : Fin 3) :
    squaredGain (channel v) i =
      v^2 + (1 - v^2) * (frame (channel v) i 2)^2 := by
  have h := length_sq (frame (channel v) i)
  rw [(frame _).orthonormal.1, one_pow] at h
  rw [gain_eq, length_sq]
  simp [channel] at h ⊢
  linear_combination -v^2 * h

private theorem plane (v : ℝ) (hv : v^2 ≤ 1) :
    squaredGain (channel v) 0 + squaredGain (channel v) 1 ≤ 1 + v^2 := by
  let z : Axis := !₂[0,0,1]
  have e (x : Axis) : ⟪x,z⟫_ℝ = x 2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, z]
  have h := (frame (channel v)).sum_inner_mul_inner z z
  simp_rw [real_inner_comm (frame _ _) z, e] at h
  rw [Fin.sum_univ_three] at h
  have hz : z 2 = 1 := rfl
  rw [hz] at h
  rw [image_sq, image_sq]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (frame (channel v) 2 2)),
    congrArg (fun t => (1 - v^2) * t) h]

/-- Retain Z and X on the first wire and use opposite polar angles on
the second, with all azimuths zero. -/
def settings (β : ℝ) : Fine.Table := fun x y a b =>
  Circuit.Noise.prob (dephasing p hp) (dephasing p hp)
    (Circuit.alice x) 0 (if y then -β else β) 0 a b

/-- Every shot has a bit at both sites, independently of the chosen angle. -/
theorem valid (β : ℝ) : Fine.Valid (settings hp β) := by
  constructor
  · exact fun _ _ _ _ => Circuit.pair_nonneg (built ..) (built ..)
  · intro x y
    simp only [Fintype.sum_bool, settings, cell, Circuit.sign, Bool.false_eq_true, ↓reduceIte]
    ring

theorem score_angle (β : ℝ) :
    Fine.score (settings hp β) false false = 2 * (cos β + (1 - 2*p)^2 * sin β) := by
  simp [Fine.score, Fine.corr, settings, Circuit.Noise.probability, Circuit.sign,
    Circuit.alice, fringe, offset, longitudinal, transverse, gain, dephasing]
  ring

/-- The new angles are realised by the same rotation gates. -/
theorem retuned :
    Fine.score (settings hp (arctan ((1 - 2*p)^2))) false false =
      2 * √(1 + (1 - 2*p)^4) := by
  rw [score_angle, cos_arctan, sin_arctan, ← pow_mul, show 2 * 2 = 4 from rfl]
  field_simp
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + (1 - 2*p)^4 by positivity)]

/-- Even arbitrary unit Bloch axes cannot improve the retuned score. -/
theorem optimal :
    IsGreatest (scores (channel ((1 - 2*p)^2)))
      (Fine.score (settings hp (arctan ((1 - 2*p)^2))) false false) := by
  let v := (1 - 2*p)^2
  have hv : v^2 ≤ 1 := by
    have hv' : v ≤ 1 := by unfold v; nlinarith [hp.1, hp.2]
    nlinarith [show 0 ≤ v by unfold v; positivity]
  rw [retuned, show (1 - 2*p)^4 = v^2 by unfold v; ring]
  constructor
  · let z : Axis := !₂[0,0,1]
    let x : Axis := !₂[1,0,0]
    have hz : ‖z‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp
      simp [length_sq, z]
    have hx : ‖x‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp
      simp [length_sq, x]
    have ho : ⟪z,x⟫_ℝ = 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, z, x]
    simpa [length_sq, x, z, channel] using attain_plane (channel v) hz hx ho
  · exact fun _ h => ((horodecki (channel v)).2 h).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (plane v hv)) (by norm_num))

/-- Retuning allows a strict violation unless the random Z completely
removes the transverse coherence. -/
theorem violation_iff :
    2 < Fine.score (settings hp (arctan ((1 - 2*p)^2))) false false ↔ p ≠ 1/2 := by
  rw [retuned]
  constructor
  · rintro h rfl
    norm_num at h
  · intro h
    have ht : 1 - 2*p ≠ 0 := by intro he; apply h; linarith
    have hs : 1 < √(1 + (1 - 2*p)^4) :=
      (Real.lt_sqrt (by norm_num)).2 (by rw [one_pow, lt_add_iff_pos_right]; positivity)
    linarith

/-- The original settings admit a local model exactly where the
decaying transverse term no longer crosses the original threshold.
This checks all eight orientations. -/
theorem fixed_local :
    Circuit.Noise.table (dephasing p hp) (dephasing p hp) ∈ Fine.localPolytope ↔
      (1 - 2*p)^2 ≤ √2 - 1 := by
  rw [← not_lt, ← dephasing_iff p hp, not_lt]
  constructor
  · exact fun h => (le_abs_self _).trans ((Fine.local_constraints h).2.2 false false)
  · intro hs
    refine Fine.mem_localPolytope_iff.mpr
      ⟨Circuit.Noise.valid (dephasing p hp) (dephasing p hp),
        Circuit.Noise.noSignalling (dephasing p hp) (dephasing p hp), fun x y => ?_⟩
    have hv : (1 - 2*p)^2 ≤ 1 := by nlinarith [hp.1, hp.2]
    have lo := mul_nonneg (sq_nonneg (1 - 2*p)) (sqrt_nonneg 2)
    have hi := mul_le_mul_of_nonneg_right hv (sqrt_nonneg 2)
    cases x <;> cases y <;>
      simp [abs_le, Fine.score, Circuit.Noise.corr_eq, Circuit.alice, Circuit.bob, fringe,
        offset, longitudinal, transverse, gain, dephasing, cos_pi_div_four, sin_pi_div_four]
        at hs ⊢ <;>
      constructor <;> linarith

/-- Each wire has an independent one-quarter chance of a Z flip.
The original table is local. Changing Bob's two gate angles alone
produces a violating table. -/
theorem quarter :
    Circuit.Noise.table (dephasing (1/4) (by norm_num)) (dephasing (1/4) (by norm_num))
      ∈ Fine.localPolytope ∧
    2 < Fine.score (settings (p := 1/4) (by norm_num) (arctan (1/4))) false false := by
  constructor
  · rw [fixed_local]
    have h : 1.25 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith
  · have he : (1 - 2 * (1/4 : ℝ))^2 = 1/4 := by norm_num
    have ht : (1/4 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    have h := CircuitAxes.violation_iff ht
    rw [he] at h
    rw [h]
    norm_num

end
end PhyslibBellTests.CircuitAxes
