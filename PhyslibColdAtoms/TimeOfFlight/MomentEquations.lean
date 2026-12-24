/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.TimeOfFlight.ExpansionRates

/-!
# A released cloud with quantum pressure, in terms of a few averages

## Overview

Six averages describe the size of a released cloud: along each axis the mean square `Wᵢ = ∫ xᵢ² n` and
the outward current `Sᵢ = ∫ xᵢ jᵢ`. With `Tᵢ` the kinetic energy along axis `i` and `I` the interaction
energy they obey `Ẇᵢ = 2Sᵢ` and `m Ṡᵢ = 2Tᵢ + I`, with `∑ Tᵢ + I` fixed (`TimeOfFlight/Virial`). These
equations are not closed, since they leave open how the energy is shared. This file shows that they
still pin the cloud to the scaling solution, up to an error in proportion to one number: the energy
`η` that the cloud has above the Thomas-Fermi energy at the start. It holds nothing but calculus.

**First step.** Let `Kᵢ` be the kinetic energy in the frame that moves with the scaling flow, and `P` the
excess of trap and interaction energy in that frame. Both are positive, and
`d/dt (∑ Kᵢ + P) = -2 ∑ (ḃᵢ/bᵢ) Kᵢ - (∑ ḃᵢ/bᵢ) P`, so their sum never exceeds `η`, and it falls as
`1/G²` when `G` grows no faster than any axis (`excess_le`).

**Second step.** The deviation `zᵢ = ½mωᵢ² Wᵢ/bᵢ² - μN/7` of each mean square obeys a linear equation
that is driven by `2Kᵢ + P` alone. Its energy bounds the deviation at all times (`deviation_le`).
-/

namespace PhyslibColdAtoms.TimeOfFlight

open Filter Topology Set
open Finset hiding Ico Ioo Icc Ioi

/-- The averages of a released cloud. `u` stands for `μN/7`, so that `5u` is the Thomas-Fermi energy.
`kinetic` says that the kinetic energy in the moving frame is not negative, `potential` that trap and
interaction energy in that frame are not below the Thomas-Fermi value. -/
structure Moments (ω : Fin 3 → ℝ) (b v : ℝ → Fin 3 → ℝ) (m u E : ℝ) (W S T : ℝ → Fin 3 → ℝ)
    (I : ℝ → ℝ) : Prop where
  dW : ∀ t i, HasDerivAt (fun t => W t i) (2 * S t i) t
  dS : ∀ t i, HasDerivAt (fun t => S t i) ((2 * T t i + I t) / m) t
  energy : ∀ t, ∑ i, T t i + I t = E
  kinetic : ∀ t i, 0 ≤ T t i - m * (v t i / b t i) * S t i + m / 2 * (v t i / b t i) ^ 2 * W t i
  potential : ∀ t, 0 ≤ ∑ i, m / 2 * (ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j)) * W t i + I t -
    5 * u / ∏ j, b t j

section Defs

variable (ω : Fin 3 → ℝ) (b v : ℝ → Fin 3 → ℝ) (m u E : ℝ) (W S T : ℝ → Fin 3 → ℝ) (I : ℝ → ℝ)

/-- Kinetic energy along axis `i` in the frame of the scaling flow. -/
noncomputable def relKinetic (t : ℝ) (i : Fin 3) : ℝ :=
  T t i - m * (v t i / b t i) * S t i + m / 2 * (v t i / b t i) ^ 2 * W t i

/-- Trap and interaction energy in that frame, above the Thomas-Fermi value. -/
noncomputable def relPotential (t : ℝ) : ℝ :=
  ∑ i, m / 2 * (ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j)) * W t i + I t - 5 * u / ∏ j, b t j

/-- The sum of both, `∑ Kᵢ + P`. -/
noncomputable def excess (t : ℝ) : ℝ := ∑ i, relKinetic b v m W S T t i + relPotential ω b m u W I t

/-- The deviation `zᵢ` of the mean square along axis `i`, as an energy. -/
noncomputable def deviation (t : ℝ) (i : Fin 3) : ℝ := m / 2 * ω i ^ 2 * W t i / b t i ^ 2 - u

/-- The current `mωᵢ(Sᵢ - (ḃᵢ/bᵢ)Wᵢ)/bᵢ` that belongs to it. -/
noncomputable def drift (t : ℝ) (i : Fin 3) : ℝ :=
  m * ω i * (S t i - v t i / b t i * W t i) / b t i

/-- The energy of the deviations. -/
noncomputable def deviationEnergy (t : ℝ) : ℝ :=
  1 / 2 * ∑ i, drift ω b v m W S t i ^ 2 +
    ((∑ i, deviation ω b m u W t i) ^ 2 + 2 * ∑ i, deviation ω b m u W t i ^ 2) / (2 * ∏ j, b t j)

end Defs

variable {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ} {m u E : ℝ} {W S T : ℝ → Fin 3 → ℝ} {I : ℝ → ℝ}
  {G G' L L' : ℝ → ℝ}

/-- The derivative of `G² F`. -/
private theorem hasDerivAt_sq_mul {A F : ℝ → ℝ} {A' F' t : ℝ} (hA : HasDerivAt A A' t)
    (hF : HasDerivAt F F' t) :
    HasDerivAt (fun t => A t ^ 2 * F t) (2 * A t * A' * F t + A t ^ 2 * F') t := by
  refine ((hA.fun_pow 2).mul hF).congr_deriv ?_
  push_cast
  ring

private theorem Icc_sub (t : ℝ) : Icc 0 t ⊆ Ici 0 := fun _ hx => hx.1

namespace Moments

variable (hM : Moments ω b v m u E W S T I) (h : IsScaling ω b v) (hω : ∀ i, 0 < ω i) (hm : 0 < m)
  (hC : Comparison ω b v G G' L L')

/-! ## A. The excess energy falls -/

include hM in
theorem relKinetic_nonneg (t : ℝ) (i : Fin 3) : 0 ≤ relKinetic b v m W S T t i := hM.kinetic t i

include hM in
theorem relPotential_nonneg (t : ℝ) : 0 ≤ relPotential ω b m u W I t := hM.potential t

include h in
theorem hasDerivAt_rate (t : ℝ) (i : Fin 3) : HasDerivAt (fun t => v t i / b t i)
    (ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j) - (v t i / b t i) ^ 2) t := by
  have hb := (h.pos t i).ne'
  have hB := (h.volume_pos t).ne'
  refine ((h.deriv_speed t i).div (h.deriv t i) hb).congr_deriv ?_
  field_simp

include h in
theorem hasDerivAt_inv_volume (t : ℝ) : HasDerivAt (fun t => 1 / ∏ j, b t j)
    (-(∑ j, v t j / b t j) * (1 / ∏ j, b t j)) t := by
  have hB := (h.volume_pos t).ne'
  have h1 := (h.hasDerivAt_volume t).inv hB
  simp only [one_div]
  refine h1.congr_deriv ?_
  field_simp

include h in
theorem hasDerivAt_pull (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j))
      (-(2 * (v t i / b t i) + ∑ j, v t j / b t j) * (ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j))) t := by
  have hb := (h.pos t i).ne'
  have hB := (h.volume_pos t).ne'
  have h1 := (hasDerivAt_const t (ω i ^ 2)).div (((h.deriv t i).pow 2).mul (h.hasDerivAt_volume t))
    (mul_ne_zero (pow_ne_zero 2 hb) hB)
  refine h1.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  push_cast
  ring

include hM h hm in
/-- **The balance of the excess energy.** -/
theorem hasDerivAt_excess (t : ℝ) : HasDerivAt (excess ω b v m u W S T I)
    (-(2 * ∑ i, v t i / b t i * relKinetic b v m W S T t i) -
      (∑ i, v t i / b t i) * relPotential ω b m u W I t) t := by
  -- the energy is fixed, so `T` and `I` drop out of the sum
  have e : excess ω b v m u W S T I = fun t => E - m * ∑ i, v t i / b t i * S t i +
      m / 2 * ∑ i, ((v t i / b t i) ^ 2 + ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j)) * W t i -
        5 * u * (1 / ∏ j, b t j) := by
    funext t
    rw [excess, relPotential, ← hM.energy t]
    simp only [relKinetic, Fin.sum_univ_three]
    ring
  rw [e]
  have d1 := HasDerivAt.fun_sum (u := univ) fun i _ => (hasDerivAt_rate h t i).mul (hM.dS t i)
  have d2 := HasDerivAt.fun_sum (u := univ) fun i _ =>
    (((hasDerivAt_rate h t i).pow 2).add (hasDerivAt_pull h t i)).mul (hM.dW t i)
  refine ((((hasDerivAt_const t E).sub (d1.const_mul m)).add (d2.const_mul (m / 2))).sub
    ((hasDerivAt_inv_volume h t).const_mul (5 * u))).congr_deriv ?_
  simp only [relKinetic, relPotential, Pi.pow_apply, Pi.add_apply, div_eq_mul_one_div (5 * u)]
  simp only [Fin.sum_univ_three]
  generalize v t 0 / b t 0 = a₀
  generalize v t 1 / b t 1 = a₁
  generalize v t 2 / b t 2 = a₂
  generalize ω 0 ^ 2 / (b t 0 ^ 2 * ∏ j, b t j) = c₀
  generalize ω 1 ^ 2 / (b t 1 ^ 2 * ∏ j, b t j) = c₁
  generalize ω 2 ^ 2 / (b t 2 ^ 2 * ∏ j, b t j) = c₂
  generalize 1 / ∏ j, b t j = β
  field_simp
  push_cast
  ring

include hM h hm in
/-- **The quantum pressure cannot build up**: `G² (∑ Kᵢ + P) ≤ η` at all later times. -/
theorem excess_le {t : ℝ} (ht : 0 ≤ t) (hC : Comparison ω b v G G' L L') :
    G t ^ 2 * excess ω b v m u W S T I t ≤ excess ω b v m u W S T I 0 := by
  have hc : Continuous (excess ω b v m u W S T I) := continuous_iff_continuousAt.2 fun t =>
    (hM.hasDerivAt_excess h hm t).continuousAt
  have dX := fun (t : ℝ) (ht : 0 < t) =>
    (hasDerivAt_sq_mul (hC.derivG t ht) (hM.hasDerivAt_excess h hm t)).fun_neg
  have key := le_of_slope ht
    (((hC.contG.mono (Icc_sub t)).pow 2).mul hc.continuousOn).neg (fun t ht => dX t ht.1)
    fun t ht => by
      have hG := hC.G_pos t ht.1.le
      have hP := hM.relPotential_nonneg t
      have hK := hM.relKinetic_nonneg t
      have hs := hC.slow t ht.1
      have ha : ∀ i, 0 ≤ v t i / b t i := fun i => div_nonneg (h.speed_nonneg ht.1.le i) (h.pos t i).le
      have k : ∀ i, G t * (G' t * relKinetic b v m W S T t i) ≤
          G t * (v t i / b t i * G t * relKinetic b v m W S T t i) := fun i =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hs i) (hK i)) hG.le
      have p : G t * (2 * G' t * relPotential ω b m u W I t) ≤
          G t * ((∑ i, v t i / b t i) * G t * relPotential ω b m u W I t) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hP) hG.le
        rw [Fin.sum_univ_three]
        have := mul_nonneg (ha 2) hG.le
        linarith [hs 0, hs 1]
      have k0 := k 0
      have k1 := k 1
      have k2 := k 2
      simp only [excess, Fin.sum_univ_three] at p ⊢
      linarith
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, hC.G_zero, one_pow, one_mul] at key
  linarith

/-! ## B. The deviation of the mean squares -/

include hM h in
theorem hasDerivAt_deviation (t : ℝ) (i : Fin 3) : HasDerivAt (fun t => deviation ω b m u W t i)
    (ω i / b t i * drift ω b v m W S t i) t := by
  have hb := (h.pos t i).ne'
  refine ((((hM.dW t i).const_mul (m / 2 * ω i ^ 2)).div ((h.deriv t i).pow 2)
    (pow_ne_zero 2 hb)).sub_const u).congr_deriv ?_
  simp only [drift, Pi.pow_apply]
  field_simp
  push_cast
  ring

include hM h hm in
/-- What drives the deviation is `2Kᵢ + P`, and nothing else. -/
theorem hasDerivAt_drift (t : ℝ) (i : Fin 3) : HasDerivAt (fun t => drift ω b v m W S t i)
    (ω i / b t i * (2 * relKinetic b v m W S T t i + relPotential ω b m u W I t -
      (∑ j, deviation ω b m u W t j + 2 * deviation ω b m u W t i) * (1 / ∏ j, b t j)) -
        v t i / b t i * drift ω b v m W S t i) t := by
  have hb := (h.pos t i).ne'
  have hB := (h.volume_pos t).ne'
  -- the interaction energy in terms of the deviations
  have hI : I t = relPotential ω b m u W I t + (2 * u - ∑ j, deviation ω b m u W t j) *
      (1 / ∏ j, b t j) := by
    have e : ∀ j, m / 2 * (ω j ^ 2 / (b t j ^ 2 * ∏ k, b t k)) * W t j =
        (deviation ω b m u W t j + u) * (1 / ∏ k, b t k) := fun j => by
      have := (h.pos t j).ne'
      rw [deviation]; field_simp; ring
    rw [relPotential, sum_congr rfl fun j _ => e j, ← sum_mul, sum_add_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hW : ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j) * W t i =
      2 / m * (deviation ω b m u W t i + u) * (1 / ∏ k, b t k) := by
    rw [deviation]; field_simp; ring
  refine ((((hM.dS t i).sub ((hasDerivAt_rate h t i).mul (hM.dW t i))).const_mul (m * ω i)).div
    (h.deriv t i) hb).congr_deriv ?_
  have e2 : (2 * T t i + I t) / m - ((ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j) - (v t i / b t i) ^ 2) * W t i +
      v t i / b t i * (2 * S t i)) = 1 / m * (2 * relKinetic b v m W S T t i +
        relPotential ω b m u W I t - (∑ j, deviation ω b m u W t j +
          2 * deviation ω b m u W t i) * (1 / ∏ j, b t j)) := by
    rw [sub_mul, hW]
    rw [hI, relKinetic]
    generalize relPotential ω b m u W I t = P
    generalize ∑ j, deviation ω b m u W t j = Z
    generalize deviation ω b m u W t i = z
    generalize v t i / b t i = a
    field_simp
    ring
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [e2, drift]
  field_simp

include hM h hm in
/-- **The balance of the energy of the deviations.** -/
theorem hasDerivAt_deviationEnergy (t : ℝ) : HasDerivAt (deviationEnergy ω b v m u W S)
    (∑ i, ω i / b t i * drift ω b v m W S t i *
        (2 * relKinetic b v m W S T t i + relPotential ω b m u W I t) -
      ∑ i, v t i / b t i * drift ω b v m W S t i ^ 2 - (∑ i, v t i / b t i) *
        (((∑ i, deviation ω b m u W t i) ^ 2 + 2 * ∑ i, deviation ω b m u W t i ^ 2) /
          (2 * ∏ j, b t j))) t := by
  have e : deviationEnergy ω b v m u W S = fun t => 1 / 2 * ∑ i, drift ω b v m W S t i ^ 2 +
      ((∑ i, deviation ω b m u W t i) ^ 2 + 2 * ∑ i, deviation ω b m u W t i ^ 2) *
        (1 / 2 * (1 / ∏ j, b t j)) := by
    funext t
    rw [deviationEnergy, div_eq_mul_one_div _ (2 * ∏ j, b t j), one_div_mul_one_div]
  have e' : ((∑ i, deviation ω b m u W t i) ^ 2 + 2 * ∑ i, deviation ω b m u W t i ^ 2) /
      (2 * ∏ j, b t j) = ((∑ i, deviation ω b m u W t i) ^ 2 + 2 * ∑ i, deviation ω b m u W t i ^ 2) *
        (1 / 2 * (1 / ∏ j, b t j)) := by
    rw [div_eq_mul_one_div _ (2 * ∏ j, b t j), one_div_mul_one_div]
  rw [e, e']
  have d1 := HasDerivAt.fun_sum (u := univ) fun i _ => (hM.hasDerivAt_drift h hm t i).pow 2
  have d2 := HasDerivAt.fun_sum (u := univ) fun i _ => hM.hasDerivAt_deviation h t i
  have d3 := HasDerivAt.fun_sum (u := univ) fun i _ => (hM.hasDerivAt_deviation h t i).pow 2
  refine ((d1.const_mul (1 / 2)).add (((d2.pow 2).add (d3.const_mul 2)).mul
    ((hasDerivAt_inv_volume h t).const_mul (1 / 2)))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.add_apply]
  simp only [Fin.sum_univ_three]
  generalize 1 / ∏ j, b t j = β
  push_cast
  ring

/-- A quantity `q ≥ 0` with `q̇ ≤ 2c L' √q` has `√q ≤ √q(0) + cL`. -/
theorem sqrt_le_of_slope {q q' L L' : ℝ → ℝ} {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hq : ContinuousOn q (Icc 0 t)) (hL : ContinuousOn L (Icc 0 t))
    (dq : ∀ s ∈ Ioo 0 t, HasDerivAt q (q' s) s) (dL : ∀ s ∈ Ioo 0 t, HasDerivAt L (L' s) s)
    (h0 : ∀ s ∈ Icc 0 t, 0 ≤ q s) (hL' : ∀ s ∈ Ioo 0 t, 0 ≤ L' s)
    (h : ∀ s ∈ Ioo 0 t, q' s ≤ 2 * c * L' s * √(q s)) : √(q t) ≤ √(q 0) + c * (L t - L 0) := by
  refine le_of_forall_pos_le_add fun e he => ?_
  have hpos : ∀ s ∈ Icc 0 t, 0 < q s + e ^ 2 := fun s hs => by have := h0 s hs; positivity
  have key := le_of_slope (f := fun s => c * L s - √(q s + e ^ 2))
    (f' := fun s => c * L' s - q' s / (2 * √(q s + e ^ 2))) ht
    ((hL.const_mul c).sub (Real.continuous_sqrt.comp_continuousOn (hq.add continuousOn_const)))
    (fun s hs => ((dL s hs).const_mul c).sub (((dq s hs).add_const _).sqrt
      (hpos s (Ioo_subset_Icc_self hs)).ne')) fun s hs => by
        have hs' := Ioo_subset_Icc_self hs
        have h1 := Real.sqrt_pos.2 (hpos s hs')
        have h2 : √(q s) ≤ √(q s + e ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg e])
        rw [sub_nonneg, div_le_iff₀ (by positivity)]
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc (hL' s hs))
        linarith [h s hs]
  have a1 : √(q t) ≤ √(q t + e ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg e])
  have a2 : √(q 0 + e ^ 2) ≤ √(q 0) + e := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 := Real.sq_sqrt (h0 0 ⟨le_rfl, ht⟩)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (q 0)) he.le]
  linarith

/-- Three products against the sums of squares and of values. -/
private theorem cauchy {y f : Fin 3 → ℝ} {F q : ℝ} (hF : 0 ≤ F)
    (hq : ∑ i, y i ^ 2 ≤ 2 * q) (h4 : ∑ i, f i ^ 2 ≤ 4 * F ^ 2) :
    ∑ i, |y i| * f i ≤ 2 * √2 * F * √q := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |y i|) f
  simp only [sq_abs] at h1
  have h2 : √(∑ i, y i ^ 2) ≤ √2 * √q := by
    rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt hq
  have h3 : √(∑ i, f i ^ 2) ≤ 2 * F := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, h4.trans (le_of_eq (by ring))⟩
  calc _ ≤ _ := h1
    _ ≤ √2 * √q * (2 * F) := mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

include h in
theorem deviationEnergy_nonneg (t : ℝ) : 0 ≤ deviationEnergy ω b v m u W S t := by
  have hB := h.volume_pos t
  have h1 : 0 ≤ ∑ i, drift ω b v m W S t i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i, deviation ω b m u W t i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [deviationEnergy]
  positivity

include h in
theorem sum_drift_sq_le (t : ℝ) :
    ∑ i, drift ω b v m W S t i ^ 2 ≤ 2 * deviationEnergy ω b v m u W S t := by
  have hB := h.volume_pos t
  have h2 : 0 ≤ ∑ i, deviation ω b m u W t i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ ((∑ i, deviation ω b m u W t i) ^ 2 + 2 * ∑ i, deviation ω b m u W t i ^ 2) /
    (2 * ∏ j, b t j) := by positivity
  rw [deviationEnergy]
  linarith

include hω h hC in
theorem slope_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ L' t := by
  have h1 := (div_pos (hω 0) (h.pos t 0)).trans_le (hC.rate t ht 0)
  exact (pos_of_mul_pos_left h1 (hC.G_pos t ht.le).le).le

include hM h hω hm hC in
/-- The energy of the deviations stays of the order of `η²`. -/
theorem sqrt_deviationEnergy_le {t : ℝ} (ht : 0 ≤ t) :
    √(G t ^ 2 * deviationEnergy ω b v m u W S t) ≤
      √(deviationEnergy ω b v m u W S 0) + √2 * excess ω b v m u W S T I 0 * L t := by
  have hη : 0 ≤ excess ω b v m u W S T I 0 := add_nonneg
    (sum_nonneg fun i _ => hM.relKinetic_nonneg 0 i) (hM.relPotential_nonneg 0)
  have hQc : Continuous (deviationEnergy ω b v m u W S) := continuous_iff_continuousAt.2 fun t =>
    (hM.hasDerivAt_deviationEnergy h hm t).continuousAt
  have key := sqrt_le_of_slope (q := fun t => G t ^ 2 * deviationEnergy ω b v m u W S t) (L := L)
    (L' := L') (c := √2 * excess ω b v m u W S T I 0) (by positivity) ht
    (((hC.contG.mono (Icc_sub t)).pow 2).mul hQc.continuousOn)
    (hC.contL.mono (Icc_sub t))
    (fun s hs => hasDerivAt_sq_mul (hC.derivG s hs.1) (hM.hasDerivAt_deviationEnergy h hm s))
    (fun s hs => hC.derivL s hs.1)
    (fun s hs => mul_nonneg (sq_nonneg _) (deviationEnergy_nonneg h s))
    (fun s hs => slope_nonneg h hω hC hs.1) fun s hs => ?_
  · simpa [hC.G_zero, hC.L_zero] using key
  have hG := hC.G_pos s hs.1.le
  have hB := h.volume_pos s
  have hL' := slope_nonneg h hω hC hs.1
  have ha : ∀ i, 0 ≤ v s i / b s i := fun i => div_nonneg (h.speed_nonneg hs.1.le i) (h.pos s i).le
  have hslow := hC.slow s hs.1
  have hF := hM.excess_le h hm hs.1.le hC
  have hK := hM.relKinetic_nonneg s
  have hP := hM.relPotential_nonneg s
  have hQ := deviationEnergy_nonneg (m := m) (u := u) (W := W) (S := S) h s
  have hy := sum_drift_sq_le (m := m) (u := u) (W := W) (S := S) h s
  set y := drift ω b v m W S s with hydef
  set K := relKinetic b v m W S T s with hKdef
  set P := relPotential ω b m u W I s with hPdef
  set Q := deviationEnergy ω b v m u W S s with hQdef
  set η := excess ω b v m u W S T I 0 with hηdef
  set F := excess ω b v m u W S T I s with hFdef
  have eF : F = ∑ i, K i + P := rfl
  have hF0 : 0 ≤ F := by rw [eF]; exact add_nonneg (sum_nonneg fun i _ => hK i) hP
  set R := ((∑ i, deviation ω b m u W s i) ^ 2 + 2 * ∑ i, deviation ω b m u W s i ^ 2) /
    (2 * ∏ j, b s j) with hRdef
  have hR : 0 ≤ R := by
    have h2 : 0 ≤ ∑ i, deviation ω b m u W s i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [hRdef]; positivity
  have eQ : Q = 1 / 2 * ∑ i, y i ^ 2 + R := rfl
  -- the drive
  have hdrive : ∑ i, ω i / b s i * y i * (2 * K i + P) ≤ L' s * G s * (2 * √2 * F * √Q) := by
    have h1 : ∑ i, |y i| * (2 * K i + P) ≤ 2 * √2 * F * √Q := by
      refine cauchy hF0 hy ?_
      rw [eF]
      simp only [Fin.sum_univ_three]
      have k0 := hK 0
      have k1 := hK 1
      have k2 := hK 2
      nlinarith [mul_nonneg k0 k1, mul_nonneg k0 k2, mul_nonneg k1 k2, mul_nonneg k0 hP,
        mul_nonneg k1 hP, mul_nonneg k2 hP, sq_nonneg P]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (mul_nonneg hL' hG.le))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h2 : 0 ≤ 2 * K i + P := by linarith [hK i]
    have h3 : 0 ≤ ω i / b s i := (div_pos (hω i) (h.pos s i)).le
    calc ω i / b s i * y i * (2 * K i + P) ≤ ω i / b s i * |y i| * (2 * K i + P) := by
          gcongr; exact le_abs_self _
      _ ≤ L' s * G s * |y i| * (2 * K i + P) := by
          gcongr; exact hC.rate s hs.1 i
      _ = _ := by ring
  -- the growth of `G` is paid for by the expansion
  have hpay : G' s * (2 * Q) ≤ G s * (∑ i, v s i / b s i * y i ^ 2 + (∑ i, v s i / b s i) * R) := by
    have k : ∀ i, G' s * y i ^ 2 ≤ v s i / b s i * G s * y i ^ 2 := fun i =>
      mul_le_mul_of_nonneg_right (hslow i) (sq_nonneg _)
    have p : 2 * G' s * R ≤ (∑ i, v s i / b s i) * G s * R := by
      refine mul_le_mul_of_nonneg_right ?_ hR
      rw [Fin.sum_univ_three]
      have := mul_nonneg (ha 2) hG.le
      linarith [hslow 0, hslow 1]
    rw [eQ]
    simp only [Fin.sum_univ_three] at p ⊢
    linarith [k 0, k 1, k 2]
  have hsq : √(G s ^ 2 * Q) = G s * √Q := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hG.le]
  rw [hsq]
  have a1 := mul_le_mul_of_nonneg_left hpay hG.le
  have a2 := mul_le_mul_of_nonneg_left hdrive (sq_nonneg (G s))
  have a3 : L' s * (2 * √2 * (G s * √Q)) * (G s ^ 2 * F) ≤ L' s * (2 * √2 * (G s * √Q)) * η :=
    mul_le_mul_of_nonneg_left hF (by positivity)
  calc _ = G s * (G' s * (2 * Q)) - G s * (G s * (∑ i, v s i / b s i * y i ^ 2 +
          (∑ i, v s i / b s i) * R)) + G s ^ 2 * ∑ i, ω i / b s i * y i * (2 * K i + P) := by
        ring
    _ ≤ G s ^ 2 * (L' s * G s * (2 * √2 * F * √Q)) := by linarith
    _ = L' s * (2 * √2 * (G s * √Q)) * (G s ^ 2 * F) := by ring
    _ ≤ _ := a3
    _ = _ := by ring

include hM h hω hm hC in
/-- The slope of the deviation. -/
theorem abs_slope_le {s : ℝ} (hs : 0 < s) (i : Fin 3) :
    |ω i / b s i * drift ω b v m W S s i| ≤ √2 * √(deviationEnergy ω b v m u W S 0) * L' s +
      excess ω b v m u W S T I 0 * (2 * L s * L' s) := by
  have hG := hC.G_pos s hs.le
  have hL' := slope_nonneg h hω hC hs
  have h1 := hM.sqrt_deviationEnergy_le h hω hm hC hs.le
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hG.le] at h1
  have h3 : |drift ω b v m W S s i| ≤ √2 * √(deviationEnergy ω b v m u W S s) := by
    rw [← Real.sqrt_mul zero_le_two]
    refine Real.abs_le_sqrt ((single_le_sum (f := fun i => drift ω b v m W S s i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans ?_)
    exact sum_drift_sq_le h s
  have hr : 0 < ω i / b s i := div_pos (hω i) (h.pos s i)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hrate := hC.rate s hs i
  rw [abs_mul, abs_of_pos hr]
  generalize √(deviationEnergy ω b v m u W S s) = q at h1 h3
  generalize √(deviationEnergy ω b v m u W S 0) = A at h1 ⊢
  generalize excess ω b v m u W S T I 0 = η at h1 ⊢
  calc _ ≤ L' s * G s * (√2 * q) := mul_le_mul hrate h3 (abs_nonneg _) (mul_nonneg hL' hG.le)
    _ = L' s * √2 * (G s * q) := by ring
    _ ≤ L' s * √2 * (A + √2 * η * L s) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = √2 * A * L' s + √2 ^ 2 * η * L s * L' s := by ring
    _ = _ := by rw [h2]; ring

/-- A function changes by no more than one with a larger slope. -/
private theorem abs_sub_le_of_slope {z z' U U' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hz : ∀ s, HasDerivAt z (z' s) s) (hU : ContinuousOn U (Icc 0 t))
    (dU : ∀ s ∈ Ioo 0 t, HasDerivAt U (U' s) s) (hb : ∀ s ∈ Ioo 0 t, |z' s| ≤ U' s) :
    |z t - z 0| ≤ U t - U 0 := by
  have hzc : ContinuousOn z (Icc 0 t) := fun s _ => (hz s).continuousAt.continuousWithinAt
  have k1 := le_of_slope (f := fun s => U s - z s) (f' := fun s => U' s - z' s) ht (hU.sub hzc)
    (fun s hs => (dU s hs).sub (hz s)) fun s hs => by linarith [le_abs_self (z' s), hb s hs]
  have k2 := le_of_slope (f := fun s => U s + z s) (f' := fun s => U' s + z' s) ht (hU.add hzc)
    (fun s hs => (dU s hs).add (hz s)) fun s hs => by linarith [neg_abs_le (z' s), hb s hs]
  rw [abs_le]
  constructor <;> linarith

private theorem slope_quad {L : ℝ → ℝ} {L' s : ℝ} (α η : ℝ) (h : HasDerivAt L L' s) :
    HasDerivAt (fun s => α * L s + η * L s ^ 2) (α * L' + η * (2 * L s * L')) s := by
  refine ((h.const_mul α).add ((h.fun_pow 2).const_mul η)).congr_deriv ?_
  push_cast
  ring

include hM h hω hm hC in
/-- **The mean squares follow the scaling solution at all times.** The deviation changes by at most
`√(2Q₀) L + η L²`, with `Q₀` the energy of the deviations at the start. -/
theorem deviation_sub_le {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    |deviation ω b m u W t i - deviation ω b m u W 0 i| ≤
      √2 * √(deviationEnergy ω b v m u W S 0) * L t + excess ω b v m u W S T I 0 * L t ^ 2 := by
  have key := abs_sub_le_of_slope (z := fun s => deviation ω b m u W s i)
    (z' := fun s => ω i / b s i * drift ω b v m W S s i)
    (U := fun s => √2 * √(deviationEnergy ω b v m u W S 0) * L s +
      excess ω b v m u W S T I 0 * L s ^ 2)
    (U' := fun s => √2 * √(deviationEnergy ω b v m u W S 0) * L' s +
      excess ω b v m u W S T I 0 * (2 * L s * L' s)) ht
    (fun s => hM.hasDerivAt_deviation h s i)
    (((hC.contL.mono (Icc_sub t)).const_mul _).add (((hC.contL.mono (Icc_sub t)).pow 2).const_mul _))
    (fun s hs => slope_quad _ _ (hC.derivL s hs.1)) fun s hs => hM.abs_slope_le h hω hm hC hs.1 i
  simp only [hC.L_zero, mul_zero, zero_pow two_ne_zero, add_zero, sub_zero] at key
  exact key

/-! ## C. A cloud that starts from rest in the trap -/

/-- The cloud at the start is a ground state in the trap: no current, and the forces along each axis
are in balance, `2Tᵢ + I = mωᵢ² Wᵢ`. -/
structure InBalance (ω : Fin 3 → ℝ) (m : ℝ) (W S T : ℝ → Fin 3 → ℝ) (I : ℝ → ℝ) : Prop where
  rest : ∀ i, S 0 i = 0
  virial : ∀ i, 2 * T 0 i + I 0 = m * ω i ^ 2 * W 0 i

variable (hB : InBalance ω m W S T I)

include hM h hB in
/-- For a ground state the deviations are of the order of `η`, not of its root. -/
theorem initial (i : Fin 3) :
    |deviation ω b m u W 0 i| ≤ 4 / 5 * excess ω b v m u W S T I 0 ∧
      deviationEnergy ω b v m u W S 0 ≤ 4 / 5 * excess ω b v m u W S T I 0 ^ 2 := by
  have hK := hM.relKinetic_nonneg 0
  have hP := hM.relPotential_nonneg 0
  have eK : ∀ i, relKinetic b v m W S T 0 i = T 0 i := fun i => by simp [relKinetic, h.rest]
  have ez : ∀ i, deviation ω b m u W 0 i = m / 2 * ω i ^ 2 * W 0 i - u := fun i => by
    simp [deviation, h.one]
  have ey : ∀ i, drift ω b v m W S 0 i = 0 := fun i => by simp [drift, h.rest, hB.rest]
  have eP : relPotential ω b m u W I 0 = ∑ i, m / 2 * ω i ^ 2 * W 0 i + I 0 - 5 * u := by
    simp [relPotential, h.one]
  have eF : excess ω b v m u W S T I 0 = ∑ i, T 0 i + relPotential ω b m u W I 0 := by
    simp only [excess, eK]
  have eQ : deviationEnergy ω b v m u W S 0 =
      ((∑ i, deviation ω b m u W 0 i) ^ 2 + 2 * ∑ i, deviation ω b m u W 0 i ^ 2) / 2 := by
    simp [deviationEnergy, ey, h.one]
  simp only [eK] at hK
  have v0 := hB.virial 0
  have v1 := hB.virial 1
  have v2 := hB.virial 2
  have k0 := hK 0
  have k1 := hK 1
  have k2 := hK 2
  rw [eQ, eF]
  generalize relPotential ω b m u W I 0 = P at hP eP ⊢
  simp only [Fin.sum_univ_three] at eP ⊢
  -- each deviation in terms of the energies
  have z0 : deviation ω b m u W 0 0 = T 0 0 - (T 0 0 + T 0 1 + T 0 2) / 5 + P / 5 := by
    rw [ez]; linarith
  have z1 : deviation ω b m u W 0 1 = T 0 1 - (T 0 0 + T 0 1 + T 0 2) / 5 + P / 5 := by
    rw [ez]; linarith
  have z2 : deviation ω b m u W 0 2 = T 0 2 - (T 0 0 + T 0 1 + T 0 2) / 5 + P / 5 := by
    rw [ez]; linarith
  constructor
  · rw [abs_le]
    fin_cases i
    · change _ ≤ deviation ω b m u W 0 0 ∧ deviation ω b m u W 0 0 ≤ _
      rw [z0]; constructor <;> linarith
    · change _ ≤ deviation ω b m u W 0 1 ∧ deviation ω b m u W 0 1 ≤ _
      rw [z1]; constructor <;> linarith
    · change _ ≤ deviation ω b m u W 0 2 ∧ deviation ω b m u W 0 2 ≤ _
      rw [z2]; constructor <;> linarith
  · rw [z0, z1, z2]
    nlinarith [mul_nonneg k0 k1, mul_nonneg k0 k2, mul_nonneg k1 k2, mul_nonneg k0 hP,
      mul_nonneg k1 hP, mul_nonneg k2 hP, sq_nonneg P]

include hM h hω hm hC hB in
/-- **The mean squares of a released ground state**, at all times and along every axis:
`|zᵢ| ≤ (2 + √5 L)²/5 · η`. -/
theorem deviation_le {t : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L t) (i : Fin 3) :
    |deviation ω b m u W t i| ≤ (2 + √5 * L t) ^ 2 / 5 * excess ω b v m u W S T I 0 := by
  have hη : 0 ≤ excess ω b v m u W S T I 0 := add_nonneg
    (sum_nonneg fun i _ => hM.relKinetic_nonneg 0 i) (hM.relPotential_nonneg 0)
  obtain ⟨i1, i2⟩ := hM.initial h hB i
  have h1 := hM.deviation_sub_le h hω hm hC ht i
  set η := excess ω b v m u W S T I 0
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : 0 ≤ √5 := Real.sqrt_nonneg _
  have h3 : √2 * √(deviationEnergy ω b v m u W S 0) ≤ 4 / 5 * √5 * η := by
    rw [← Real.sqrt_mul zero_le_two]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, h5]
    nlinarith [sq_nonneg η]
  have h4 : |deviation ω b m u W t i| ≤ |deviation ω b m u W t i - deviation ω b m u W 0 i| +
      |deviation ω b m u W 0 i| := by
    simpa using abs_add_le (deviation ω b m u W t i - deviation ω b m u W 0 i)
      (deviation ω b m u W 0 i)
  have h6 := mul_le_mul_of_nonneg_right h3 hL
  calc _ ≤ 4 / 5 * √5 * η * L t + η * L t ^ 2 + 4 / 5 * η := by linarith
    _ = (4 + 4 * √5 * L t + 5 * L t ^ 2) / 5 * η := by ring
    _ = (4 + 4 * √5 * L t + √5 ^ 2 * L t ^ 2) / 5 * η := by rw [h5]
    _ = _ := by ring

end Moments

end PhyslibColdAtoms.TimeOfFlight
