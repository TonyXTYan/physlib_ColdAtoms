/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.DepletedDensity

/-!
# Energy of a uniform condensate beyond the mean field

## Overview

Each pair of momenta `±k` lowers the energy of a condensate by `ε + gn - E` (`pair_energy_ge`). The sum
of these terms grows without bound with the number of momenta, because a contact interaction with a fixed
strength `g₀` has a scattering length that depends on the momenta that are kept. To second order

  `g₀ = g + (g²/Ω) ∑_{k ≠ 0} 1/(2ε)`, `g = 4πħ²a/m`,

and in terms of `g` the sum is `½ ∑_{k ≠ 0} (E - ε - gn + (gn)²/(2ε))`, which is finite. In a large box
it gives

  `energy/volume = (gn²/2)(1 + (128/15√π) √(na³))`,

the result of Lee, Huang and Yang.

## Key results

* `energy_renormalised` : the sum over pairs in terms of `g`, for finitely many momenta.
* `tendsto_boxCorrection` : the correction per volume in a large box is `8κ³gn/(15π²)`.
* `correctionDensity_eq` : that is `(gn²/2) (128/15√π) √(na³)`.

## What is assumed

The Hamiltonian of second order, and **the relation between `g₀` and `g`**: it is the second Born
approximation for two atoms with a contact interaction, put in by hand here. In the sum over pairs `g₀` is
replaced by `g`, which changes only terms of higher order.
-/

namespace PhyslibColdAtoms.Depletion

open Finset PairHamiltonian Bogoliubov BoxSum Filter Topology MeasureTheory Set Constants

/-! ## A. The sum over pairs, in terms of the true coupling -/

/-- `E - ε - gn + (gn)²/(2ε)`, twice the correction to the energy from the momentum `k`. -/
noncomputable def pairCorrection (m G k : ℝ) : ℝ :=
  energy m G k - (kinetic m k + G) + G ^ 2 / (2 * kinetic m k)

/-- **The growing part of the sum belongs to the coupling.** With the bare strength
`g₀ = g + (g²/Ω) ∑_{k ≠ 0} 1/(2ε)`, the energy `g₀n²Ω/2 + ∑_{±k} (E - ε - gn)` is
`gn²Ω/2 + ½ ∑_{k ≠ 0} (E - ε - gn + (gn)²/(2ε))`. -/
theorem energy_renormalised {d : ℕ} {A : Type*} [AddCommGroup A] {P : Momenta A d} {k : Fin d → ℝ}
    (hk : IsWaveNumber P k) {s : Finset (Fin d)} (hs : IsHalf P s) (m g n : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    (g + g ^ 2 / Ω * ∑ i ∈ univ.erase P.zero, 1 / (2 * kinetic m (k i))) * n ^ 2 * Ω / 2 +
        ∑ i ∈ s, (energy m (g * n) (k i) - (kinetic m (k i) + g * n)) =
      g * n ^ 2 * Ω / 2 + (∑ i ∈ univ.erase P.zero, pairCorrection m (g * n) (k i)) / 2 := by
  have h1 : ∀ F : ℝ → ℝ, ∑ i ∈ univ.erase P.zero, F (k i) = 2 * ∑ i ∈ s, F (k i) := fun F => by
    have h3 : (univ.erase P.zero).filter (· ∈ s) = s := by
      ext i
      simp only [mem_filter, mem_erase, Finset.mem_univ, and_true, and_iff_right_iff_imp]
      exact fun hi h => hs.1 (h ▸ hi)
    have h2 : ∑ i ∈ (univ.erase P.zero).filter (· ∉ s), F (k i) = ∑ i ∈ s, F (k i) := by
      refine sum_bij' (fun i _ => P.neg i) (fun i _ => P.neg i) (fun i hi => ?_) (fun i hi => ?_)
        (fun i _ => Momenta.neg_neg i) (fun i _ => Momenta.neg_neg i) fun i _ => by rw [hk.neg]
      · simp only [mem_filter, mem_erase, Finset.mem_univ, and_true] at hi
        by_contra h
        exact hi.2 ((hs.2 i hi.1).2 h)
      · have hi0 : i ≠ P.zero := fun h => hs.1 (h ▸ hi)
        simp only [mem_filter, mem_erase, Finset.mem_univ, and_true]
        exact ⟨neg_ne_zero hi0, (hs.2 i hi0).1 hi⟩
    rw [← sum_filter_add_sum_filter_not _ (· ∈ s), h2, h3]; ring
  rw [h1 fun κ => 1 / (2 * kinetic m κ), h1 fun κ => pairCorrection m (g * n) κ]
  have h2 : ∑ i ∈ s, pairCorrection m (g * n) (k i) =
      ∑ i ∈ s, (energy m (g * n) (k i) - (kinetic m (k i) + g * n)) +
        (g * n) ^ 2 * ∑ i ∈ s, 1 / (2 * kinetic m (k i)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [pairCorrection]; ring
  rw [h2]
  field_simp
  ring

/-! ## B. The correction in the variable `q = k/κ` -/

/-- `1/q² - t²/4` with `t = √(q² + 4) - q`. -/
noncomputable def shapeE (q : ℝ) : ℝ := 1 / q ^ 2 - (root q - q) ^ 2 / 4

/-- A form in which every term is positive and falls with `q`. -/
theorem shapeE_eq {q : ℝ} (hq : 0 < q) :
    shapeE q = 4 / (q ^ 2 * (q + root q) ^ 2) + 8 / (q * (q + root q) ^ 3) := by
  have h1 := root_pos q
  have h3 : root q - q = 4 / (q + root q) := by
    rw [eq_div_iff (by positivity)]; linear_combination root_sq q
  have h4 : (q + root q) ^ 2 = 4 + 2 * q * (q + root q) := by linear_combination root_sq q
  rw [shapeE, h3]
  generalize hw : q + root q = w at h4
  have hw0 : 0 < w := by rw [← hw]; positivity
  field_simp
  linear_combination (w + 2 * q) * h4

theorem shapeE_nonneg {q : ℝ} (hq : 0 < q) : 0 ≤ shapeE q := by
  have := root_pos q
  rw [shapeE_eq hq]; positivity

theorem shapeE_antitone : AntitoneOn shapeE (Ioi 0) := fun p (hp : 0 < p) q (hq : 0 < q) h => by
  have h1 := root_pos p
  have h0 := root_pos q
  have h2 := root_mono hp h
  rw [shapeE_eq hp, shapeE_eq hq]
  gcongr

theorem continuousOn_shapeE : ContinuousOn shapeE (Ioi 0) := by
  refine ContinuousOn.sub ?_ ?_
  · exact continuousOn_const.div (continuous_id.pow 2).continuousOn fun q (hq : 0 < q) => (pow_pos hq 2).ne'
  · exact (((continuous_root.sub continuous_id).pow 2).div_const 4).continuousOn

/-- `-(t + t³/24 - t⁵/160)`. -/
noncomputable def primitiveE (q : ℝ) : ℝ :=
  -((root q - q) + (root q - q) ^ 3 / 24 - (root q - q) ^ 5 / 160)

theorem hasDerivAt_primitiveE (q : ℝ) :
    HasDerivAt primitiveE ((root q - q) ^ 2 / 2 - (root q - q) ^ 4 / 16) q := by
  have h1 := root_pos q
  have h2 := root_sq q
  have ht := (hasDerivAt_root q).sub (hasDerivAt_id q)
  refine ((ht.add ((ht.pow 3).div_const 24)).sub ((ht.pow 5).div_const 160)).neg.congr_deriv ?_
  simp only [Pi.sub_apply, id]
  have h3 : q / root q - 1 = -(root q - q) / root q := by field_simp; ring
  rw [h3]
  have h4 : root q * (2 * (root q - q)) = (root q - q) ^ 2 + 4 := by linear_combination h2
  generalize root q - q = t at h4
  generalize root q = r at h1 h4
  have ht0 : t ≠ 0 := by
    rintro rfl; norm_num at h4
  have hr : r = (t ^ 2 + 4) / (2 * t) := by field_simp; linear_combination h4
  rw [hr]
  field_simp
  ring

theorem tendsto_primitiveE : Tendsto primitiveE atTop (𝓝 0) := by
  have h := ((tendsto_root_sub.add ((tendsto_root_sub.pow 3).div_const 24)).sub
    ((tendsto_root_sub.pow 5).div_const 160)).neg
  unfold primitiveE
  simpa using h

theorem root_zero : root 0 = 2 := by
  rw [root, show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]

theorem sq_mul_shapeE {q : ℝ} (hq : 0 < q) :
    q ^ 2 * shapeE q = (root q - q) ^ 2 / 2 - (root q - q) ^ 4 / 16 := by
  have h4 : 2 * q * (root q - q) = 4 - (root q - q) ^ 2 := by linear_combination root_sq q
  have h5 : (2 * q * (root q - q)) ^ 2 = (4 - (root q - q) ^ 2) ^ 2 := by rw [h4]
  rw [shapeE]
  generalize root q - q = t at h5
  field_simp
  linear_combination (-8 : ℝ) * h5

theorem primitiveE_deriv_nonneg {q : ℝ} (hq : q ∈ Ioi (0 : ℝ)) :
    0 ≤ (root q - q) ^ 2 / 2 - (root q - q) ^ 4 / 16 := by
  rw [← sq_mul_shapeE hq]
  exact mul_nonneg (sq_nonneg _) (shapeE_nonneg hq)

theorem integrableOn_sq_mul_shapeE : IntegrableOn (fun q => q ^ 2 * shapeE q) (Ioi 0) :=
  (integrableOn_Ioi_deriv_of_nonneg' (fun q _ => hasDerivAt_primitiveE q)
    (fun _ hq => primitiveE_deriv_nonneg hq) tendsto_primitiveE).congr_fun
      (fun _ hq => (sq_mul_shapeE hq).symm) measurableSet_Ioi

/-- `∫₀^∞ q² (1/q² - t²/4) dq = 32/15`. -/
theorem integral_sq_mul_shapeE : ∫ q in Ioi (0 : ℝ), q ^ 2 * shapeE q = 32 / 15 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun q hq => sq_mul_shapeE hq,
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun q _ => hasDerivAt_primitiveE q)
      (fun _ hq => primitiveE_deriv_nonneg hq) tendsto_primitiveE, primitiveE, root_zero]
  norm_num

/-! ## C. A large box -/

variable {m G : ℝ}

theorem pairCorrection_eq (hm : 0 < m) (hG : 0 < G) {k : ℝ} (hk : 0 < k) :
    pairCorrection m G k = G * shapeE (k / kappa m G) := by
  have hκ := kappa_pos hm hG
  obtain ⟨q, rfl⟩ : ∃ q, k = kappa m G * q := ⟨k / kappa m G, by field_simp⟩
  have hq : 0 < q := pos_of_mul_pos_right hk hκ.le
  rw [mul_div_cancel_left₀ _ hκ.ne', pairCorrection, energy_kappa hm hG hq, kinetic_kappa hm hG, shapeE]
  field_simp
  linear_combination 2 * q ^ 2 * root_sq q

theorem pairCorrection_nonneg (hm : 0 < m) (hG : 0 < G) {k : ℝ} (hk : 0 < k) : 0 ≤ pairCorrection m G k := by
  rw [pairCorrection_eq hm hG hk]
  exact mul_nonneg hG.le (shapeE_nonneg (div_pos hk (kappa_pos hm hG)))

theorem pairCorrection_antitone (hm : 0 < m) (hG : 0 < G) : AntitoneOn (pairCorrection m G) (Ioi 0) :=
  fun p (hp : 0 < p) q (hq : 0 < q) h => by
    have hκ := kappa_pos hm hG
    rw [pairCorrection_eq hm hG hp, pairCorrection_eq hm hG hq]
    exact mul_le_mul_of_nonneg_left (shapeE_antitone (div_pos hp hκ) (div_pos hq hκ)
      (div_le_div_of_nonneg_right h hκ.le)) hG.le

theorem pairCorrection_continuousOn (hm : 0 < m) (hG : 0 < G) :
    ContinuousOn (pairCorrection m G) (Ioi 0) := by
  have hκ := kappa_pos hm hG
  have h1 : Continuous fun k : ℝ => k / kappa m G := continuous_id.div_const _
  have h2 : MapsTo (fun k : ℝ => k / kappa m G) (Ioi 0) (Ioi 0) := fun k (hk : 0 < k) => div_pos hk hκ
  exact (continuousOn_const.mul (continuousOn_shapeE.comp h1.continuousOn h2)).congr
    fun k hk => pairCorrection_eq hm hG hk

theorem integral_sq_mul_pairCorrection (hm : 0 < m) (hG : 0 < G) :
    IntegrableOn (fun k => k ^ 2 * pairCorrection m G k) (Ioi 0) ∧
      ∫ k in Ioi (0 : ℝ), k ^ 2 * pairCorrection m G k = 32 / 15 * G * kappa m G ^ 3 := by
  have hκ := kappa_pos hm hG
  have e : ∀ k ∈ Ioi (0 : ℝ), k ^ 2 * pairCorrection m G k =
      G * kappa m G ^ 2 * (((kappa m G)⁻¹ * k) ^ 2 * shapeE ((kappa m G)⁻¹ * k)) := fun k hk => by
    rw [pairCorrection_eq hm hG hk, inv_mul_eq_div]; field_simp
  constructor
  · refine IntegrableOn.congr_fun ?_ (fun k hk => (e k hk).symm) measurableSet_Ioi
    refine Integrable.const_mul ?_ _
    have h := (integrableOn_Ioi_comp_mul_left_iff (fun q => q ^ 2 * shapeE q) 0 (inv_pos.2 hκ)).2
    rw [mul_zero] at h
    exact h integrableOn_sq_mul_shapeE
  · rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_comp_mul_left_Ioi (fun q => q ^ 2 * shapeE q) 0 (inv_pos.2 hκ), mul_zero,
      integral_sq_mul_shapeE, inv_inv, smul_eq_mul]
    ring

/-- The correction to the energy per volume, summed over all momenta `k ≠ 0` of a cube with sides `ℓ`. -/
noncomputable def boxCorrection (m G ℓ : ℝ) : ℝ :=
  (∑' n : Fin 3 → ℤ, term (pairCorrection m G) (2 * Real.pi / ℓ) n) / 2 / ℓ ^ 3

/-- `8κ³gn/(15π²)`. -/
noncomputable def correctionDensity (m G : ℝ) : ℝ := 8 * kappa m G ^ 3 * G / (15 * Real.pi ^ 2)

/-- **The energy beyond the mean field**, per volume, in a large box. The sum is over all momenta, with
no cut-off. -/
theorem tendsto_boxCorrection (hm : 0 < m) (hG : 0 < G) :
    (∀ ℓ, 0 < ℓ → Summable (term (pairCorrection m G) (2 * Real.pi / ℓ) : (Fin 3 → ℤ) → ℝ)) ∧
      Tendsto (boxCorrection m G) atTop (𝓝 (correctionDensity m G)) := by
  have h0 : ∀ k, 0 < k → 0 ≤ pairCorrection m G k := fun k hk => pairCorrection_nonneg hm hG hk
  have hi : Integrable fun x : EuclideanSpace ℝ (Fin 3) => pairCorrection m G ‖x‖ := by
    rw [integrable_fun_norm_addHaar volume (f := pairCorrection m G)]
    simpa using (integral_sq_mul_pairCorrection hm hG).1
  refine ⟨fun ℓ hℓ => summable_box h0 (pairCorrection_antitone hm hG) hi (div_pos Real.two_pi_pos hℓ), ?_⟩
  have hh : Tendsto (fun ℓ : ℝ => 2 * Real.pi / ℓ) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    exact div_pos Real.two_pi_pos hℓ
  have h := ((tendsto_box (ι := Fin 3) h0 (pairCorrection_antitone hm hG)
    (pairCorrection_continuousOn hm hG) hi).comp hh).const_mul ((2 * Real.pi) ^ 3 * 2)⁻¹
  rw [Scattering.integral_radial (pairCorrection m G), (integral_sq_mul_pairCorrection hm hG).2] at h
  have e : ((2 * Real.pi) ^ 3 * 2)⁻¹ * (4 * Real.pi * (32 / 15 * G * kappa m G ^ 3)) =
      correctionDensity m G := by
    rw [correctionDensity]; field_simp; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
  simp only [Function.comp, Fintype.card_fin, boxCorrection]
  field_simp

/-- **Lee, Huang and Yang**: with `g = 4πħ²a/m` the correction is `(128/15√π) √(na³)` times the
mean-field energy `gn²/2`. -/
theorem correctionDensity_eq (hm : 0 < m) {n a : ℝ} (hn : 0 < n) (ha : 0 < a) :
    let g := 4 * Real.pi * ℏ ^ 2 * a / m
    correctionDensity m (g * n) = g * n ^ 2 / 2 * (128 / (15 * √Real.pi) * √(n * a ^ 3)) := by
  intro g
  have hπ := Real.pi_pos
  have h1 : kappa m (g * n) ^ 3 = 3 * Real.pi ^ 2 * (n * gasFraction n a) := by
    have h := depletedDensity_eq hm hn ha
    rw [depletedDensity, div_eq_iff (by positivity)] at h
    rw [show g = 4 * Real.pi * ℏ ^ 2 * a / m from rfl, h]; ring
  rw [correctionDensity, h1, gasFraction]
  field_simp
  ring

end PhyslibColdAtoms.Depletion
