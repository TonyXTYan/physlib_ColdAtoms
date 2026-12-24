/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PhyslibColdAtoms.Condensate.BoxSum
import PhyslibColdAtoms.Condensate.PairedState
import PhyslibColdAtoms.Scattering.Coupling

/-!
# Quantum depletion: density, fraction and momentum tail

## Overview

`Depletion` finds `v²` atoms with momentum `k` in a condensate at zero temperature. Here the wave number
is measured in units of `κ = √(m gn)/ħ`, `q = k/κ`. With `t = √(q² + 4) - q`,

  `v² = t²/(4q√(q² + 4))`, and `q²v²` is the derivative of `t³/24 - t/2`,

so `∫₀^∞ q²v² dq = 2/3`. The number of atoms outside the condensate per volume is therefore
`κ³/3π²`, which is `(8/3√π) √(na³)` times the density when `g = 4πħ²a/m`.

## Key results

* `vAmp_sq_eq` : `v²` in the variable `q`.
* `vAmp_sq_le`, `vAmp_sq_ge`, `tendsto_tail` : **the tail `v² → (κ/k)⁴`**, with error bounds that hold at
  every `k`.
* `tendsto_small` : `k v² → κ/2` for small `k`.
* `depletion_of_modes` : the sum over the momenta of a box, from the ground state of the Hamiltonian.
* `exists_state_depletion` : a state with these properties, for every finite set of momenta.
* `tendsto_partialDepletion`, `tendsto_boxDepletion` : first all momenta, then a large box: the density
  of atoms outside the condensate tends to `(m gn)^{3/2}/(3π²ħ³)`.
* `depletedDensity_eq`, `depletedFraction_le`, `le_depletedFraction`, `tendsto_depletedFraction` :
  **the depleted fraction `(8/3√π) √(na³)`**.

## What is assumed

The Hamiltonian of second order (`PairHamiltonian`), so the result is the first term for small `na³`. The
coupling `4πħ²a/m` is proved for two atoms in `Scattering`; that it may be used for the gas is a
hypothesis. In the Hamiltonian `n` is the density of the condensate; section D goes over to the density of
all atoms.
-/

namespace PhyslibColdAtoms.Depletion

open Finset PairHamiltonian Bogoliubov BoxSum Filter Topology MeasureTheory Set Constants

/-! ## A. The distribution in the variable `q = k/κ` -/

/-- `√(q² + 4)`. -/
noncomputable def root (q : ℝ) : ℝ := √(q ^ 2 + 4)

theorem root_sq (q : ℝ) : root q ^ 2 = q ^ 2 + 4 := Real.sq_sqrt (by positivity)

theorem root_pos (q : ℝ) : 0 < root q := Real.sqrt_pos.2 (by positivity)

theorem lt_root (q : ℝ) : q < root q :=
  (le_abs_self q).trans_lt (abs_lt_of_sq_lt_sq (by rw [root_sq]; linarith) (root_pos q).le)

/-- `n(q) = t²/(4q√(q² + 4))`, `t = √(q² + 4) - q`. -/
noncomputable def shape (q : ℝ) : ℝ := (root q - q) ^ 2 / (4 * q * root q)

theorem shape_nonneg {q : ℝ} (hq : 0 < q) : 0 ≤ shape q := by
  have := root_pos q
  rw [shape]; positivity

/-- `n(q) = 4/(q s (q + s)²)`, `s = √(q² + 4)`: every factor below the line grows with `q`. -/
theorem shape_eq {q : ℝ} (hq : 0 < q) : shape q = 4 / (q * root q * (q + root q) ^ 2) := by
  have h1 := root_pos q
  have h2 := root_sq q
  have h3 : (root q - q) * (q + root q) = 4 := by linear_combination h2
  rw [shape, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination q * root q * ((root q - q) * (q + root q) + 4) * h3

theorem root_mono {p q : ℝ} (hp : 0 < p) (h : p ≤ q) : root p ≤ root q :=
  Real.sqrt_le_sqrt (by gcongr)

theorem shape_antitone : AntitoneOn shape (Ioi 0) := fun p (hp : 0 < p) q (hq : 0 < q) h => by
  have h1 := root_pos p
  have h0 := root_pos q
  have h2 := root_mono hp h
  rw [shape_eq hp, shape_eq hq]
  gcongr

theorem continuous_root : Continuous root := by unfold root; fun_prop

theorem continuousOn_shape : ContinuousOn shape (Ioi 0) := by
  refine ContinuousOn.div ?_ ?_ fun q (hq : 0 < q) => ?_
  · exact ((continuous_root.sub continuous_id).pow 2).continuousOn
  · exact ((continuous_const.mul continuous_id).mul continuous_root).continuousOn
  · exact (mul_pos (mul_pos four_pos hq) (root_pos q)).ne'

/-- `n(q) ≤ 1/q⁴`. -/
theorem shape_le {q : ℝ} (hq : 0 < q) : shape q ≤ 1 / q ^ 4 := by
  have h0 := root_pos q
  have h1 := (lt_root q).le
  have h2 : q * q * (q + q) ^ 2 ≤ q * root q * (q + root q) ^ 2 := by gcongr
  rw [shape_eq hq, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show q * q * (q + q) ^ 2 = 4 * q ^ 4 by ring]

/-- `1/q⁴ - 4/q⁶ ≤ n(q)`. -/
theorem shape_ge {q : ℝ} (hq : 0 < q) : 1 / q ^ 4 - 4 / q ^ 6 ≤ shape q := by
  have h0 := root_pos q
  have h1 : root q ≤ q + 2 / q := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [root_sq]
    have : (q + 2 / q) ^ 2 = q ^ 2 + 4 + 4 / q ^ 2 := by field_simp; ring
    rw [this]; have : 0 ≤ 4 / q ^ 2 := by positivity
    linarith
  rw [shape_eq hq]
  have h2 : q * root q * (q + root q) ^ 2 ≤ q * (q + 2 / q) * (q + (q + 2 / q)) ^ 2 := by gcongr
  refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num) (by positivity) h2)
  have e : q * (q + 2 / q) * (q + (q + 2 / q)) ^ 2 = 4 * (q ^ 2 + 2) * (q ^ 2 + 1) ^ 2 / q ^ 2 := by
    field_simp; ring
  rw [e, show 1 / q ^ 4 - 4 / q ^ 6 = (q ^ 2 - 4) / q ^ 6 by field_simp,
    div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hy : 0 < q ^ 2 := by positivity
  nlinarith [mul_pos hy hy, mul_pos (mul_pos hy hy) hy]

/-! ### The integral -/

/-- `t³/24 - t/2`. -/
noncomputable def primitive (q : ℝ) : ℝ := (root q - q) ^ 3 / 24 - (root q - q) / 2

theorem hasDerivAt_root (q : ℝ) : HasDerivAt root (q / root q) q := by
  have h : HasDerivAt (fun q : ℝ => q ^ 2 + 4) (2 * q) q := by
    simpa using (hasDerivAt_pow 2 q).add_const 4
  refine (h.sqrt (by positivity)).congr_deriv ?_
  rw [root]; field_simp

theorem hasDerivAt_primitive (q : ℝ) :
    HasDerivAt primitive (q * (root q - q) ^ 2 / (4 * root q)) q := by
  have h1 := root_pos q
  have h2 := root_sq q
  have ht := (hasDerivAt_root q).sub (hasDerivAt_id q)
  refine (((ht.pow 3).div_const 24).sub (ht.div_const 2)).congr_deriv ?_
  simp only [Pi.sub_apply, id]
  field_simp
  linear_combination (-24 : ℝ) * (root q - q) * h2

theorem tendsto_root_sub : Tendsto (fun q => root q - q) atTop (𝓝 0) := by
  have h : Tendsto (fun q : ℝ => 4 / q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun q => (sub_pos.2 (lt_root q)).le) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have h1 := lt_root q
  have h2 := root_sq q
  rw [le_div_iff₀ hq]
  nlinarith

theorem tendsto_primitive : Tendsto primitive atTop (𝓝 0) := by
  have h := ((tendsto_root_sub.pow 3).div_const 24).sub (tendsto_root_sub.div_const 2)
  unfold primitive
  simpa using h

theorem primitive_zero : primitive 0 = -(2 / 3) := by
  have : root 0 = 2 := by
    rw [root, show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  rw [primitive, this]; norm_num

theorem sq_mul_shape {q : ℝ} (hq : 0 < q) : q ^ 2 * shape q = q * (root q - q) ^ 2 / (4 * root q) := by
  have := root_pos q
  rw [shape]; field_simp

theorem integrableOn_sq_mul_shape : IntegrableOn (fun q => q ^ 2 * shape q) (Ioi 0) := by
  refine (integrableOn_Ioi_deriv_of_nonneg' (fun q _ => hasDerivAt_primitive q) (fun q hq => ?_)
    tendsto_primitive).congr_fun (fun q hq => (sq_mul_shape hq).symm) measurableSet_Ioi
  have := root_pos q
  have : 0 < q := hq
  positivity

/-- `∫₀^∞ q² n(q) dq = 2/3`. -/
theorem integral_sq_mul_shape : ∫ q in Ioi (0 : ℝ), q ^ 2 * shape q = 2 / 3 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun q hq => sq_mul_shape hq,
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun q _ => hasDerivAt_primitive q) (fun q hq => ?_)
      tendsto_primitive, primitive_zero]
  · norm_num
  · have := root_pos q
    have : 0 < q := hq
    positivity

/-! ## B. Back to the wave number -/

/-- The wave number `κ = √(m gn)/ħ` at which kinetic and interaction energy are comparable. -/
noncomputable def kappa (m G : ℝ) : ℝ := √(m * G) / ℏ

variable {m G : ℝ}

theorem kappa_pos (hm : 0 < m) (hG : 0 < G) : 0 < kappa m G :=
  div_pos (Real.sqrt_pos.2 (mul_pos hm hG)) ℏ_pos

theorem kappa_sq (hm : 0 < m) (hG : 0 < G) : kappa m G ^ 2 = m * G / ℏ ^ 2 := by
  rw [kappa, div_pow, Real.sq_sqrt (by positivity)]

theorem kinetic_kappa (hm : 0 < m) (hG : 0 < G) (q : ℝ) : kinetic m (kappa m G * q) = G * q ^ 2 / 2 := by
  have := ℏ_pos
  rw [kinetic, mul_pow, kappa_sq hm hG]; field_simp

theorem energy_kappa (hm : 0 < m) (hG : 0 < G) {q : ℝ} (hq : 0 < q) :
    energy m G (kappa m G * q) = G * q * root q / 2 := by
  have h := root_pos q
  rw [energy, kinetic_kappa hm hG, ← Real.sqrt_sq (show 0 ≤ G * q * root q / 2 by positivity)]
  congr 1
  rw [div_pow, mul_pow, root_sq]; ring

/-- **The momentum distribution** in the variable `q = k/κ`. -/
theorem vAmp_sq_eq (hm : 0 < m) (hG : 0 < G) {k : ℝ} (hk : 0 < k) :
    vAmp m G k ^ 2 = shape (k / kappa m G) := by
  have hκ := kappa_pos hm hG
  obtain ⟨q, rfl⟩ : ∃ q, k = kappa m G * q := ⟨k / kappa m G, by field_simp⟩
  have hq : 0 < q := pos_of_mul_pos_right hk hκ.le
  have h1 := root_pos q
  have h2 := root_sq q
  rw [mul_div_cancel_left₀ _ hκ.ne', (amp_sq hm hG.le hk.ne').2, energy_kappa hm hG hq,
    kinetic_kappa hm hG, shape]
  field_simp
  linear_combination (-2 : ℝ) * h2

/-- **Upper bound of the tail**: `v² ≤ (κ/k)⁴` at every `k`. -/
theorem vAmp_sq_le (hm : 0 < m) (hG : 0 < G) {k : ℝ} (hk : 0 < k) :
    vAmp m G k ^ 2 ≤ kappa m G ^ 4 / k ^ 4 := by
  have hκ := kappa_pos hm hG
  rw [vAmp_sq_eq hm hG hk]
  refine (shape_le (by positivity)).trans_eq ?_
  field_simp

/-- **Lower bound of the tail**: `(κ/k)⁴(1 - 4(κ/k)²) ≤ v²`. -/
theorem vAmp_sq_ge (hm : 0 < m) (hG : 0 < G) {k : ℝ} (hk : 0 < k) :
    kappa m G ^ 4 / k ^ 4 * (1 - 4 * (kappa m G / k) ^ 2) ≤ vAmp m G k ^ 2 := by
  have hκ := kappa_pos hm hG
  rw [vAmp_sq_eq hm hG hk]
  refine Eq.trans_le ?_ (shape_ge (by positivity))
  field_simp

/-- **The tail of the momentum distribution**: `k⁴v² → κ⁴ = (m gn/ħ²)²`. -/
theorem tendsto_tail (hm : 0 < m) (hG : 0 < G) :
    Tendsto (fun k => k ^ 4 * vAmp m G k ^ 2) atTop (𝓝 ((m * G / ℏ ^ 2) ^ 2)) := by
  rw [← kappa_sq hm hG, ← pow_mul]
  have h : Tendsto (fun k : ℝ => kappa m G ^ 4 * (1 - 4 * (kappa m G / k) ^ 2)) atTop
      (𝓝 (kappa m G ^ 4)) := by
    have h1 : Tendsto (fun k : ℝ => kappa m G / k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (((h1.pow 2).const_mul 4).const_sub 1).const_mul (kappa m G ^ 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    refine (Eq.le ?_).trans (mul_le_mul_of_nonneg_left (vAmp_sq_ge hm hG hk) (by positivity))
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with k hk
    refine (mul_le_mul_of_nonneg_left (vAmp_sq_le hm hG hk) (by positivity)).trans_eq ?_
    field_simp

/-- **Long waves** hold many atoms: `k v² → κ/2`, that is `v² ≈ mc/2ħk`. -/
theorem tendsto_small (hm : 0 < m) (hG : 0 < G) :
    Tendsto (fun k => k * vAmp m G k ^ 2) (𝓝[>] 0) (𝓝 (kappa m G / 2)) := by
  have hκ := kappa_pos hm hG
  have hc : Continuous fun k : ℝ => kappa m G * ((root (k / kappa m G) - k / kappa m G) ^ 2 /
      (4 * root (k / kappa m G))) := by
    have h1 : Continuous fun k : ℝ => k / kappa m G := continuous_id.div_const _
    have h2 := continuous_root.comp h1
    exact continuous_const.mul (((h2.sub h1).pow 2).div (continuous_const.mul h2)
      fun k => (mul_pos four_pos (root_pos _)).ne')
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h0 : root 0 = 2 := by
    rw [root, show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  rw [zero_div, h0] at h
  norm_num at h
  rw [show kappa m G / 2 = kappa m G * (1 / 2) by ring]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
  have := root_pos (k / kappa m G)
  rw [vAmp_sq_eq hm hG hk, shape]
  field_simp

theorem vAmp_sq_nonneg (k : ℝ) : 0 ≤ vAmp m G k ^ 2 := sq_nonneg _

theorem vAmp_sq_antitone (hm : 0 < m) (hG : 0 < G) :
    AntitoneOn (fun k => vAmp m G k ^ 2) (Ioi 0) := fun p (hp : 0 < p) q (hq : 0 < q) h => by
  have hκ := kappa_pos hm hG
  simp only [vAmp_sq_eq hm hG hp, vAmp_sq_eq hm hG hq]
  exact shape_antitone (div_pos hp hκ) (div_pos hq hκ)
    (div_le_div_of_nonneg_right h hκ.le)

theorem vAmp_sq_continuousOn (hm : 0 < m) (hG : 0 < G) :
    ContinuousOn (fun k => vAmp m G k ^ 2) (Ioi 0) := by
  have hκ := kappa_pos hm hG
  have h1 : Continuous fun k : ℝ => k / kappa m G := continuous_id.div_const _
  have h2 : MapsTo (fun k : ℝ => k / kappa m G) (Ioi 0) (Ioi 0) := fun k (hk : 0 < k) => div_pos hk hκ
  exact (continuousOn_shape.comp h1.continuousOn h2).congr fun k hk => vAmp_sq_eq hm hG hk

theorem integral_sq_mul_vAmp_sq (hm : 0 < m) (hG : 0 < G) :
    IntegrableOn (fun k => k ^ 2 * vAmp m G k ^ 2) (Ioi 0) ∧
      ∫ k in Ioi (0 : ℝ), k ^ 2 * vAmp m G k ^ 2 = 2 / 3 * kappa m G ^ 3 := by
  have hκ := kappa_pos hm hG
  have e : ∀ k ∈ Ioi (0 : ℝ), k ^ 2 * vAmp m G k ^ 2 =
      kappa m G ^ 2 * (((kappa m G)⁻¹ * k) ^ 2 * shape ((kappa m G)⁻¹ * k)) := fun k hk => by
    rw [vAmp_sq_eq hm hG hk, inv_mul_eq_div]; field_simp
  constructor
  · refine IntegrableOn.congr_fun ?_ (fun k hk => (e k hk).symm) measurableSet_Ioi
    refine Integrable.const_mul ?_ _
    have h := (integrableOn_Ioi_comp_mul_left_iff (fun q => q ^ 2 * shape q) 0 (inv_pos.2 hκ)).2
    rw [mul_zero] at h
    exact h integrableOn_sq_mul_shape
  · rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_comp_mul_left_Ioi (fun q => q ^ 2 * shape q) 0 (inv_pos.2 hκ), mul_zero,
      integral_sq_mul_shape, inv_inv, smul_eq_mul]
    ring

theorem integrable_vAmp_sq (hm : 0 < m) (hG : 0 < G) :
    Integrable fun x : EuclideanSpace ℝ (Fin 3) => vAmp m G ‖x‖ ^ 2 := by
  rw [integrable_fun_norm_addHaar volume (f := fun k => vAmp m G k ^ 2)]
  simpa using (integral_sq_mul_vAmp_sq hm hG).1

/-- `∫ v² d³k = (8π/3) κ³`. -/
theorem integral_vAmp_sq (hm : 0 < m) (hG : 0 < G) :
    ∫ x : EuclideanSpace ℝ (Fin 3), vAmp m G ‖x‖ ^ 2 = 8 * Real.pi / 3 * kappa m G ^ 3 := by
  rw [Scattering.integral_radial (fun k => vAmp m G k ^ 2), (integral_sq_mul_vAmp_sq hm hG).2]
  ring

/-! ## C. A box with periodic walls -/

/-- The wave number `2π‖n‖/ℓ` of the integer point `n`, in a cube with sides `ℓ`. -/
noncomputable def boxWave (ℓ : ℝ) (n : Fin 3 → ℤ) : ℝ := 2 * Real.pi / ℓ * lenInt n

/-- Atoms outside the condensate per volume, counted over the momenta in `S`. -/
noncomputable def partialDepletion (m G ℓ : ℝ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  (∑ n ∈ S, term (fun k => vAmp m G k ^ 2) (2 * Real.pi / ℓ) n) / ℓ ^ 3

/-- Atoms outside the condensate per volume, counted over all momenta `k ≠ 0` of the box. -/
noncomputable def boxDepletion (m G ℓ : ℝ) : ℝ :=
  (∑' n : Fin 3 → ℤ, term (fun k => vAmp m G k ^ 2) (2 * Real.pi / ℓ) n) / ℓ ^ 3

/-- `κ³/3π² = (m gn)^{3/2}/(3π²ħ³)`. -/
noncomputable def depletedDensity (m G : ℝ) : ℝ := kappa m G ^ 3 / (3 * Real.pi ^ 2)

theorem neg_ne_self {d : ℕ} {P : Momenta (Fin 3 → ℤ) d} {i : Fin d} (hi : i ≠ P.zero) :
    P.neg i ≠ i := fun h => hi (P.injective (by
  have h1 := P.p_neg i
  rw [h] at h1
  rw [P.p_zero]
  ext j
  have := congrFun h1 j
  simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
  omega))

theorem isWaveNumber_box {d : ℕ} (P : Momenta (Fin 3 → ℤ) d) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsWaveNumber P fun i => boxWave ℓ (P.p i) where
  eq_zero_iff i := by
    have : 2 * Real.pi / ℓ ≠ 0 := by positivity
    rw [boxWave, mul_eq_zero, or_iff_right this, lenInt_eq_zero, ← P.p_zero, P.injective.eq_iff]
  neg i := by rw [boxWave, boxWave, P.p_neg, lenInt_neg]

/-- **Depletion of a box, from the Hamiltonian.** In a state without quasiparticles, that is, a state in
which every pair `±k` has its lowest energy (`pair_energy_eq_iff`), the mean number of atoms outside the
condensate per volume is the sum of `v²`. -/
theorem depletion_of_modes {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    {L : LadderSystem ℂ V d} (hL : IsStar L) {P : Momenta (Fin 3 → ℤ) d} (hm : 0 < m) (hG : 0 ≤ G)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {φ : V} (hφ : NoQuasi L P m G (fun i => boxWave ℓ (P.p i)) φ) (h0 : φ ≠ 0)
    (x : ℝ) :
    (∑ i ∈ univ.erase P.zero, meanNumber (displace L P.zero x) φ i) / ℓ ^ 3 =
      partialDepletion m G ℓ (univ.map ⟨P.p, P.injective⟩) := by
  rw [partialDepletion, sum_map, ← add_sum_erase _ _ (mem_univ P.zero)]
  simp only [Function.Embedding.coeFn_mk, P.p_zero, term_zero, zero_add]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi0 : i ≠ P.zero := (mem_erase.1 hi).1
  have hp : P.p i ≠ 0 := fun h => hi0 (P.injective (h.trans P.p_zero.symm))
  rw [meanNumber_eq hL hm hG (isWaveNumber_box P hℓ) hφ h0 x hi0 (neg_ne_self hi0), term_of_ne hp,
    boxWave]

/-- **Such a state exists** for every finite set of momenta of the box. It has the lowest energy of every
pair `±k`, `n₀ℓ³` atoms in the condensate and `partialDepletion` atoms per volume outside. -/
theorem exists_state_depletion {d : ℕ} (P : Momenta (Fin 3 → ℤ) d) (hm : 0 < m) (hG : 0 ≤ G) {ℓ n₀ : ℝ}
    (hℓ : 0 < ℓ) (hn : 0 ≤ n₀) :
    let k : Fin d → ℝ := fun i => boxWave ℓ (P.p i)
    let atoms := displace (PairedState.ladder d) P.zero √(n₀ * ℓ ^ 3)
    ∃ φ : PairedState.Fock d, φ ≠ 0 ∧
      (∀ ψ : PairedState.Fock d, ‖ψ‖ = ‖φ‖ → ∀ i, i ≠ P.zero →
        (inner ℂ φ (pair P (PairedState.ladder d) (fun i => kinetic m (k i)) G i φ)).re ≤
          (inner ℂ ψ (pair P (PairedState.ladder d) (fun i => kinetic m (k i)) G i ψ)).re) ∧
      meanNumber atoms φ P.zero = n₀ * ℓ ^ 3 ∧
      (∑ i ∈ univ.erase P.zero, meanNumber atoms φ i) / ℓ ^ 3 =
        partialDepletion m G ℓ (univ.map ⟨P.p, P.injective⟩) := by
  intro k atoms
  have hk := isWaveNumber_box P hℓ
  have hP : ∀ i, i ≠ P.zero → P.neg i ≠ i := fun i hi => neg_ne_self hi
  have hL := PairedState.ladder_isStar (d := d)
  obtain ⟨φ, h0, hq, hc⟩ := PairedState.exists_noQuasi P hm hG hk hP
  refine ⟨φ, h0, fun ψ hψ i hi => ?_, meanNumber_condensate hL hc h0 (by positivity),
    depletion_of_modes hL hm hG hℓ hq h0 _⟩
  rw [(pair_energy_eq_iff hL hm hG hk hP φ).2 hq i hi, ← hψ]
  exact pair_energy_ge hL hm hG hk hi (hP i hi) ψ

theorem summable_depletion (hm : 0 < m) (hG : 0 < G) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Summable (term (fun k => vAmp m G k ^ 2) (2 * Real.pi / ℓ) : (Fin 3 → ℤ) → ℝ) :=
  summable_box (fun _ _ => vAmp_sq_nonneg _) (vAmp_sq_antitone hm hG) (integrable_vAmp_sq hm hG)
    (by positivity)

/-- **No cut-off is needed**: as more and more momenta are included the depletion tends to a finite
value. -/
theorem tendsto_partialDepletion (hm : 0 < m) (hG : 0 < G) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (partialDepletion m G ℓ) atTop (𝓝 (boxDepletion m G ℓ)) := by
  have h : Tendsto (fun S : Finset (Fin 3 → ℤ) =>
      ∑ n ∈ S, term (fun k => vAmp m G k ^ 2) (2 * Real.pi / ℓ) n) atTop
      (𝓝 (∑' n : Fin 3 → ℤ, term (fun k => vAmp m G k ^ 2) (2 * Real.pi / ℓ) n)) :=
    (summable_depletion hm hG hℓ).hasSum
  exact h.div_const _

/-- Any choice of momenta gives at most the full value. -/
theorem partialDepletion_le (hm : 0 < m) (hG : 0 < G) {ℓ : ℝ} (hℓ : 0 < ℓ) (S : Finset (Fin 3 → ℤ)) :
    partialDepletion m G ℓ S ≤ boxDepletion m G ℓ :=
  div_le_div_of_nonneg_right ((summable_depletion hm hG hℓ).sum_le_tsum S fun n _ =>
    term_nonneg (fun _ _ => vAmp_sq_nonneg _) (by positivity) n) (by positivity)

/-- **Quantum depletion.** In a large box the density of atoms outside the condensate at zero
temperature is `(m gn)^{3/2}/(3π²ħ³)`. -/
theorem tendsto_boxDepletion (hm : 0 < m) (hG : 0 < G) :
    Tendsto (boxDepletion m G) atTop (𝓝 (depletedDensity m G)) := by
  have hh : Tendsto (fun ℓ : ℝ => 2 * Real.pi / ℓ) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    exact div_pos Real.two_pi_pos hℓ
  have h := ((tendsto_box (ι := Fin 3) (fun _ _ => vAmp_sq_nonneg _) (vAmp_sq_antitone hm hG)
    (vAmp_sq_continuousOn hm hG) (integrable_vAmp_sq hm hG)).comp hh).const_mul ((2 * Real.pi) ^ 3)⁻¹
  rw [integral_vAmp_sq hm hG] at h
  have e : ((2 * Real.pi) ^ 3)⁻¹ * (8 * Real.pi / 3 * kappa m G ^ 3) = depletedDensity m G := by
    rw [depletedDensity]; field_simp; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
  simp only [Function.comp, Fintype.card_fin, boxDepletion]
  field_simp

/-! ## D. The depleted fraction and the scattering length -/

/-- `x = (8/3√π) √(na³)`. -/
noncomputable def gasFraction (n a : ℝ) : ℝ := 8 / (3 * √Real.pi) * √(n * a ^ 3)

/-- **In terms of the scattering length**: with `g = 4πħ²a/m`, a condensate of density `n₀` has
`(8/3√π) √(n₀a³)` atoms outside it for each atom inside. -/
theorem depletedDensity_eq (hm : 0 < m) {n₀ a : ℝ} (hn : 0 < n₀) (ha : 0 < a) :
    depletedDensity m (4 * Real.pi * ℏ ^ 2 * a / m * n₀) = n₀ * gasFraction n₀ a := by
  have hh := ℏ_pos
  have hπ := Real.pi_pos
  have hk : kappa m (4 * Real.pi * ℏ ^ 2 * a / m * n₀) = 2 * √Real.pi * √(n₀ * a) := by
    rw [← sq_eq_sq₀ (kappa_pos hm (by positivity)).le (by positivity), kappa_sq hm (by positivity),
      mul_pow, mul_pow, Real.sq_sqrt hπ.le, Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  have h3 : √(n₀ * a ^ 3) * n₀ = √(n₀ * a) ^ 3 := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
      mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  have hp := (Real.sq_sqrt hπ.le).symm
  have hp0 : 0 < √Real.pi := Real.sqrt_pos.2 hπ
  rw [depletedDensity, hk, gasFraction]
  rw [show n₀ * (8 / (3 * √Real.pi) * √(n₀ * a ^ 3)) = 8 / (3 * √Real.pi) * (√(n₀ * a ^ 3) * n₀) by ring,
    h3]
  generalize √(n₀ * a) = w
  generalize √Real.pi = r at hp hp0
  rw [hp]
  field_simp
  ring

/-- The same with the coupling as `∫ V ψ₀ d³x`, found for two atoms in `Scattering.Coupling`: the
range and shape of the potential drop out, only its scattering length stays. -/
theorem depletedDensity_potential (S : Scattering.ShortRange) (hc : S.core = 0)
    (hp : S.p 0 S.range ≠ 0) (hm : 0 < m) {n₀ : ℝ} (hn : 0 < n₀) (ha : 0 < S.scatteringLength) :
    depletedDensity m ((∫ x : Scattering.Space3, S.potential m ‖x‖ * S.pairWave ‖x‖) * n₀) =
      n₀ * gasFraction n₀ S.scatteringLength := by
  rw [S.integral_potential_mul_pairWave hc hp, depletedDensity_eq hm hn ha]

/-- The part of all atoms that is outside a condensate of density `n₀`, `n'/(n₀ + n')`. -/
noncomputable def depletedFraction (m n₀ a : ℝ) : ℝ :=
  depletedDensity m (4 * Real.pi * ℏ ^ 2 * a / m * n₀) /
    (n₀ + depletedDensity m (4 * Real.pi * ℏ ^ 2 * a / m * n₀))

/-- The density of all atoms, `n = n₀ + n'`. -/
noncomputable def totalDensity (m n₀ a : ℝ) : ℝ :=
  n₀ + depletedDensity m (4 * Real.pi * ℏ ^ 2 * a / m * n₀)

theorem gasFraction_pos {n a : ℝ} (hn : 0 < n) (ha : 0 < a) : 0 < gasFraction n a := by
  have := Real.pi_pos
  rw [gasFraction]; positivity

/-- `n'/n = x/(1 + x)`, and `(8/3√π) √(na³) = x √(1 + x)`, with `x` taken at the density `n₀`. -/
theorem fraction_formulas (hm : 0 < m) {n₀ a : ℝ} (hn : 0 < n₀) (ha : 0 < a) :
    depletedFraction m n₀ a = gasFraction n₀ a / (1 + gasFraction n₀ a) ∧
      gasFraction (totalDensity m n₀ a) a = gasFraction n₀ a * √(1 + gasFraction n₀ a) := by
  have hx := gasFraction_pos hn ha
  rw [depletedFraction, totalDensity, depletedDensity_eq hm hn ha]
  constructor
  · field_simp
  · have e : ∀ x : ℝ, 0 < x → gasFraction (n₀ + n₀ * x) a = gasFraction n₀ a * √(1 + x) :=
      fun x hx => by
        rw [gasFraction, gasFraction, show (n₀ + n₀ * x) * a ^ 3 = n₀ * a ^ 3 * (1 + x) by ring,
          Real.sqrt_mul (by positivity), mul_assoc]
    exact e _ hx

/-- **The depleted fraction** is at most `(8/3√π) √(na³)`, `n` the density of all atoms. -/
theorem depletedFraction_le (hm : 0 < m) {n₀ a : ℝ} (hn : 0 < n₀) (ha : 0 < a) :
    depletedFraction m n₀ a ≤ gasFraction (totalDensity m n₀ a) a := by
  obtain ⟨h1, h2⟩ := fraction_formulas hm hn ha
  have hx := gasFraction_pos hn ha
  rw [h1, h2, div_le_iff₀ (by positivity)]
  have : 1 ≤ √(1 + gasFraction n₀ a) := Real.one_le_sqrt.2 (by linarith)
  nlinarith [mul_pos hx hx, mul_le_mul_of_nonneg_left this hx.le,
    mul_nonneg (mul_pos hx hx).le (Real.sqrt_nonneg (1 + gasFraction n₀ a))]

/-- ... and it is at least that times `1 - 2(8/3√π) √(na³)`. -/
theorem le_depletedFraction (hm : 0 < m) {n₀ a : ℝ} (hn : 0 < n₀) (ha : 0 < a) :
    gasFraction (totalDensity m n₀ a) a * (1 - 2 * gasFraction (totalDensity m n₀ a) a) ≤
      depletedFraction m n₀ a := by
  obtain ⟨h1, h2⟩ := fraction_formulas hm hn ha
  have hx := gasFraction_pos hn ha
  rw [h1, h2]
  generalize gasFraction n₀ a = x at hx
  set r := √(1 + x) with hr
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by linarith)
  have hr2 : r ^ 2 = 1 + x := Real.sq_sqrt (by positivity)
  clear_value r
  rw [← hr2, le_div_iff₀ (by positivity), show x = r ^ 2 - 1 by linarith]
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, 0 ≤ δ ∧ r = 1 + δ := ⟨r - 1, by linarith, by ring⟩
  have h3 : 0 ≤ ((1 + δ) ^ 2 - 1) * (1 - (1 + δ) ^ 3 * (1 - 2 * ((1 + δ) ^ 2 - 1) * (1 + δ))) := by
    have e1 : (1 + δ) ^ 2 - 1 = δ * (2 + δ) := by ring
    have e2 : 1 - (1 + δ) ^ 3 * (1 - 2 * ((1 + δ) ^ 2 - 1) * (1 + δ)) =
        δ * (1 + 15 * δ + 31 * δ ^ 2 + 28 * δ ^ 3 + 12 * δ ^ 4 + 2 * δ ^ 5) := by ring
    rw [e2, e1]; positivity
  linarith

/-- **For a dilute gas the fraction is `(8/3√π) √(na³)`**: the ratio of the two tends to one as `a → 0`
at a fixed density of the condensate. -/
theorem tendsto_depletedFraction (hm : 0 < m) {n₀ : ℝ} (hn : 0 < n₀) :
    Tendsto (fun a => depletedFraction m n₀ a / √(totalDensity m n₀ a * a ^ 3)) (𝓝[>] 0)
      (𝓝 (8 / (3 * √Real.pi))) := by
  set c := 8 / (3 * √Real.pi) with hc
  have h1 : Tendsto (fun a => gasFraction (totalDensity m n₀ a) a) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun a => gasFraction n₀ a * √(1 + gasFraction n₀ a) := by
      unfold gasFraction; fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h4 : gasFraction n₀ 0 = 0 := by simp [gasFraction]
    rw [h4, zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha using (fraction_formulas hm hn ha).2.symm
  have h2 : Tendsto (fun a => c * (1 - 2 * gasFraction (totalDensity m n₀ a) a)) (𝓝[>] 0) (𝓝 c) := by
    simpa using ((h1.const_mul 2).const_sub 1).const_mul c
  have hpos : ∀ a, 0 < a → 0 < √(totalDensity m n₀ a * a ^ 3) := fun a ha => by
    refine Real.sqrt_pos.2 (mul_pos ?_ (by positivity))
    rw [totalDensity, depletedDensity_eq hm hn ha]
    have := gasFraction_pos hn ha
    positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    rw [le_div_iff₀ (hpos a ha)]
    refine Eq.trans_le ?_ (le_depletedFraction hm hn ha)
    simp only [gasFraction, ← hc]; ring
  · filter_upwards [self_mem_nhdsWithin] with a ha
    rw [div_le_iff₀ (hpos a ha)]
    exact depletedFraction_le hm hn ha

/-- **The tail in terms of the scattering length**: `k⁴v² → (4πna)²`. -/
theorem tendsto_tail_scatteringLength (hm : 0 < m) {n₀ a : ℝ} (hn : 0 < n₀) (ha : 0 < a) :
    Tendsto (fun k => k ^ 4 * vAmp m (4 * Real.pi * ℏ ^ 2 * a / m * n₀) k ^ 2) atTop
      (𝓝 ((4 * Real.pi * n₀ * a) ^ 2)) := by
  have hh := ℏ_pos
  have h := tendsto_tail hm (G := 4 * Real.pi * ℏ ^ 2 * a / m * n₀) (by positivity)
  convert h using 3
  field_simp

end PhyslibColdAtoms.Depletion
