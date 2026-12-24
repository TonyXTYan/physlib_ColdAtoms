/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ThomasFermiError
import PhyslibColdAtoms.TimeOfFlight.Rescale
import PhyslibColdAtoms.TimeOfFlight.Virial

/-!
# The balance of forces in a trapped condensate, axis by axis

A state `φ` of lowest Gross-Pitaevskii energy at fixed number of atoms in a harmonic trap obeys, along
each axis `i`,

* `axis_virial` : `2 Tᵢ + I = m ωᵢ² ∫ xᵢ² |φ|²`, with `Tᵢ` the kinetic energy along the axis and `I` the
  interaction energy. Stretching the cloud along one axis cannot lower its energy.
* `axis_rest` : `∫ xᵢ jᵢ = 0`: no current runs outward. Setting the cloud into motion with a velocity
  proportional to `xᵢ` cannot lower its energy either.

Neither uses the Gross-Pitaevskii equation or a second derivative of `φ`; both compare `φ` with other
states. That a state of lowest energy exists is assumed, as in `Condensate/GrossPitaevskii`.
-/

namespace PhyslibColdAtoms.ThomasFermi

open MeasureTheory Filter Topology Finset Constants
open ManyAtoms (Pos partialD gradSq gpEnergy oneBody)
open GrossPitaevskii
open Complex (I)
open scoped ContDiff

variable {T : HarmonicTrap 3} {g N : ℝ} {φ : (Fin 3 → ℝ) → ℂ}

local notation "⟪" x ", " y "⟫" => inner ℝ (x : ℂ) (y : ℂ)

/-! ## A. Rescaled functions are integrable -/

theorem integrable_rescale {c : Fin 3 → ℝ} (hc : ∀ i, 0 < c i) {F : (Fin 3 → ℝ) → ℝ}
    (hF : Integrable F) : Integrable fun x : Fin 3 → ℝ => F fun i => x i / c i := by
  let e : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
    Homeomorph.piCongrRight fun i => Homeomorph.mulLeft₀ (c i)⁻¹ (inv_ne_zero (hc i).ne')
  have he : ∀ x i, e x i = (c i)⁻¹ * x i := fun x i => rfl
  have hP : 0 < ∏ i, c i := prod_pos fun i _ => hc i
  have hdet : (Matrix.diagonal fun i => (c i)⁻¹).det = (∏ i, c i)⁻¹ := by
    rw [Matrix.det_diagonal, prod_inv_distrib]
  have hmap : Measure.map e volume = ENNReal.ofReal (∏ i, c i) • volume := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi
      (M := Matrix.diagonal fun i => (c i)⁻¹) (by rw [hdet]; exact inv_ne_zero hP.ne')
    rw [hdet, inv_inv, abs_of_pos hP] at h
    rw [← h]
    congr 1
    ext x i
    rw [he, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have h1 : Integrable F (Measure.map e volume) := by
    rw [hmap]; exact hF.smul_measure ENNReal.ofReal_ne_top
  refine ((e.measurableEmbedding.integrable_map_iff).1 h1).congr (Eventually.of_forall fun x => ?_)
  simp only [Function.comp]
  congr 1
  funext i
  rw [he, div_eq_inv_mul]

/-! ## B. The energy, axis by axis -/

namespace IsWave

variable (h : IsWave T N φ)
include h

theorem integrable_partialD (i : Fin 3) : Integrable fun x => ‖partialD i φ x‖ ^ 2 := by
  refine h.finite.kinetic.mono' ((continuous_partialD h.contDiff i).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact single_le_sum (f := fun a => ‖partialD a φ x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem integrable_sq (i : Fin 3) : Integrable fun x => x i ^ 2 * ‖φ x‖ ^ 2 := by
  have hm := T.hm
  have hw := T.hω i
  have hc := h.contDiff.continuous
  refine (h.finite.potential.const_mul (2 / (T.m * T.ω i ^ 2))).mono'
    (((continuous_apply i).pow 2).mul (hc.norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : T.ω i ^ 2 * x i ^ 2 ≤ ∑ j, T.ω j ^ 2 * x j ^ 2 :=
    single_le_sum (f := fun j => T.ω j ^ 2 * x j ^ 2) (fun _ _ => by positivity) (mem_univ i)
  rw [potential, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem integrable_outflow (i : Fin 3) : Integrable fun x => x i * ⟪I * φ x, partialD i φ x⟫ := by
  have hc := h.contDiff.continuous
  have hp := continuous_partialD h.contDiff i
  refine ((h.integrable_sq i).add (h.integrable_partialD i)).mono'
    ((continuous_apply i).mul ((continuous_const.mul hc).inner hp)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_real_inner_le_norm (I * φ x) (partialD i φ x)
  rw [norm_I_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (x i))
  simp only [Pi.add_apply]
  have e : x i ^ 2 * ‖φ x‖ ^ 2 = (|x i| * ‖φ x‖) ^ 2 := by rw [mul_pow, sq_abs]
  rw [e]
  nlinarith [sq_nonneg (|x i| * ‖φ x‖ - ‖partialD i φ x‖), sq_nonneg (|x i| * ‖φ x‖),
    sq_nonneg ‖partialD i φ x‖]

/-- `𝓔 = ∑ Tᵢ + ∑ ½mωᵢ² ∫ xᵢ²|φ|² + I`. -/
theorem gpEnergy_axes (g : ℝ) : gpEnergy T.m g (potential T) φ =
    ∑ i, axisKinetic T.m φ i + ∑ i, T.m / 2 * T.ω i ^ 2 * meanSquare φ i + interaction g φ := by
  have e1 : ∫ x, gradSq φ x = ∑ i, ∫ x, ‖partialD i φ x‖ ^ 2 :=
    integral_finsetSum _ fun i _ => h.integrable_partialD i
  have e2 : ∫ x, potential T x * ‖φ x‖ ^ 2 = ∑ i, T.m / 2 * T.ω i ^ 2 * meanSquare φ i := by
    simp only [meanSquare, ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (h.integrable_sq i).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [potential, mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [gpEnergy, oneBody, e1, e2, mul_sum]
  rfl

end IsWave

/-! ## C. Stretching along one axis -/

section Stretch

/-- `l` along axis `i` and one along the others. -/
noncomputable def oneAxis (i : Fin 3) (l : ℝ) (k : Fin 3) : ℝ := if k = i then l else 1

theorem oneAxis_pos (i : Fin 3) {l : ℝ} (hl : 0 < l) (k : Fin 3) : 0 < oneAxis i l k := by
  rw [oneAxis]; split_ifs <;> [exact hl; exact one_pos]

theorem prod_oneAxis (i : Fin 3) (l : ℝ) : ∏ k, oneAxis i l k = l := by
  simp [oneAxis]

/-- The cloud stretched by `l` along axis `i`, with the same number of atoms. -/
noncomputable def stretched (φ : (Fin 3 → ℝ) → ℂ) (i : Fin 3) (l : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  √l⁻¹ • φ fun k => x k / oneAxis i l k

variable (h : IsWave T N φ) (i : Fin 3) {l : ℝ} (hl : 0 < l)

include h in
theorem partialD_stretched (a : Fin 3) (x : Fin 3 → ℝ) : partialD a (stretched φ i l) x =
    √l⁻¹ • ((oneAxis i l a)⁻¹ • partialD a φ fun k => x k / oneAxis i l k) := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun k => (oneAxis i l k)⁻¹ • ContinuousLinearMap.proj (R := ℝ) k
  have hL : ∀ y k, L y k = (oneAxis i l k)⁻¹ * y k := fun y k => rfl
  have e : (fun x : Fin 3 → ℝ => fun k => x k / oneAxis i l k) = L := by
    funext x k; rw [hL, div_eq_inv_mul]
  have h1 : HasFDerivAt (fun x : Fin 3 → ℝ => fun k => x k / oneAxis i l k) L x := by
    rw [e]; exact L.hasFDerivAt
  have h2 := ((h.contDiff.differentiable one_ne_zero fun k => x k / oneAxis i l k).hasFDerivAt.comp x
    h1).const_smul √l⁻¹
  have h3 : L (Pi.single a 1) = (oneAxis i l a)⁻¹ • Pi.single a 1 := by
    funext k
    rw [hL, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne k a with rfl | hk
    · rfl
    · simp [Pi.single_eq_of_ne hk]
  have h4 : fderiv ℝ (stretched φ i l) x = _ := h2.fderiv
  rw [partialD, h4]
  change √l⁻¹ • (fderiv ℝ φ _ (L (Pi.single a 1))) = _
  rw [h3, map_smul]
  rfl

include h hl in
/-- The stretched cloud is a wave of as many atoms, and its energies are known. -/
theorem stretched_facts (g : ℝ) : IsWave T N (stretched φ i l) ∧
    (∀ a, axisKinetic T.m (stretched φ i l) a = (oneAxis i l a)⁻¹ ^ 2 * axisKinetic T.m φ a) ∧
    (∀ a, meanSquare (stretched φ i l) a = oneAxis i l a ^ 2 * meanSquare φ a) ∧
    interaction g (stretched φ i l) = l⁻¹ * interaction g φ := by
  have hc := oneAxis_pos i hl
  have hli : 0 < l⁻¹ := inv_pos.2 hl
  have hs : √l⁻¹ ^ 2 = l⁻¹ := Real.sq_sqrt hli.le
  have res : ∀ F : (Fin 3 → ℝ) → ℝ, ∫ x : Fin 3 → ℝ, F (fun k => x k / oneAxis i l k) = l * ∫ x, F x :=
    fun F => by rw [TimeOfFlight.integral_rescale hc, prod_oneAxis]
  have n2 : ∀ x, ‖stretched φ i l x‖ ^ 2 = l⁻¹ * ‖φ fun k => x k / oneAxis i l k‖ ^ 2 := fun x => by
    rw [stretched, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs]
  have n4 : ∀ x, ‖stretched φ i l x‖ ^ 4 = l⁻¹ ^ 2 * ‖φ fun k => x k / oneAxis i l k‖ ^ 4 := fun x => by
    rw [show ‖stretched φ i l x‖ ^ 4 = (‖stretched φ i l x‖ ^ 2) ^ 2 by ring, n2]; ring
  have nD : ∀ a x, ‖partialD a (stretched φ i l) x‖ ^ 2 =
      l⁻¹ * ((oneAxis i l a)⁻¹ ^ 2 * ‖partialD a φ fun k => x k / oneAxis i l k‖ ^ 2) := fun a x => by
    rw [partialD_stretched h i, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, hs]
  have nx : ∀ a (x : Fin 3 → ℝ), x a ^ 2 * ‖stretched φ i l x‖ ^ 2 = l⁻¹ * (oneAxis i l a ^ 2 *
      ((x a / oneAxis i l a) ^ 2 * ‖φ fun k => x k / oneAxis i l k‖ ^ 2)) := fun a x => by
    rw [n2]
    have := (hc a).ne'
    field_simp
  have iD : ∀ a, Integrable fun x => ‖partialD a (stretched φ i l) x‖ ^ 2 := fun a => by
    simp only [nD]
    exact ((integrable_rescale hc (h.integrable_partialD a)).const_mul _).const_mul _
  have ix : ∀ a, Integrable fun x : Fin 3 → ℝ => x a ^ 2 * ‖stretched φ i l x‖ ^ 2 := fun a => by
    simp only [nx]
    exact ((integrable_rescale hc (h.integrable_sq a)).const_mul _).const_mul _
  refine ⟨⟨?_, ⟨?_, integrable_finsetSum _ fun a _ => iD a, ?_, ?_⟩, ?_⟩, fun a => ?_, fun a => ?_, ?_⟩
  · have h1 : ContDiff ℝ 1 fun x : Fin 3 → ℝ => fun k => x k / oneAxis i l k :=
      contDiff_pi.2 fun k => (contDiff_coord (d := 3) k).div_const _
    exact (h.contDiff.comp h1).const_smul _
  · simp only [n2]
    exact (integrable_rescale hc h.finite.number).const_mul _
  · refine (integrable_finsetSum univ fun a _ => (ix a).const_mul (T.m / 2 * T.ω a ^ 2)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [potential, mul_sum, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  · simp only [n4]
    exact (integrable_rescale hc h.finite.interaction).const_mul _
  · simp only [n2]
    rw [integral_const_mul, res fun x => ‖φ x‖ ^ 2, h.norm_eq, inv_mul_cancel_left₀ hl.ne']
  · simp only [axisKinetic, nD]
    rw [integral_const_mul, integral_const_mul, res fun x => ‖partialD a φ x‖ ^ 2]
    have := hl.ne'
    field_simp
  · simp only [meanSquare, nx]
    rw [integral_const_mul, integral_const_mul, res fun x => x a ^ 2 * ‖φ x‖ ^ 2]
    have := hl.ne'
    field_simp
  · simp only [interaction, n4]
    rw [integral_const_mul, res fun x => ‖φ x‖ ^ 4]
    have := hl.ne'
    field_simp

end Stretch

/-- **Balance of forces along each axis**, `2Tᵢ + I = mωᵢ² ∫ xᵢ²|φ|²`, for a state of lowest energy. -/
theorem axis_virial (h : IsWave T N φ) (hmin : IsMinimiser T.m g (potential T) φ) (i : Fin 3) :
    2 * axisKinetic T.m φ i + interaction g φ = T.m * T.ω i ^ 2 * meanSquare φ i := by
  set K := axisKinetic T.m φ i
  set P := T.m / 2 * T.ω i ^ 2 * meanSquare φ i with hP
  set J := interaction g φ
  -- the energy as a function of the stretch
  let F : ℝ → ℝ := fun l => l⁻¹ ^ 2 * K + l ^ 2 * P + l⁻¹ * J
  have hF : IsLocalMin F 1 := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with l hl
    obtain ⟨h1, hK, hW, hI⟩ := stretched_facts h i hl g
    have hle := hmin _ h1.contDiff h1.finite (h1.norm_eq.trans h.norm_eq.symm)
    rw [h.gpEnergy_axes, h1.gpEnergy_axes, hI] at hle
    simp only [hK, hW] at hle
    rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun a => T.m / 2 * T.ω a ^ 2 *
      meanSquare φ a) (mem_univ i), ← add_sum_erase univ (fun a => (oneAxis i l a)⁻¹ ^ 2 *
        axisKinetic T.m φ a) (mem_univ i), ← add_sum_erase univ (fun a => T.m / 2 * T.ω a ^ 2 *
          (oneAxis i l a ^ 2 * meanSquare φ a)) (mem_univ i)] at hle
    have e1 : ∑ a ∈ univ.erase i, (oneAxis i l a)⁻¹ ^ 2 * axisKinetic T.m φ a =
        ∑ a ∈ univ.erase i, axisKinetic T.m φ a := sum_congr rfl fun a ha => by
      rw [oneAxis, ite_eq_right (ne_of_mem_erase ha)]; simp
    have e2 : ∑ a ∈ univ.erase i, T.m / 2 * T.ω a ^ 2 * (oneAxis i l a ^ 2 * meanSquare φ a) =
        ∑ a ∈ univ.erase i, T.m / 2 * T.ω a ^ 2 * meanSquare φ a := sum_congr rfl fun a ha => by
      rw [oneAxis, ite_eq_right (ne_of_mem_erase ha)]; simp
    have e3 : oneAxis i l i = l := by simp [oneAxis]
    rw [e1, e2, e3] at hle
    simp only [F, inv_one, one_pow, one_mul]
    have e4 : T.m / 2 * T.ω i ^ 2 * (l ^ 2 * meanSquare φ i) = l ^ 2 * P := by rw [hP]; ring
    rw [e4] at hle
    linarith
  have d1 : HasDerivAt (fun l : ℝ => l⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (one_ne_zero' ℝ)
  have dF : HasDerivAt F (-2 * K + 2 * P - J) 1 := by
    refine ((((d1.pow 2).mul_const K).add ((hasDerivAt_pow 2 (1 : ℝ)).mul_const P)).add
      (d1.mul_const J)).congr_deriv ?_
    norm_num
    ring
  have h0 := hF.hasDerivAt_eq_zero dF
  linarith

/-! ## D. Setting the cloud into motion -/

section Kick

/-- The cloud with the velocity `(2ħ/m) s xᵢ` along axis `i`. -/
noncomputable def kicked (φ : (Fin 3 → ℝ) → ℂ) (i : Fin 3) (s : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  Complex.exp (((s * x i ^ 2 : ℝ) : ℂ) * I) * φ x

variable (h : IsWave T N φ) (i : Fin 3) (s : ℝ)

theorem norm_kicked (x : Fin 3 → ℝ) : ‖kicked φ i s x‖ = ‖φ x‖ := by
  rw [kicked, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

include h in
theorem partialD_kicked (a : Fin 3) (x : Fin 3 → ℝ) : partialD a (kicked φ i s) x =
    Complex.exp (((s * x i ^ 2 : ℝ) : ℂ) * I) *
      (partialD a φ x + ((if i = a then 1 else 0) * (2 * s * x i) : ℝ) • (I * φ x)) := by
  have h1 : HasFDerivAt (fun x : Fin 3 → ℝ => x i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
    hasFDerivAt_apply i x
  have h2 := (h1.pow 2).const_mul s
  have h3 := ((Complex.ofRealCLM.hasFDerivAt.comp x h2).mul_const I).cexp
  have h4 := h3.mul (h.contDiff.differentiable one_ne_zero x).hasFDerivAt
  have h5 : fderiv ℝ (kicked φ i s) x = _ := h4.fderiv
  rw [partialD, h5]
  simp only [_root_.add_apply, _root_.smul_apply, Function.comp,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, smul_eq_mul, nsmul_eq_mul, Complex.real_smul]
  change _ = Complex.exp _ * (fderiv ℝ φ x (Pi.single a 1) + _)
  push_cast
  ring

include h in
/-- The kick changes the kinetic energy along axis `i` and nothing else. -/
theorem kicked_facts (g : ℝ) : IsWave T N (kicked φ i s) ∧
    (∀ a, a ≠ i → axisKinetic T.m (kicked φ i s) a = axisKinetic T.m φ a) ∧
    axisKinetic T.m (kicked φ i s) i = axisKinetic T.m φ i + 2 * ℏ * s * outflow T.m φ i +
      s ^ 2 * (2 * ℏ ^ 2 / T.m * meanSquare φ i) ∧
    (∀ a, meanSquare (kicked φ i s) a = meanSquare φ a) ∧
    interaction g (kicked φ i s) = interaction g φ := by
  have hm := T.hm
  have nD : ∀ a x, ‖partialD a (kicked φ i s) x‖ ^ 2 = ‖partialD a φ x‖ ^ 2 +
      (if i = a then 1 else 0) * (4 * s * (x i * ⟪I * φ x, partialD i φ x⟫) +
        4 * s ^ 2 * (x i ^ 2 * ‖φ x‖ ^ 2)) := fun a x => by
    rw [partialD_kicked h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_add_sq_real,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_I_mul,
      real_inner_comm]
    split_ifs with hia
    · subst hia; ring
    · ring
  have iD : ∀ a, Integrable fun x => ‖partialD a (kicked φ i s) x‖ ^ 2 := fun a => by
    simp only [nD]
    exact (h.integrable_partialD a).add ((((h.integrable_outflow i).const_mul _).add
      ((h.integrable_sq i).const_mul _)).const_mul _)
  refine ⟨⟨?_, ⟨?_, integrable_finsetSum _ fun a _ => iD a, ?_, ?_⟩, ?_⟩, fun a ha => ?_, ?_,
    fun a => ?_, ?_⟩
  · refine ContDiff.mul (ContDiff.cexp (ContDiff.mul ?_ contDiff_const)) h.contDiff
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((contDiff_coord i).pow 2))
  · simpa only [norm_kicked] using h.finite.number
  · simpa only [norm_kicked] using h.finite.potential
  · simpa only [norm_kicked] using h.finite.interaction
  · simpa only [norm_kicked] using h.norm_eq
  · simp only [axisKinetic, nD, ite_eq_right ha.symm, zero_mul, add_zero]
  · simp only [axisKinetic, nD, ite_true, one_mul]
    have i1 := (h.integrable_outflow i).const_mul (4 * s)
    have i2 := (h.integrable_sq i).const_mul (4 * s ^ 2)
    have i12 : Integrable fun x => 4 * s * (x i * ⟪I * φ x, partialD i φ x⟫) +
      4 * s ^ 2 * (x i ^ 2 * ‖φ x‖ ^ 2) := i1.add i2
    rw [integral_add (h.integrable_partialD i) i12, integral_add i1 i2, integral_const_mul,
      integral_const_mul, outflow, meanSquare]
    field_simp
    ring
  · simp only [meanSquare, norm_kicked]
  · simp only [interaction, norm_kicked]

end Kick

/-- **No current runs outward** in a state of lowest energy: `∫ xᵢ jᵢ = 0`. -/
theorem axis_rest (h : IsWave T N φ) (hmin : IsMinimiser T.m g (potential T) φ) (i : Fin 3) :
    outflow T.m φ i = 0 := by
  have hh := ℏ_pos
  set M := 2 * (ℏ : ℝ) ^ 2 / T.m * meanSquare φ i
  let F : ℝ → ℝ := fun s => 2 * ℏ * s * outflow T.m φ i + s ^ 2 * M
  have hF : IsLocalMin F 0 := by
    refine Eventually.of_forall fun s => ?_
    obtain ⟨h1, hK, hKi, hW, hI⟩ := kicked_facts h i s g
    have hle := hmin _ h1.contDiff h1.finite (h1.norm_eq.trans h.norm_eq.symm)
    rw [h.gpEnergy_axes, h1.gpEnergy_axes, hI] at hle
    simp only [hW] at hle
    rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun a => axisKinetic T.m
      (kicked φ i s) a) (mem_univ i), hKi,
      sum_congr rfl fun a ha => hK a (ne_of_mem_erase ha)] at hle
    simp only [F]
    linarith
  have dF : HasDerivAt F (2 * ℏ * outflow T.m φ i) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * (ℏ : ℝ))).mul_const (outflow T.m φ i)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const M)).congr_deriv ?_
    norm_num
  have h0 := hF.hasDerivAt_eq_zero dF
  exact (mul_eq_zero.1 h0).resolve_left (by positivity)

end PhyslibColdAtoms.ThomasFermi
