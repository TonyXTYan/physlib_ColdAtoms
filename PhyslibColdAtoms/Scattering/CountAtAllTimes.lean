/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.RadialCount
import PhyslibColdAtoms.Scattering.AtomsConserved
import PhyslibColdAtoms.Scattering.PacketEquation

/-!
# The number of atoms is the same at every time of a collision

## Overview

`AtomsConserved` compares long before a collision with long after it. Here the count is followed through
the collision itself. At every distance the exact packet is the sum of its partial waves, which do not mix
over the directions (`LegendreProjections`), and each of them keeps its atoms (`RadialCount`).

## Key results

* `lintegral_sq_tsum` : the squares of partial waves that do not mix add up.
* `LongTail.packet_ray` : the packet on a sphere as the sum of its partial waves.
* `LongTail.integral_norm_sq_wholePacket` : **`∫ |Ψ(x, t)|² d³x = (2π)³ ∫ |φ|²` at every time `t`**, with a
  hard core and the whole `1/r⁶` tail.
* `LongTail.integral_norm_sq_wholePacket_sub` : two packets stay as far apart as they start.
* `LongTail.eq_of_wholePacket_eq` : **the packet at one time fixes the whole flight**.

## Hypotheses

Those of `PacketParts`: packets of the exact scattering waves, with continuous amplitudes and momenta in a
bounded range away from zero. The last two results compare such packets with each other. A solution of the
equation of motion that is not known to be such a packet is not covered.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter TimeOfFlight
open scoped Topology ComplexConjugate

/-! ## A. Partial waves over all directions -/

/-- **Partial waves that do not mix add up**: the square of a sum over all directions is the sum of the squares. -/
theorem lintegral_sq_tsum {f : ℕ → Direction → ℂ} {M : ℕ → ℝ} (hc : ∀ l, Continuous (f l)) (hb : ∀ l n, ‖f l n‖ ≤ M l)
    (hM : Summable M) (h0 : ∀ l m, l ≠ m → ∫ n, f l n * conj (f m n) ∂solidAngle = 0) :
    ∫⁻ n, ‖∑' l, f l n‖ₑ ^ 2 ∂solidAngle = ∑' l, ∫⁻ n, ‖f l n‖ₑ ^ 2 ∂solidAngle := by
  have cc := Complex.continuous_conj
  have cF : Continuous fun n => ∑' l, f l n := continuous_tsum hc hM hb
  have hM0 : ∀ l, 0 ≤ M l := fun l => (norm_nonneg _).trans (hb l ⟨EuclideanSpace.single 0 1, by simp⟩)
  have hs : ∀ n, HasSum (fun l => f l n) (∑' l, f l n) := fun n => (Summable.of_norm_bounded hM fun l => hb l n).hasSum
  -- a continuous weight goes through the sum
  have key : ∀ {g : Direction → ℂ}, Continuous g →
      HasSum (fun l => ∫ n, f l n * g n ∂solidAngle) (∫ n, (∑' l, f l n) * g n ∂solidAngle) := fun {g} hg => by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := Direction)).exists_bound_of_continuousOn hg.continuousOn
    exact hasSum_integral_of_dominated_convergence (fun l _ => M l * C) (fun l => ((hc l).mul hg).aestronglyMeasurable)
      (fun l => ae_of_all _ fun n => by rw [norm_mul]; exact mul_le_mul (hb l n) (hC n (mem_univ _)) (norm_nonneg _) (hM0 l))
      (ae_of_all _ fun n => hM.mul_right C) (integrable_const _) (ae_of_all _ fun n => (hs n).mul_right (g n))
  have h1 : ∀ m, ∫ n, (∑' l, f l n) * conj (f m n) ∂solidAngle = ∫ n, f m n * conj (f m n) ∂solidAngle := fun m =>
    (key (cc.comp (hc m))).unique (hasSum_single m fun l hl => h0 l m hl)
  have h2 := key (cc.comp cF)
  have h3 : ∀ l, ∫ n, f l n * conj (∑' l, f l n) ∂solidAngle = ((∫ n, ‖f l n‖ ^ 2 ∂solidAngle : ℝ) : ℂ) := fun l => by
    have e := congrArg conj (h1 l)
    rw [← integral_conj, ← integral_conj] at e
    simp only [map_mul, Complex.conj_conj] at e
    rw [← integral_complex_ofReal]
    refine Eq.trans ?_ (e.trans ?_)
    · exact integral_congr_ae (ae_of_all _ fun n => mul_comm _ _)
    · refine integral_congr_ae (ae_of_all _ fun n => ?_)
      dsimp only
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h4 : ∫ n, (∑' l, f l n) * conj (∑' l, f l n) ∂solidAngle = ((∫ n, ‖∑' l, f l n‖ ^ 2 ∂solidAngle : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun n => by dsimp only; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq])
  simp only [Function.comp, h3, h4] at h2
  have h5 := Complex.hasSum_ofReal.1 h2
  have e : ∀ {g : Direction → ℂ}, Continuous g → ∫⁻ n, ‖g n‖ₑ ^ 2 ∂solidAngle = ENNReal.ofReal (∫ n, ‖g n‖ ^ 2 ∂solidAngle) := fun {g} hg => by
    have hi : Integrable (fun n => ‖g n‖ ^ 2) solidAngle := integrable_direction (hg.norm.pow 2)
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun n => sq_nonneg _)]
    exact lintegral_congr fun n => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [e cF, e (hc _)]
  rw [← h5.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun l => integral_nonneg fun n => sq_nonneg _) h5.summable]

/-! ## B. The partial waves of a packet -/

namespace LongTail

variable (L : LongTail)

/-- The factor of the partial wave `l` in the wave in space. -/
noncomputable def waveWeight (l : ℕ) (k : ℝ) : ℂ := (2 * l + 1) * Complex.I ^ l / (L.farFactor l k * k)

/-- The amplitudes of the partial wave `l` of a packet in the direction `n`. -/
noncomputable def partWeight (φ : Space3 → ℂ) (l : ℕ) (n : Direction) (K : Space3) : ℂ :=
  φ K * L.waveWeight l ‖K‖ * (legendre l (inner ℝ (n : Space3) (‖K‖⁻¹ • K)) : ℝ)

variable {L} {φ : Space3 → ℂ} {c : ℝ} {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
  (h : IsPacket k₁ k₂ φ)

lemma spaceTerm_ray (l : ℕ) (k : ℝ) (e : Space3) (n : Direction) {r : ℝ} (hr : 0 < r) :
    r * L.spaceTerm k e l (r • (n : Space3)) = L.waveWeight l k * (legendre l (inner ℝ (n : Space3) e) : ℝ) * L.radial l k r := by
  have hc : cosAngle e (r • (n : Space3)) = inner ℝ (n : Space3) e := by
    rw [cosAngle, norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hr.le, inner_smul_right, real_inner_comm]
    field_simp
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [spaceTerm, waveWeight, hc, norm_ray hr]
  push_cast
  field_simp

include hR hD h

/-- One summable bound for the partial waves at a distance, for all energies of the packet. -/
lemma exists_waveWeight_bound {r : ℝ} (hr : L.core < r) : ∃ m : ℕ → ℝ, Summable m ∧
    ∀ l, ∀ k ∈ Icc k₁ k₂, ‖L.waveWeight l k * L.radial l k r‖ ≤ m l := by
  obtain ⟨b, hb0, hb, hs⟩ := exists_wave_bounds hR hD h.pos h.le
  have hr0 := L.core_nonneg.trans_lt hr
  have hk2 := h.pos.trans_le h.le
  refine ⟨fun l => 2 * r * (((l : ℝ) + 1) ^ 1 * ((k₂ * r) ^ l / ((2 * l + 1).doubleFactorial : ℕ))) + 2 * ((2 * (l : ℝ) + 1) * b l),
    ((summable_pow_div_doubleFactorial 1 (k₂ * r)).mul_left _).add (hs.mul_left 2), fun l k hk => ?_⟩
  have hk0 := h.pos.trans_le hk.1
  have hkr : 0 < k * r := by positivity
  obtain ⟨h1, h2⟩ := hb l k hk
  have h3 := h2 r hr
  have h4 : (1 + r) ^ (-(5 / 8) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h5 : ‖L.scatteredPart l k r‖ ≤ 2 * b l := by
    have e := norm_sub_norm_le (L.scatteredPart l k r) (L.partialAmplitude l k)
    have : b l * (1 + r) ^ (-(5 / 8) : ℝ) ≤ b l := mul_le_of_le_one_right (hb0 l) h4
    linarith
  have hZ := farFactor_ne_zero hR hD hk0 l
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hE : Complex.exp (Complex.I * (k * r : ℝ)) * Complex.exp (-(Complex.I * (k * r : ℝ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have e : L.waveWeight l k * L.radial l k r = (2 * l + 1 : ℂ) * (Complex.exp (Complex.I * (k * r : ℝ)) * L.scatteredPart l k r +
      Complex.I ^ l * (r * sphBessel l (k * r) : ℝ)) := by
    have e1 : Complex.exp (Complex.I * (k * r : ℝ)) * L.scatteredPart l k r =
        Complex.I ^ l * (L.radial l k r / L.farFactor l k - freeS l (k * r)) / k := by
      rw [scatteredPart]
      linear_combination (Complex.I ^ l * (L.radial l k r / L.farFactor l k - freeS l (k * r)) / k) * hE
    rw [e1, waveWeight, sphBessel]
    push_cast
    field_simp
    ring
  have n1 : ‖(2 * l + 1 : ℂ)‖ = 2 * (l : ℝ) + 1 := by
    rw [show (2 * l + 1 : ℂ) = ((2 * l + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have n2 : |sphBessel l (k * r)| ≤ (k₂ * r) ^ l / ((2 * l + 1).doubleFactorial : ℕ) := by
    refine (abs_sphBessel_le l hkr).trans ?_
    have := hk.2
    gcongr
  have hd := doubleFactorial_odd_pos l
  rw [e, norm_mul, n1]
  calc (2 * (l : ℝ) + 1) * ‖Complex.exp (Complex.I * (k * r : ℝ)) * L.scatteredPart l k r + Complex.I ^ l * (r * sphBessel l (k * r) : ℝ)‖
      ≤ (2 * (l : ℝ) + 1) * (2 * b l + r * ((k₂ * r) ^ l / ((2 * l + 1).doubleFactorial : ℕ))) := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]; exact h5
        · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr0]
          gcongr
    _ ≤ _ := by
        have p : 0 ≤ r * ((k₂ * r) ^ l / ((2 * l + 1).doubleFactorial : ℕ)) := by positivity
        have q : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        dsimp only
        rw [pow_one]
        nlinarith

omit h in
lemma continuousOn_waveWeight (l : ℕ) : ContinuousOn (L.waveWeight l) (Ioi 0) := by
  have c1 : ContinuousOn (fun k : ℝ => L.farFactor l k * (k : ℂ)) (Ioi 0) :=
    (continuousOn_farFactor hR hD l).mul Complex.continuous_ofReal.continuousOn
  have c2 : ContinuousOn (fun _ : ℝ => (2 * l + 1 : ℂ) * Complex.I ^ l) (Ioi 0) := continuousOn_const
  exact c2.div c1 fun _ hk => mul_ne_zero (farFactor_ne_zero hR hD hk l) (Complex.ofReal_ne_zero.2 (ne_of_gt hk))

/-- The amplitudes without the direction are integrable. -/
lemma integrable_waveWeight (l : ℕ) : Integrable fun K => φ K * L.waveWeight l ‖K‖ :=
  h.integrable_mul (((continuousOn_waveWeight hR hD l).mono fun _ hk => h.pos.trans_le (mem_Icc.1 hk).1).comp
    continuous_norm.continuousOn fun K (hK : K ∈ shell k₁ k₂) => (hK : ‖K‖ ∈ Icc k₁ k₂))

omit hR hD in
lemma partWeight_eq_zero (l : ℕ) (n : Direction) {K : Space3} (hK : K ∉ shell k₁ k₂) : L.partWeight φ l n K = 0 := by
  rw [partWeight, h.range K hK, zero_mul, zero_mul]

omit hR hD h in
lemma abs_unit_le (n : Direction) (K : Space3) : |inner ℝ (n : Space3) (‖K‖⁻¹ • K)| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_direction, one_mul, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

lemma integrable_partWeight (l : ℕ) (n : Direction) : Integrable (L.partWeight φ l n) := by
  have m : Measurable fun K : Space3 => ((legendre l (inner ℝ (n : Space3) (‖K‖⁻¹ • K)) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((continuous_legendre l).measurable.comp (by fun_prop))
  refine ((integrable_waveWeight hR hD h l).norm).mono' ((integrable_waveWeight hR hD h l).aestronglyMeasurable.mul m.aestronglyMeasurable)
    (ae_of_all _ fun K => ?_)
  rw [partWeight, norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_legendre_le_one l (abs_unit_le n K))

/-- **The packet at the distance `r` is the sum of its partial waves**, with one bound for all directions. -/
lemma packet_ray {r : ℝ} (hr : L.core < r) (t : ℝ) : ∃ M : ℕ → ℝ, Summable M ∧
    (∀ l (n : Direction), ‖L.waveAt l (L.partWeight φ l n) c t r‖ ≤ M l) ∧
    ∀ n : Direction, r * L.packet φ c t (r • (n : Space3)) = ∑' l, L.waveAt l (L.partWeight φ l n) c t r := by
  obtain ⟨m, hm, hb⟩ := exists_waveWeight_bound hR hD h hr
  have hr0 := L.core_nonneg.trans_lt hr
  have hm0 : ∀ l, 0 ≤ m l := fun l => (norm_nonneg _).trans (hb l k₁ (left_mem_Icc.2 h.le))
  have b1 : ∀ l (n : Direction) K, ‖energyPhase c t ‖K‖ * (L.partWeight φ l n K * L.radial l ‖K‖ r)‖ ≤ m l * ‖φ K‖ := fun l n K => by
    rw [norm_mul, norm_energyPhase, one_mul]
    by_cases hK : K ∈ shell k₁ k₂
    · have e : L.partWeight φ l n K * L.radial l ‖K‖ r = φ K * (L.waveWeight l ‖K‖ * L.radial l ‖K‖ r) *
          (legendre l (inner ℝ (n : Space3) (‖K‖⁻¹ • K)) : ℝ) := by rw [partWeight]; ring
      rw [e, norm_mul, norm_mul, Complex.norm_real, mul_comm (m l)]
      exact (mul_le_of_le_one_right (by positivity) (abs_legendre_le_one l (abs_unit_le n K))).trans
        (mul_le_mul_of_nonneg_left (hb l _ hK) (norm_nonneg _))
    · rw [partWeight_eq_zero h l n hK, h.range K hK]; simp
  have cu : ∀ l, Continuous fun K : Space3 => (L.radial l ‖K‖ r : ℂ) := fun l => (continuous_radial_vector (L := L) l hr.le).1
  refine ⟨fun l => m l * ∫ K, ‖φ K‖, hm.mul_right _, fun l n => ?_, fun n => ?_⟩
  · dsimp only
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (h.integrable.norm.const_mul _) (ae_of_all _ fun K => b1 l n K)
  · have hs := hasSum_integral_of_dominated_convergence (μ := volume)
      (F := fun (l : ℕ) (K : Space3) => energyPhase c t ‖K‖ * (L.partWeight φ l n K * L.radial l ‖K‖ r))
      (f := fun K => r * (energyPhase c t ‖K‖ * (φ K * L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) (r • (n : Space3)))))
      (fun l K => m l * ‖φ K‖)
      (fun l => ((continuous_energyPhase c t).comp continuous_norm).aestronglyMeasurable.mul
        ((integrable_partWeight hR hD h l n).aestronglyMeasurable.mul (cu l).aestronglyMeasurable))
      (fun l => ae_of_all _ fun K => b1 l n K) (ae_of_all _ fun K => hm.mul_right _)
      (by simp only [tsum_mul_right]; exact h.integrable.norm.const_mul _)
      (ae_of_all _ fun K => by
        by_cases hK : K ∈ shell k₁ k₂
        · have hk0 := h.pos.trans_le (show k₁ ≤ ‖K‖ from hK.1)
          have s1 : Summable fun l => L.spaceTerm ‖K‖ (‖K‖⁻¹ • K) l (r • (n : Space3)) := by
            have : ∀ l, L.spaceTerm ‖K‖ (‖K‖⁻¹ • K) l (r • (n : Space3)) = (r : ℂ)⁻¹ *
                (L.waveWeight l ‖K‖ * (legendre l (inner ℝ (n : Space3) (‖K‖⁻¹ • K)) : ℝ) * L.radial l ‖K‖ r) := fun l => by
              rw [← spaceTerm_ray l ‖K‖ (‖K‖⁻¹ • K) n hr0, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hr0.ne'), one_mul]
            simp only [this]
            refine Summable.mul_left _ (.of_norm_bounded hm fun l => ?_)
            rw [mul_right_comm, norm_mul, Complex.norm_real]
            exact (mul_le_of_le_one_right (norm_nonneg _) (abs_legendre_le_one l (abs_unit_le n K))).trans (hb l _ hK)
          have s2 := (s1.hasSum.mul_left (r * (energyPhase c t ‖K‖ * φ K) : ℂ))
          have e1 : r * (energyPhase c t ‖K‖ * (φ K * L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) (r • (n : Space3)))) =
              r * (energyPhase c t ‖K‖ * φ K) * ∑' l, L.spaceTerm ‖K‖ (‖K‖⁻¹ • K) l (r • (n : Space3)) := by
            rw [waveInSpace]; ring
          rw [e1]
          refine s2.congr_fun fun l => ?_
          have e2 := spaceTerm_ray (L := L) l ‖K‖ (‖K‖⁻¹ • K) n hr0
          rw [partWeight]
          linear_combination (-(energyPhase c t ‖K‖ * φ K)) * e2
        · simp only [partWeight_eq_zero h _ n hK, h.range K hK, zero_mul, mul_zero]; exact hasSum_zero)
    rw [integral_const_mul] at hs
    exact hs.tsum_eq.symm

/-! ## C. All partial waves together -/

/-- A partial wave without its direction. -/
private lemma waveAt_partWeight (l : ℕ) {r : ℝ} (hr : L.core < r) (t : ℝ) : ∃ S : Space3 → ℂ, Integrable S ∧
    (∀ K ∉ shell k₁ k₂, S K = 0) ∧ ∀ n : Direction, L.waveAt l (L.partWeight φ l n) c t r =
      ∫ K, S K * (legendre l (inner ℝ (n : Space3) (‖K‖⁻¹ • K)) : ℝ) := by
  obtain ⟨m, -, hb⟩ := exists_waveWeight_bound hR hD h hr
  have cu := (continuous_radial_vector (L := L) l hr.le).1
  refine ⟨fun K => energyPhase c t ‖K‖ * (φ K * L.waveWeight l ‖K‖ * L.radial l ‖K‖ r), ?_, fun K hK => ?_, fun n => ?_⟩
  · refine (h.integrable.norm.const_mul (m l)).mono' (((continuous_energyPhase c t).comp continuous_norm).aestronglyMeasurable.mul
      ((integrable_waveWeight hR hD h l).aestronglyMeasurable.mul cu.aestronglyMeasurable)) (ae_of_all _ fun K => ?_)
    rw [norm_mul, norm_energyPhase, one_mul, mul_assoc, norm_mul, mul_comm (m l)]
    by_cases hK : K ∈ shell k₁ k₂
    · exact mul_le_mul_of_nonneg_left (hb l _ hK) (norm_nonneg _)
    · rw [h.range K hK]; simp
  · dsimp only; rw [h.range K hK]; simp
  · refine integral_congr_ae (ae_of_all _ fun K => ?_)
    dsimp only
    rw [partWeight]; ring

omit hR hD h in
private lemma continuous_legendre_unit (l : ℕ) (K : Space3) :
    Continuous fun n : Direction => ((legendre l (inner ℝ (n : Space3) (‖K‖⁻¹ • K)) : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp ((continuous_legendre l).comp (continuous_inner_direction _))

lemma continuous_waveAt_direction (l : ℕ) {r : ℝ} (hr : L.core < r) (t : ℝ) :
    Continuous fun n : Direction => L.waveAt l (L.partWeight φ l n) c t r := by
  obtain ⟨S, hS, -, e⟩ := waveAt_partWeight (c := c) hR hD h l hr t
  simp only [e]
  refine continuous_of_dominated (bound := fun K => ‖S K‖) (fun n => ?_) (fun n => ae_of_all _ fun K => ?_) hS.norm
    (ae_of_all _ fun K => continuous_const.mul (continuous_legendre_unit l K))
  · exact hS.aestronglyMeasurable.mul (Complex.measurable_ofReal.comp ((continuous_legendre l).measurable.comp
      (by fun_prop : Measurable fun K : Space3 => inner ℝ (n : Space3) (‖K‖⁻¹ • K)))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_legendre_le_one l (abs_unit_le n K))

/-- Two different partial waves of the packet have nothing in common at any distance. -/
lemma integral_waveAt_mul_conj {l m : ℕ} (hlm : l ≠ m) {r : ℝ} (hr : L.core < r) (t : ℝ) :
    ∫ n : Direction, L.waveAt l (L.partWeight φ l n) c t r * conj (L.waveAt m (L.partWeight φ m n) c t r) ∂solidAngle = 0 := by
  obtain ⟨S, hS, hS0, e⟩ := waveAt_partWeight (c := c) hR hD h l hr t
  obtain ⟨T, hT, hT0, e'⟩ := waveAt_partWeight (c := c) hR hD h m hr t
  obtain ⟨p, hp⟩ : ∃ p : ℕ → Direction → Space3 → ℝ, p = fun l (n : Direction) K => legendre l (inner ℝ (n : Space3) (‖K‖⁻¹ • K)) := ⟨_, rfl⟩
  have hp1 : ∀ l n K, |p l n K| ≤ 1 := fun l n K => by rw [hp]; exact abs_legendre_le_one l (abs_unit_le n K)
  have mp : ∀ l, Measurable fun y : Direction × Space3 => p l y.1 y.2 := fun l => by
    rw [hp]
    refine (continuous_legendre l).measurable.comp ?_
    exact (continuous_inner.measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
      (by fun_prop : Measurable fun y : Direction × Space3 => ‖y.2‖⁻¹ • y.2)))
  have e1 : ∀ n : Direction, L.waveAt l (L.partWeight φ l n) c t r * conj (L.waveAt m (L.partWeight φ m n) c t r) =
      ∫ z : Space3 × Space3, S z.1 * conj (T z.2) * ((p l n z.1 * p m n z.2 : ℝ) : ℂ) ∂(volume.prod volume) := fun n => by
    rw [e, e', ← integral_conj, ← integral_prod_mul (μ := (volume : Measure Space3)) (ν := (volume : Measure Space3))
      (fun K => S K * (legendre l (inner ℝ (n : Space3) (‖K‖⁻¹ • K)) : ℝ))
      fun K => conj (T K * (legendre m (inner ℝ (n : Space3) (‖K‖⁻¹ • K)) : ℝ))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [map_mul, Complex.conj_ofReal, hp]
    push_cast; ring
  simp only [e1]
  have iP : Integrable (fun z : Space3 × Space3 => S z.1 * conj (T z.2)) (volume.prod volume) :=
    hS.mul_prod ((LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 hT)
  have joint : Integrable (Function.uncurry fun (n : Direction) (z : Space3 × Space3) =>
      S z.1 * conj (T z.2) * ((p l n z.1 * p m n z.2 : ℝ) : ℂ)) (solidAngle.prod (volume.prod volume)) := by
    have m1 : Measurable fun y : Direction × (Space3 × Space3) => ((p l y.1 y.2.1 * p m y.1 y.2.2 : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (((mp l).comp (by fun_prop : Measurable fun y : Direction × (Space3 × Space3) => (y.1, y.2.1))).mul
        ((mp m).comp (by fun_prop : Measurable fun y : Direction × (Space3 × Space3) => (y.1, y.2.2))))
    refine (iP.norm.comp_snd solidAngle).mono' (iP.aestronglyMeasurable.comp_snd.mul m1.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_right (abs_nonneg _) (hp1 _ _ _)).trans (hp1 _ _ _))
  rw [integral_integral_swap joint]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  simp only [Pi.zero_apply]
  rw [integral_const_mul, integral_complex_ofReal]
  by_cases hz : z.1 ∈ shell k₁ k₂ ∧ z.2 ∈ shell k₁ k₂
  · have u : ∀ {K : Space3}, K ∈ shell k₁ k₂ → ∃ e : Direction, (e : Space3) = ‖K‖⁻¹ • K := fun {K} hK =>
      ⟨⟨‖K‖⁻¹ • K, mem_sphere_zero_iff_norm.2 (shell_facts h.pos hK).2⟩, rfl⟩
    obtain ⟨a, ha⟩ := u hz.1
    obtain ⟨b, hb⟩ := u hz.2
    simp only [hp, ← ha, ← hb]
    rw [integral_legendre_mul_of_ne hlm, Complex.ofReal_zero, mul_zero]
  · rcases not_and_or.1 hz with h1 | h1
    · rw [hS0 _ h1]; simp
    · rw [hT0 _ h1]; simp

/-- The partial waves are measurable in the distance and the direction together. -/
lemma aestronglyMeasurable_waveAt (l : ℕ) (t : ℝ) : AEStronglyMeasurable
    (fun y : ℝ × Direction => L.waveAt l (L.partWeight φ l y.2) c t y.1) ((volume.restrict (Ioi L.core)).prod solidAngle) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ → ℝ, v = fun k r => L.radial l k (max r L.core) := ⟨_, rfl⟩
  have mv : Measurable (Function.uncurry v) := measurable_uncurry_of_continuous_of_measurable (fun r => by
    rw [hv]; exact (continuous_radial_energy (L := L) l (le_max_right _ _)).1) fun k => by
    rw [hv]; exact ((continuous_radial_place (L := L) l k).comp (by fun_prop)).measurable
  have q1 : Measurable fun y : (ℝ × Direction) × Space3 => (v ‖y.2‖ y.1.1 : ℂ) := Complex.measurable_ofReal.comp
    (mv.comp (by fun_prop : Measurable fun y : (ℝ × Direction) × Space3 => (‖y.2‖, y.1.1)))
  have q2 : Measurable fun y : (ℝ × Direction) × Space3 =>
      ((legendre l (inner ℝ (y.1.2 : Space3) (‖y.2‖⁻¹ • y.2)) : ℝ) : ℂ) := by
    refine Complex.measurable_ofReal.comp ((continuous_legendre l).measurable.comp ?_)
    exact continuous_inner.measurable.comp ((measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).prodMk
      (by fun_prop : Measurable fun y : (ℝ × Direction) × Space3 => ‖y.2‖⁻¹ • y.2))
  have m1 : AEStronglyMeasurable (fun y : (ℝ × Direction) × Space3 => energyPhase c t ‖y.2‖ *
      (φ y.2 * L.waveWeight l ‖y.2‖ * (legendre l (inner ℝ (y.1.2 : Space3) (‖y.2‖⁻¹ • y.2)) : ℝ) * (v ‖y.2‖ y.1.1 : ℂ)))
      (((volume.restrict (Ioi L.core)).prod solidAngle).prod volume) :=
    ((continuous_energyPhase c t).comp (continuous_norm.comp continuous_snd)).aestronglyMeasurable.mul
      (((integrable_waveWeight hR hD h l).aestronglyMeasurable.comp_snd.mul q2.aestronglyMeasurable).mul q1.aestronglyMeasurable)
  refine m1.integral_prod_right'.congr ?_
  have hr : ∀ᵐ y : ℝ × Direction ∂((volume.restrict (Ioi L.core)).prod solidAngle), y.1 ∈ Ioi L.core :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hr] with y hy
  have hy : L.core < y.1 := hy
  simp only [waveAt, partWeight, hv, max_eq_left hy.le]

/-- The square of the exact packet over all of space, as a sum over its partial waves. -/
lemma integral_wholePacket_eq (t : ℝ) : ∫ x, ‖L.wholePacket φ c t x‖ ^ 2 =
    (∑' l, ∫⁻ n, ∫⁻ r in Ioi L.core, ‖L.waveAt l (L.partWeight φ l n) c t r‖ₑ ^ 2 ∂volume ∂solidAngle).toReal := by
  have hm := memLp_wholePacket (c := c) hR hD h t
  have hi : Integrable fun x => ‖L.wholePacket φ c t x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ENNReal, G = fun r => ∑' l, ∫⁻ n, ‖L.waveAt l (L.partWeight φ l n) c t r‖ₑ ^ 2 ∂solidAngle := ⟨_, rfl⟩
  have mw := fun l => (aestronglyMeasurable_waveAt (c := c) hR hD h l t).eNorm.pow_const 2
  -- at one distance
  have e1 : ∀ r, L.core < r → r ^ 2 • ∫ n : Direction, ‖L.wholePacket φ c t (r • (n : Space3))‖ ^ 2 ∂solidAngle = (G r).toReal ∧ G r < ⊤ := fun r hr => by
    have hr0 := L.core_nonneg.trans_lt hr
    obtain ⟨M, hM, hb, hsum⟩ := packet_ray (c := c) hR hD h hr t
    have cW := fun l => continuous_waveAt_direction (c := c) hR hD h l hr t
    have hP := lintegral_sq_tsum cW hb hM fun l m hlm => integral_waveAt_mul_conj hR hD h hlm hr t
    have cF : Continuous fun n : Direction => ∑' l, L.waveAt l (L.partWeight φ l n) c t r := continuous_tsum cW hM hb
    have iF : Integrable (fun n : Direction => ‖∑' l, L.waveAt l (L.partWeight φ l n) c t r‖ ^ 2) solidAngle :=
      integrable_direction (cF.norm.pow 2)
    have e2 : G r = ENNReal.ofReal (∫ n : Direction, ‖∑' l, L.waveAt l (L.partWeight φ l n) c t r‖ ^ 2 ∂solidAngle) := by
      rw [hG]
      dsimp only
      rw [← hP, ofReal_integral_eq_lintegral_ofReal iF (ae_of_all _ fun n => sq_nonneg _)]
      exact lintegral_congr fun n => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [e2]
    refine ⟨?_, ENNReal.ofReal_lt_top⟩
    rw [ENNReal.toReal_ofReal (integral_nonneg fun n => sq_nonneg _), smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    dsimp only
    have hx : r • (n : Space3) ∈ {x : Space3 | L.core < ‖x‖} := by rw [mem_ofPred_eq, norm_ray hr0]; exact hr
    rw [← hsum n, wholePacket, indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow]
  have mG : AEMeasurable G (volume.restrict (Ioi L.core)) := by
    rw [hG]
    exact AEMeasurable.tsum fun l => (mw l).lintegral_prod_right'
  have hsub : Ioi L.core ⊆ Ioi 0 := Ioi_subset_Ioi L.core_nonneg
  rw [integral_space_eq hi]
  have e3 : ∫ r in Ioi (0 : ℝ), r ^ 2 • ∫ n : Direction, ‖L.wholePacket φ c t (r • (n : Space3))‖ ^ 2 ∂solidAngle =
      ∫ r in Ioi L.core, (G r).toReal := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub fun r hr => ?_]
    · exact setIntegral_congr_fun measurableSet_Ioi fun r hr => (e1 r hr).1
    · have hr0 : 0 < r := hr.1
      have h1 : ∀ n : Direction, ‖L.wholePacket φ c t (r • (n : Space3))‖ ^ 2 = 0 := fun n => by
        have hx : r • (n : Space3) ∉ {x : Space3 | L.core < ‖x‖} := by rw [mem_ofPred_eq, norm_ray hr0]; exact hr.2
        rw [wholePacket, indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
      simp only [h1, integral_zero, smul_zero]
  rw [e3, integral_toReal mG (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using (e1 r hr).2), hG,
    lintegral_tsum fun l => (mw l).lintegral_prod_right']
  congr 1
  exact tsum_congr fun l => lintegral_lintegral_swap (mw l)

/-- **The number of atoms is the same at every time of the collision**: with a hard core and the whole tail,
`∫ |Ψ(x, t)|² d³x = (2π)³ ∫ |φ|²` for every `t`. -/
theorem integral_norm_sq_wholePacket (hc : 0 < c) (t : ℝ) :
    ∫ x, ‖L.wholePacket φ c t x‖ ^ 2 = (2 * Real.pi) ^ 3 * ∫ K, ‖φ K‖ ^ 2 := by
  have e : ∀ s, ∫ x, ‖L.wholePacket φ c s x‖ ^ 2 = ∫ x, ‖L.wholePacket φ c t x‖ ^ 2 := fun s => by
    rw [integral_wholePacket_eq hR hD h, integral_wholePacket_eq hR hD h]
    refine congrArg ENNReal.toReal (tsum_congr fun l => lintegral_congr fun n => ?_)
    exact lintegral_waveAt hR hD h.pos h.le l (integrable_partWeight hR hD h l n) (fun K hK => partWeight_eq_zero h l n hK) c s t
  have h1 := atoms_after hR hD h hc
  simp only [e] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- The difference of two packets is the packet of the difference. -/
lemma wholePacket_sub {χ : Space3 → ℂ} (h' : IsPacket k₁ k₂ χ) (t : ℝ) (x : Space3) :
    L.wholePacket (fun K => φ K - χ K) c t x = L.wholePacket φ c t x - L.wholePacket χ c t x := by
  by_cases hx : x ∈ {x : Space3 | L.core < ‖x‖}
  · have cW := continuousOn_waveInSpace_vector hR hD h hx
    simp only [wholePacket, indicator_of_mem hx, packet, superpose]
    rw [← integral_sub (h.integrable_phase cW) (h'.integrable_phase cW)]
    exact integral_congr_ae (ae_of_all _ fun K => by ring)
  · simp only [wholePacket, indicator_of_notMem hx, sub_zero]

/-- **Two packets stay as far apart as they start**, at every time of the collision. -/
theorem integral_norm_sq_wholePacket_sub {χ : Space3 → ℂ} (h' : IsPacket k₁ k₂ χ) (hc : 0 < c) (t : ℝ) :
    ∫ x, ‖L.wholePacket φ c t x - L.wholePacket χ c t x‖ ^ 2 = (2 * Real.pi) ^ 3 * ∫ K, ‖φ K - χ K‖ ^ 2 := by
  have hs : IsPacket k₁ k₂ fun K => φ K - χ K := ⟨h.pos, h.le, h.continuous.sub h'.continuous, fun K hK => by
    rw [h.range K hK, h'.range K hK, sub_zero]⟩
  rw [← integral_norm_sq_wholePacket hR hD hs hc t]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [wholePacket_sub hR hD h h'])

/-- **The packet at one time fixes the whole flight**: two packets that agree at one time have the same
momentum amplitudes, and so agree at all times. -/
theorem eq_of_wholePacket_eq {χ : Space3 → ℂ} (h' : IsPacket k₁ k₂ χ) (hc : 0 < c) {t : ℝ}
    (ht : L.wholePacket φ c t =ᵐ[volume] L.wholePacket χ c t) : φ = χ := by
  have h1 := integral_norm_sq_wholePacket_sub hR hD h h' hc t
  have h2 : ∫ x, ‖L.wholePacket φ c t x - L.wholePacket χ c t x‖ ^ 2 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ht] with x hx
    rw [hx, sub_self, norm_zero, zero_pow two_ne_zero, Pi.zero_apply]
  rw [h2] at h1
  have h3 : ∫ K, ‖φ K - χ K‖ ^ 2 = 0 := by
    have := Real.pi_pos
    exact (mul_eq_zero.1 h1.symm).resolve_left (by positivity)
  have hs : IsPacket k₁ k₂ fun K => φ K - χ K := ⟨h.pos, h.le, h.continuous.sub h'.continuous, fun K hK => by
    rw [h.range K hK, h'.range K hK, sub_zero]⟩
  have h4 := (integral_eq_zero_iff_of_nonneg (fun K => sq_nonneg _) hs.integrable_norm_sq).1 h3
  have h5 := (Continuous.ae_eq_iff_eq (volume : Measure Space3) (hs.continuous.norm.pow 2) continuous_zero).1 h4
  funext K
  have h6 := congrFun h5 K
  simp only [Pi.pow_apply, Pi.zero_apply] at h6
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6))

end LongTail

end PhyslibColdAtoms.Scattering
