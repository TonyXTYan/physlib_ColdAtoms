/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.AngularMomentum
import PhyslibColdAtoms.Scattering.SelectionEdge
import PhyslibColdAtoms.Scattering.SettledBell

/-!
# The wave of a pair after the collision of a smooth beam

## Overview

`FlightTime` asks four things of the wave of a pair: that it has a size, that it is steady (it hardly changes over a momentum `1/T`), that its atoms have a mean square velocity, and that few pairs
are near the edge of the selection. Here all four follow from the beam. The collision acts on the relative momentum alone. So a change of the total momentum changes the final wave exactly
as much as the beam, and a change of the relative momentum changes it by at most a constant times the slopes of the beam (`AngularMomentum`).

## Key results

* `SmoothBeam k₁ k₂ A F` : a beam of pairs with smooth packets for each total momentum, that changes smoothly with the total momentum too.
* `smoothBeam_product` : a product of a wave of the total momentum and a packet of the relative momentum is one.
* `LongTail.exists_steady_final` : **the final wave of a pair is steady**, `lam = C/T`.
* `LongTail.exists_wave_of_beam` : **all that `FlightTime` asks of the wave, from the beam and the shape of the selection.**

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on. The relative momenta of the beam have sizes from `k₁ > 0` to `k₂`. The selections have edges of finite area.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. Smooth packets -/

/-- **A smooth beam of pairs.** For each total momentum `P` it is a packet of relative momenta with sizes from `k₁` to `k₂`. `m P` bounds the packet, its two slopes along each ray and
its change between any two momenta. With the total momentum the beam changes by at most `A|a|` in the mean square, and `A` also bounds `m` and the mean square of the total momentum. -/
structure SmoothBeam (k₁ k₂ A : ℝ) (F : Space3 → SquareIntegrable) : Prop where
  nonneg : 0 ≤ A
  packets : ∃ (φ : Space3 → Space3 → ℂ) (h : ∀ P, IsPacket k₁ k₂ (φ P)) (m : Space3 → ℝ), (∀ P, F P = (h P).memLp.toLp (φ P)) ∧ (∀ P, RayBounds (m P) (φ P)) ∧
    (∀ P K K', ‖φ P K - φ P K'‖ ≤ m P * ‖K - K'‖) ∧ (∀ P, m P ≤ A) ∧ Integrable (fun P => m P ^ 2) ∧ ∫ P, m P ^ 2 ≤ A ^ 2
  centre : ∀ a, ∫⁻ P, ENNReal.ofReal (‖F (P - a) - F P‖ ^ 2) ≤ ENNReal.ofReal ((A * ‖a‖) ^ 2)
  moment : ∫⁻ P, ENNReal.ofReal ((‖P‖ * ‖F P‖) ^ 2) ≤ ENNReal.ofReal (A ^ 2)

/-- The size of a packet from its largest amplitude, and its change when it is moved. `v` is the volume of the shell. -/
lemma shell_bounds (k₁ k₂ : ℝ) : ∃ v, 0 ≤ v ∧ ∀ {θ : Space3 → ℂ} {B ℓ : ℝ} (h : IsPacket k₁ k₂ θ), 0 ≤ B → 0 ≤ ℓ → (∀ K, ‖θ K‖ ≤ B) → (∀ K K', ‖θ K - θ K'‖ ≤ ℓ * ‖K - K'‖) →
    ‖h.memLp.toLp θ‖ ≤ v * B ∧ ∀ b, ‖shift b (h.memLp.toLp θ) - h.memLp.toLp θ‖ ≤ v * (ℓ * ‖b‖) := by
  have fin : (volume : Measure Space3) (shell k₁ k₂) ≠ ∞ := (isCompact_shell k₁ k₂).measure_lt_top.ne
  have mS := (isClosed_shell k₁ k₂).measurableSet
  obtain ⟨w, hw⟩ : ∃ w, w = (volume : Measure Space3).real (shell k₁ k₂) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := hw ▸ measureReal_nonneg
  have ew : (volume : Measure Space3) (shell k₁ k₂) = ENNReal.ofReal w := by rw [hw]; exact (ENNReal.ofReal_toReal fin).symm
  refine ⟨Real.sqrt (2 * w), by positivity, fun {θ B ℓ} h B0 ℓ0 hB hℓ => ⟨?_, fun b => ?_⟩⟩
  · refine le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_) (by positivity)
    rw [ofReal_norm_sq_packet, mul_pow, Real.sq_sqrt (by positivity)]
    have pt : ∀ᵐ K : Space3, ‖h.memLp.toLp θ K‖ₑ ^ 2 ≤ (shell k₁ k₂).indicator (fun _ => ENNReal.ofReal (B ^ 2)) K := by
      filter_upwards [h.memLp.coeFn_toLp] with K hK
      rw [hK]
      by_cases hs : K ∈ shell k₁ k₂
      · rw [indicator_of_mem hs, enorm_sq_eq]; exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hB K) 2)
      · rw [h.range K hs]; simp
    refine (lintegral_mono_ae pt).trans ?_
    rw [lintegral_indicator_const mS, ew, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg w0 (sq_nonneg B)])
  · refine le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_) (by positivity)
    rw [ofReal_norm_sq_packet, mul_pow, Real.sq_sqrt (by positivity)]
    have mS' : MeasurableSet ((fun K : Space3 => K - b) ⁻¹' shell k₁ k₂) := mS.preimage (by fun_prop)
    have pt : ∀ᵐ K : Space3, ‖(shift b (h.memLp.toLp θ) - h.memLp.toLp θ : SquareIntegrable) K‖ₑ ^ 2 ≤ (shell k₁ k₂).indicator (fun _ => ENNReal.ofReal ((ℓ * ‖b‖) ^ 2)) K +
        ((fun K : Space3 => K - b) ⁻¹' shell k₁ k₂).indicator (fun _ => ENNReal.ofReal ((ℓ * ‖b‖) ^ 2)) K := by
      filter_upwards [h.memLp.coeFn_toLp, Lp.coeFn_sub (shift b (h.memLp.toLp θ)) (h.memLp.toLp θ), coeFn_shift_of_ae b h.memLp.coeFn_toLp] with K h1 h2 h3
      rw [h2, Pi.sub_apply, h1, h3]
      have le : ‖θ (K - b) - θ K‖ₑ ^ 2 ≤ ENNReal.ofReal ((ℓ * ‖b‖) ^ 2) := by
        rw [enorm_sq_eq]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((hℓ _ _).trans_eq ?_) 2)
        rw [sub_sub_cancel_left, norm_neg]
      by_cases hs : K ∈ shell k₁ k₂
      · rw [indicator_of_mem hs]; exact le.trans le_self_add
      by_cases hs' : K - b ∈ shell k₁ k₂
      · rw [indicator_of_mem (show K ∈ (fun K : Space3 => K - b) ⁻¹' shell k₁ k₂ from hs')]; exact le.trans le_add_self
      · rw [h.range K hs, h.range _ hs']; simp
    refine (lintegral_mono_ae pt).trans ?_
    rw [lintegral_add_left (measurable_const.indicator mS), lintegral_indicator_const mS, lintegral_indicator_const mS',
      (measurePreserving_shift b).measure_preimage mS.nullMeasurableSet, ew, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## B. From the momenta of both atoms to the total and the relative momentum -/

/-- Integrals over the momenta of both atoms, up to fixed ones, as integrals over the total and the relative momentum. -/
lemma lintegral_sites (M : TwoMasses) (a b : Space3) {g : Space3 × Space3 → ℝ≥0∞} (mg : Measurable g) :
    ∫⁻ κ : Both Space3 Space3, g (a + κ.fst, b + κ.snd) = ∫⁻ P : Space3, ∫⁻ K : Space3, g (M.μ₁ • P + K, M.μ₂ • P - K) := by
  have m : Measurable fun y => g (M.split y) := mg.comp (measurePreserving_split M).measurable
  rw [lintegral_both a b mg, ← (measurePreserving_split M).lintegral_comp mg, Measure.volume_eq_prod]
  exact lintegral_prod _ m.aemeasurable

lemma ofReal_add_sq_le (x y : ℝ) : ENNReal.ofReal ((x + y) ^ 2) ≤ 2 * ENNReal.ofReal (x ^ 2) + 2 * ENNReal.ofReal (y ^ 2) := by
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - y)])

/-- The square integral of a sum of a term with the total momentum and one with `m`. -/
lemma lintegral_add_sq_le {u m : Space3 → ℝ} {a b A : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (A0 : 0 ≤ A) (hu : ∫⁻ P, ENNReal.ofReal (u P ^ 2) ≤ ENNReal.ofReal (a ^ 2)) (im : Integrable fun P => m P ^ 2)
    (hm : ∫ P, m P ^ 2 ≤ A ^ 2) : ∫⁻ P, ENNReal.ofReal ((u P + b * m P) ^ 2) ≤ ENNReal.ofReal ((2 * (a + b * A)) ^ 2) := by
  have mm : AEMeasurable (fun P => 2 * ENNReal.ofReal ((b * m P) ^ 2)) (volume : Measure Space3) := by
    simp only [mul_pow]
    exact ((im.const_mul (b ^ 2)).aestronglyMeasurable.aemeasurable.ennreal_ofReal).const_mul 2
  refine (lintegral_mono fun P => ofReal_add_sq_le (u P) (b * m P)).trans ?_
  rw [lintegral_add_right' _ mm, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
  have h2 : ∫⁻ P, ENNReal.ofReal ((b * m P) ^ 2) ≤ ENNReal.ofReal ((b * A) ^ 2) := by
    simp only [mul_pow]
    rw [← ofReal_integral_eq_lintegral_ofReal (im.const_mul (b ^ 2)) (ae_of_all _ fun P => by positivity), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  refine (add_le_add (mul_le_mul_right hu 2) (mul_le_mul_right h2 2)).trans ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ a * (b * A) := by positivity
  nlinarith [sq_nonneg a, sq_nonneg (b * A)]

/-- **A product beam is smooth**: a wave `χ` of the total momentum with a slope in the mean square and a mean square momentum, times a smooth packet `φ` of the relative momentum. -/
theorem smoothBeam_product {k₁ k₂ a m : ℝ} {χ : Space3 → ℂ} (ha : 0 ≤ a) (mχ : Measurable χ) (hχ : ∀ P, ‖χ P‖ ≤ a) (sq : ∫⁻ P, ENNReal.ofReal (‖χ P‖ ^ 2) ≤ ENNReal.ofReal (a ^ 2))
    (slope : ∀ b, ∫⁻ P, ENNReal.ofReal (‖χ (P - b) - χ P‖ ^ 2) ≤ ENNReal.ofReal ((a * ‖b‖) ^ 2)) (mom : ∫⁻ P, ENNReal.ofReal ((‖P‖ * ‖χ P‖) ^ 2) ≤ ENNReal.ofReal (a ^ 2))
    {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ) (hφ : RayBounds m φ) (hl : ∀ K K', ‖φ K - φ K'‖ ≤ m * ‖K - K'‖) :
    SmoothBeam k₁ k₂ (a * (m + ‖h.memLp.toLp φ‖)) fun P => χ P • h.memLp.toLp φ := by
  have m0 : 0 ≤ m := (norm_nonneg _).trans (hφ.size 0)
  obtain ⟨n, hn⟩ : ∃ n, n = ‖h.memLp.toLp φ‖ := ⟨_, rfl⟩
  have n0 : 0 ≤ n := hn ▸ norm_nonneg _
  have pull : ∀ {u : Space3 → ℝ} {c : ℝ}, 0 ≤ c → ∫⁻ P, ENNReal.ofReal (u P ^ 2) ≤ ENNReal.ofReal (c ^ 2) → ∫⁻ P, ENNReal.ofReal ((u P * n) ^ 2) ≤ ENNReal.ofReal ((c * n) ^ 2) := fun {u c} c0 hu => by
    simp only [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_left hu _
  rw [← hn]
  refine ⟨by positivity, ⟨fun P K => χ P * φ K, fun P => ⟨h.pos, h.le, continuous_const.mul h.continuous, fun K hK => by change χ P * φ K = 0; rw [h.range K hK, mul_zero]⟩, fun P => ‖χ P‖ * m,
    fun P => ?_, fun P => ⟨fun e => contDiff_const.mul (hφ.smooth e), fun K => ?_, fun e r => ?_, fun e r => ?_⟩, fun P K K' => ?_, fun P => ?_, ?_, ?_⟩, fun b => ?_, ?_⟩
  · exact (MemLp.toLp_const_smul (χ P) h.memLp).symm
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hφ.size K) (norm_nonneg _)
  · rw [deriv_const_mul_field, norm_mul]; exact mul_le_mul_of_nonneg_left (hφ.slope e r) (norm_nonneg _)
  · have e1 : (deriv fun r : ℝ => χ P * φ (r • (e : Space3))) = fun r => χ P * deriv (fun r : ℝ => φ (r • (e : Space3))) r := funext fun r => by rw [deriv_const_mul_field]
    rw [e1, deriv_const_mul_field, norm_mul]; exact mul_le_mul_of_nonneg_left (hφ.slope₂ e r) (norm_nonneg _)
  · rw [← mul_sub, norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hl K K') (norm_nonneg _)
  · have := mul_le_mul_of_nonneg_right (hχ P) m0
    have : 0 ≤ a * n := by positivity
    linarith
  all_goals have iχ : Integrable fun P => ‖χ P‖ ^ 2 := ⟨(mχ.norm.pow_const 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]; exact sq.trans_lt ENNReal.ofReal_lt_top⟩
  · simp only [mul_pow]; exact iχ.mul_const _
  · simp only [mul_pow]
    rw [integral_mul_const]
    have e1 : ∫ P, ‖χ P‖ ^ 2 ≤ a ^ 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal iχ (ae_of_all _ fun _ => sq_nonneg _)] at sq
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg a)).1 sq
    have : m ^ 2 ≤ (m + n) ^ 2 := pow_le_pow_left₀ m0 (by linarith) 2
    exact mul_le_mul e1 this (sq_nonneg _) (sq_nonneg _)
  · simp only [← sub_smul, norm_smul, ← hn]
    refine (pull (by positivity) (slope b)).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2))
    have : 0 ≤ a * m * ‖b‖ := by positivity
    linarith
  · simp only [norm_smul, ← hn, ← mul_assoc]
    refine (pull ha mom).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2))
    have : 0 ≤ a * m := by positivity
    linarith

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
include hR hD

/-- What the collision of a smooth beam leaves, for each total momentum. -/
theorem exists_final_bounds (k₁ k₂ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {φ : Space3 → ℂ} {m : ℝ} (h : IsPacket k₁ k₂ φ), RayBounds m φ → (∀ K K', ‖φ K - φ K'‖ ≤ m * ‖K - K'‖) →
    ‖h.memLp.toLp φ‖ ≤ C * m ∧ (∀ᵐ K, ‖scatteringOperator hR hD (h.memLp.toLp φ) K‖ ≤ C * m ∧ (k₂ < ‖K‖ → scatteringOperator hR hD (h.memLp.toLp φ) K = 0)) ∧
      ∀ b, ‖shift b (scatteringOperator hR hD (h.memLp.toLp φ)) - scatteringOperator hR hD (h.memLp.toLp φ)‖ ≤ C * m * ‖b‖ := by
  obtain ⟨v, v0, hv⟩ := shell_bounds k₁ k₂
  obtain ⟨C₁, C₁0, h₁⟩ := exists_outMomenta_le hR hD k₁ k₂
  obtain ⟨C₂, C₂0, h₂⟩ := exists_outMomenta_lipschitz hR hD k₁ k₂
  refine ⟨v + C₁ + v * C₂, by positivity, fun {φ m} h hφ hl => ?_⟩
  have m0 : 0 ≤ m := (norm_nonneg _).trans (hφ.size 0)
  have out := isPacket_outMomenta hR hD h
  rw [scatteringOperator_toLp hR hD h]
  refine ⟨((hv h m0 m0 hφ.size hl).1).trans ?_, ?_, fun b => ?_⟩
  · have : 0 ≤ (C₁ + v * C₂) * m := by positivity
    linarith
  · filter_upwards [out.memLp.coeFn_toLp] with K hK
    rw [hK]
    refine ⟨(h₁ h hφ.size K).trans ?_, fun hk => out.range _ fun hs => absurd hs.2 (not_le.2 hk)⟩
    have : 0 ≤ (v + v * C₂) * m := by positivity
    linarith
  · refine ((hv out (B := C₁ * m) (ℓ := C₂ * m) (by positivity) (by positivity) (h₁ h hφ.size) (h₂ h hφ hl)).2 b).trans ?_
    have : 0 ≤ (v + C₁) * m * ‖b‖ := by positivity
    linarith

variable {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)

/-- **The final wave of a pair is steady.** Nothing is cut out of it here. -/
theorem exists_steady_final (k₁ k₂ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G) {A : ℝ},
    SmoothBeam k₁ k₂ A F → ∀ (p p' : Space3) (i : Fin 2 × Fin 2) {T : ℝ}, 0 < T → Steady T (C * A / T) ((memLp_near_final hR hD M hF2 hG p p' MeasurableSet.univ i).toLp _) := by
  obtain ⟨C, C0, hC⟩ := exists_final_bounds hR hD k₁ k₂
  refine ⟨4 * (1 + C), by positivity, fun {F} hF2 {G} hG {A} hF p p' i {T} hT η => ?_⟩
  obtain ⟨φ, h, m, e, hφ, hl, mA, im, bm⟩ := hF.packets
  have A0 := hF.nonneg
  obtain ⟨a, ha⟩ : ∃ a, a = T⁻¹ • η := ⟨_, rfl⟩
  obtain ⟨P', hP⟩ : ∃ P' : Space3, P' = a.fst + a.snd := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Space3, b = M.μ₂ • a.fst - M.μ₁ • a.snd := ⟨_, rfl⟩
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  obtain ⟨n1, n2⟩ := norm_total_offset_le M a
  rw [← hP] at n1; rw [← hb] at n2; rw [← ha]
  have goal : ‖shift a ((memLp_near_final hR hD M hF2 hG p p' MeasurableSet.univ i).toLp _) - (memLp_near_final hR hD M hF2 hG p p' MeasurableSet.univ i).toLp _‖ ≤ 4 * (1 + C) * A * ‖a‖ := by
    refine le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_) (by positivity)
    rw [ofReal_norm_sq_packet]
    obtain ⟨g, hg⟩ : ∃ g : Space3 × Space3 → ℝ≥0∞, g = fun y => ‖G (y.1 - a.fst) (y.2 - a.snd) - G y.1 y.2‖ₑ ^ 2 := ⟨_, rfl⟩
    have mG : Measurable fun y : Space3 × Space3 => G y.1 y.2 := hG.measurable
    have mg : Measurable g := by
      rw [hg]; exact ((mG.comp (by fun_prop : Measurable fun y : Space3 × Space3 => (y.1 - a.fst, y.2 - a.snd))).sub mG).eNorm.pow_const 2
    have near : ∀ κ, nearSelected p p' univ G i κ = G (site p p' i.1 + κ.fst) (-site p p' i.2 + κ.snd) := fun κ => near_of_mem G i (mem_univ _)
    have e1 : ∫⁻ κ, ‖(shift a ((memLp_near_final hR hD M hF2 hG p p' MeasurableSet.univ i).toLp _) - (memLp_near_final hR hD M hF2 hG p p' MeasurableSet.univ i).toLp _ :
        Packet (Both Space3 Space3)) κ‖ₑ ^ 2 = ∫⁻ κ : Both Space3 Space3, g (site p p' i.1 + κ.fst, -site p p' i.2 + κ.snd) := by
      refine lintegral_congr_ae ?_
      have c := (memLp_near_final hR hD M hF2 hG p p' MeasurableSet.univ i).coeFn_toLp
      filter_upwards [c, coeFn_shift_of_ae a c, Lp.coeFn_sub (shift a ((memLp_near_final hR hD M hF2 hG p p' MeasurableSet.univ i).toLp _))
        ((memLp_near_final hR hD M hF2 hG p p' MeasurableSet.univ i).toLp _)] with κ s1 s2 s3
      rw [s3, Pi.sub_apply, s1, s2, near, near, hg]
      simp only
      rw [add_sub_assoc, add_sub_assoc]; rfl
    rw [e1, lintegral_sites M _ _ mg]
    have slice : ∀ P : Space3, ∫⁻ K : Space3, g (M.μ₁ • P + K, M.μ₂ • P - K) ≤ ENNReal.ofReal ((‖F (P - P') - F P‖ + C * ‖b‖ * m P) ^ 2) := fun P => by
      obtain ⟨S, hS⟩ : ∃ S, S = scatteringOperator hR hD := ⟨_, rfl⟩
      have e2 : ∫⁻ K : Space3, g (M.μ₁ • P + K, M.μ₂ • P - K) = ENNReal.ofReal (‖shift b (S (F (P - P'))) - S (F P)‖ ^ 2) := by
        rw [ofReal_norm_sq_packet]
        refine lintegral_congr_ae ?_
        filter_upwards [hG.ae P, (measurePreserving_shift b).quasiMeasurePreserving.ae (hG.ae (P - P')), coeFn_shift b (S (F (P - P'))), Lp.coeFn_sub (shift b (S (F (P - P')))) (S (F P))] with K s1 s2 s3 s4
        have q1 : M.μ₁ • P + K - a.fst = M.μ₁ • (P - P') + (K - b) := by rw [hP, hb, h3]; module
        have q2 : M.μ₂ • P - K - a.snd = M.μ₂ • (P - P') - (K - b) := by rw [hP, hb, h3]; module
        rw [hg]
        simp only
        rw [q1, q2, s2, s1, s4, Pi.sub_apply, s3, hS]
      rw [e2]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      have e3 : shift b (S (F (P - P'))) - S (F P) = shift b (S (F (P - P')) - S (F P)) + (shift b (S (F P)) - S (F P)) := by rw [shift_sub]; abel
      rw [e3]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_shift, ← map_sub, LinearIsometryEquiv.norm_map]
      · rw [hS, e P]
        exact ((hC (h P) (hφ P) (hl P)).2.2 b).trans_eq (by ring)
    refine (lintegral_mono slice).trans ((lintegral_add_sq_le (by positivity) (by positivity) A0 (hF.centre P') im bm).trans (ENNReal.ofReal_le_ofReal ?_))
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc _ ≤ 2 * (A * (2 * ‖a‖) + C * (2 * ‖a‖) * A) := by gcongr
      _ = _ := by ring
  refine goal.trans ?_
  rw [ha, norm_smul, Real.norm_of_nonneg (by positivity)]
  have q : 0 ≤ 4 * (1 + C) * A / T := by positivity
  calc _ = 4 * (1 + C) * A / T * ‖η‖ := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := by nlinarith

/-! ## C. Size, velocity and edge -/

/-- The final amplitudes are bounded, and the relative momenta have sizes of at most `k₂`. -/
theorem exists_ae_final_le (k₁ k₂ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {F : Space3 → SquareIntegrable} {G : Space3 → Space3 → ℂ}, IsFinal hR hD M F G → ∀ {A : ℝ}, SmoothBeam k₁ k₂ A F → ∀ a b : Space3,
    ∀ᵐ κ : Both Space3 Space3, ‖G (a + κ.fst) (b + κ.snd)‖ ≤ C * A ∧ (k₂ < ‖M.μ₂ • (a + κ.fst) - M.μ₁ • (b + κ.snd)‖ → G (a + κ.fst) (b + κ.snd) = 0) := by
  classical
  obtain ⟨C, C0, hC⟩ := exists_final_bounds hR hD k₁ k₂
  refine ⟨C, C0, fun {F G} hG {A} hF a b => ?_⟩
  obtain ⟨φ, h, m, e, hφ, hl, mA, im, bm⟩ := hF.packets
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  obtain ⟨X, hX⟩ : ∃ X : Set (Space3 × Space3), X = {y | ‖G y.1 y.2‖ ≤ C * A ∧ (k₂ < ‖M.μ₂ • y.1 - M.μ₁ • y.2‖ → G y.1 y.2 = 0)} := ⟨_, rfl⟩
  have mG : Measurable fun y : Space3 × Space3 => G y.1 y.2 := hG.measurable
  have mX : MeasurableSet X := by
    have a1 : MeasurableSet {y : Space3 × Space3 | ‖G y.1 y.2‖ ≤ C * A} := measurableSet_le mG.norm measurable_const
    have a2 : MeasurableSet {y : Space3 × Space3 | k₂ < ‖M.μ₂ • y.1 - M.μ₁ • y.2‖} := measurableSet_lt measurable_const (by fun_prop)
    have a3 : MeasurableSet {y : Space3 × Space3 | G y.1 y.2 = 0} := mG (measurableSet_singleton 0)
    rw [hX]; exact a1.inter (a2.imp a3)
  have mg : Measurable (Xᶜ.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator mX.compl
  have z : ∫⁻ κ : Both Space3 Space3, Xᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (a + κ.fst, b + κ.snd) = 0 := by
    rw [lintegral_sites M a b mg]
    refine (lintegral_congr fun P => ?_).trans lintegral_zero
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have q := (hC (h P) (hφ P) (hl P)).2.1
    rw [← e P] at q
    filter_upwards [hG.ae P, q] with K s1 s2
    refine indicator_of_notMem (notMem_compl_iff.2 ?_) _
    rw [hX]
    simp only [mem_ofPred_eq]
    have e2 : M.μ₂ • (M.μ₁ • P + K) - M.μ₁ • (M.μ₂ • P - K) = K := by rw [h3]; module
    rw [s1, e2]
    exact ⟨s2.1.trans (mul_le_mul_of_nonneg_left (mA P) C0), s2.2⟩
  obtain ⟨m1, m2⟩ := measurable_both (S₁ := Space3) (S₂ := Space3)
  have mc : Measurable fun κ : Both Space3 Space3 => Xᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (a + κ.fst, b + κ.snd) :=
    mg.comp ((measurable_const.add m1).prodMk (measurable_const.add m2))
  filter_upwards [(lintegral_eq_zero_iff mc).1 z] with κ hκ
  by_contra hn
  have hm : ((a + κ.fst, b + κ.snd) : Space3 × Space3) ∈ Xᶜ := fun hx => hn (by rw [hX] at hx; exact hx)
  rw [indicator_of_mem hm] at hκ
  exact one_ne_zero hκ

include hG in
/-- A weight that depends on the total momentum. -/
lemma lintegral_weight (a b : Space3) {w : Space3 → ℝ} (mw : Measurable w) :
    ∫⁻ κ : Both Space3 Space3, ENNReal.ofReal ((w ((a + κ.fst) + (b + κ.snd)) * ‖G (a + κ.fst) (b + κ.snd)‖) ^ 2) = ∫⁻ P, ENNReal.ofReal ((w P * ‖F P‖) ^ 2) := by
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  have mG : Measurable fun y : Space3 × Space3 => G y.1 y.2 := hG.measurable
  have mg : Measurable fun y : Space3 × Space3 => ENNReal.ofReal ((w (y.1 + y.2) * ‖G y.1 y.2‖) ^ 2) :=
    (((mw.comp (by fun_prop : Measurable fun y : Space3 × Space3 => y.1 + y.2)).mul mG.norm).pow_const 2).ennreal_ofReal
  rw [lintegral_sites M a b mg]
  refine lintegral_congr fun P => ?_
  have e1 : ∀ K : Space3, M.μ₁ • P + K + (M.μ₂ • P - K) = P := fun K => by rw [h3]; module
  simp only [e1]
  have e2 : ∀ᵐ K : Space3, ENNReal.ofReal ((w P * ‖G (M.μ₁ • P + K) (M.μ₂ • P - K)‖) ^ 2) = ENNReal.ofReal (w P ^ 2) * ‖scatteringOperator hR hD (F P) K‖ₑ ^ 2 := by
    filter_upwards [hG.ae P] with K hK
    rw [hK, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), enorm_sq_eq]
  rw [lintegral_congr_ae e2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_norm_sq_packet, LinearIsometryEquiv.norm_map, ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]

omit hR hD in
/-- The velocities of the two atoms from their total and relative momentum. -/
lemma norm_pairVelocity_le (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ) (i k : Fin 2 × Fin 2) (κ : Both Space3 Space3) :
    ‖pairVelocity (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) k κ‖ ≤ 2 * (M.ħ / (2 * M.m₁) + M.ħ / (2 * M.m₂)) * (2 * (‖p‖ + ‖p'‖) +
      ‖(site p p' i.1 + κ.fst) + (-site p p' i.2 + κ.snd)‖ + ‖M.μ₂ • (site p p' i.1 + κ.fst) - M.μ₁ • (-site p p' i.2 + κ.snd)‖) := by
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  obtain ⟨m0, m1, n0, n1⟩ := M.μ_le
  have c1 : 0 < M.ħ / (2 * M.m₁) := by have := M.ħ_pos; have := M.m₁_pos; positivity
  have c2 : 0 < M.ħ / (2 * M.m₂) := by have := M.ħ_pos; have := M.m₂_pos; positivity
  obtain ⟨y₁, h1⟩ : ∃ y₁, y₁ = site p p' i.1 + κ.fst := ⟨_, rfl⟩
  obtain ⟨y₂, h2⟩ : ∃ y₂, y₂ = -site p p' i.2 + κ.snd := ⟨_, rfl⟩
  rw [← h1, ← h2]
  have b1 : ‖y₁‖ ≤ ‖y₁ + y₂‖ + ‖M.μ₂ • y₁ - M.μ₁ • y₂‖ := by
    have e : y₁ = M.μ₁ • (y₁ + y₂) + (M.μ₂ • y₁ - M.μ₁ • y₂) := by rw [h3]; module
    conv_lhs => rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_of_nonneg m0]; exact mul_le_of_le_one_left (norm_nonneg _) m1
  have b2 : ‖y₂‖ ≤ ‖y₁ + y₂‖ + ‖M.μ₂ • y₁ - M.μ₁ • y₂‖ := by
    have e : y₂ = M.μ₂ • (y₁ + y₂) - (M.μ₂ • y₁ - M.μ₁ • y₂) := by rw [h3]; module
    conv_lhs => rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_of_nonneg n0]; exact mul_le_of_le_one_left (norm_nonneg _) n1
  have st : ∀ j : Fin 2, ‖site p p' j‖ ≤ ‖p‖ + ‖p'‖ := fun j => by
    fin_cases j
    · exact le_add_of_nonneg_right (norm_nonneg p')
    · exact le_add_of_nonneg_left (norm_nonneg p)
  have v1 : ‖(B.flying₁ M P₀ p p' T₁).velocity k.1 κ.fst‖ ≤ 2 * (M.ħ / (2 * M.m₁)) * (2 * (‖p‖ + ‖p'‖) + ‖y₁ + y₂‖ + ‖M.μ₂ • y₁ - M.μ₁ • y₂‖) := by
    have e : (B.flying₁ M P₀ p p' T₁).velocity k.1 κ.fst = (2 * (M.ħ / (2 * M.m₁))) • (y₁ + (site p p' k.1 - site p p' i.1)) := by
      change (2 * (M.ħ / (2 * M.m₁))) • (κ.fst + site p p' k.1) = _
      rw [h1]; congr 1; abel
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    have := (norm_sub_le (site p p' k.1) (site p p' i.1)).trans (add_le_add (st _) (st _))
    linarith
  have v2 : ‖(B.flying₂ M P₀ p p' T₂).velocity k.2 κ.snd‖ ≤ 2 * (M.ħ / (2 * M.m₂)) * (2 * (‖p‖ + ‖p'‖) + ‖y₁ + y₂‖ + ‖M.μ₂ • y₁ - M.μ₁ • y₂‖) := by
    have e : (B.flying₂ M P₀ p p' T₂).velocity k.2 κ.snd = (2 * (M.ħ / (2 * M.m₂))) • (y₂ - (site p p' k.2 - site p p' i.2)) := by
      have s2 : ∀ j : Fin 2, (B.flying₂ M P₀ p p' T₂).site j = -site p p' j := fun j => by fin_cases j <;> rfl
      change (2 * (M.ħ / (2 * M.m₂))) • (κ.snd + (B.flying₂ M P₀ p p' T₂).site k.2) = _
      rw [h2, s2]; congr 1; abel
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
    have := (norm_sub_le (site p p' k.2) (site p p' i.2)).trans (add_le_add (st _) (st _))
    linarith
  have both : ∀ u v : Space3, ‖(WithLp.toLp 2 (u, v) : Both Space3 Space3)‖ ≤ ‖u‖ + ‖v‖ := fun u v => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ _
    nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  exact (both _ _).trans ((add_le_add v1 v2).trans (le_of_eq (by ring)))

/-- **All that `FlightTime` asks of the wave of a pair, from the beam.** The selections `E` of the four states before the pulses and `S` of the counts have edges of finite area. `lam` and `e` fall like
`1/√t`, because the wave is cut off at sharp edges. -/
theorem exists_wave_of_beam {k₁ k₂ A : ℝ} (hF : SmoothBeam k₁ k₂ A F) (K : FlightNumbers) (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)}
    (mE : ∀ i, MeasurableSet (E i)) {S : Set (Both Space3 Space3)} (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β) (aE : ∀ i, EdgeArea (bothIn (E i)) β) (aS : EdgeArea S β) :
    ∃ N V c, 0 < N ∧ 0 ≤ c ∧ ∀ {t : ℝ}, 1 ≤ t → FlightNumbers.Wave { K with N := N, V := V } (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) S t (c / Real.sqrt t) (c / Real.sqrt t)
      fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _ := by
  obtain ⟨C, C0, hC⟩ := exists_final_bounds hR hD k₁ k₂
  obtain ⟨C₁, C₁0, h₁⟩ := exists_ae_final_le hR hD M k₁ k₂
  obtain ⟨C₂, C₂0, h₂⟩ := exists_steady_final hR hD M k₁ k₂
  obtain ⟨φ, h, m, e, hφ, hl, mA, im, bm⟩ := hF.packets
  have A0 := hF.nonneg
  have m0 : ∀ P, 0 ≤ m P := fun P => (norm_nonneg _).trans ((hφ P).size 0)
  have nF : ∀ P, ‖F P‖ ≤ C * m P := fun P => by rw [e P]; exact (hC (h P) (hφ P) (hl P)).1
  have k0 : 0 ≤ k₂ := (h 0).pos.le.trans (h 0).le
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * (M.ħ / (2 * M.m₁) + M.ħ / (2 * M.m₂)) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by have := M.ħ_pos; have := M.m₁_pos; have := M.m₂_pos; rw [hw]; positivity
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * (‖p‖ + ‖p'‖) + k₂ := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  -- the pairs before anything is cut out
  obtain ⟨g, hg⟩ : ∃ g : Fin 2 × Fin 2 → Packet (Both Space3 Space3), g = fun i => (memLp_near_final hR hD M hF2 hG p p' MeasurableSet.univ i).toLp _ := ⟨_, rfl⟩
  have cg : ∀ i, g i =ᵐ[volume] fun κ => G (site p p' i.1 + κ.fst) (-site p p' i.2 + κ.snd) := fun i => by
    rw [hg]
    exact (memLp_near_final hR hD M hF2 hG p p' MeasurableSet.univ i).coeFn_toLp.trans (ae_of_all _ fun κ => near_of_mem G i (mem_univ _))
  obtain ⟨f, hf⟩ : ∃ f : Fin 2 × Fin 2 → Packet (Both Space3 Space3), f = fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _ := ⟨_, rfl⟩
  have fg : ∀ i, f i = Scattering.mult (chosen (bothIn (E i))) (g i) := fun i => by
    refine Lp.ext ?_
    have c : f i =ᵐ[volume] nearSelected p p' (E i) G i := by rw [hf]; exact (memLp_near_final hR hD M hF2 hG p p' (mE i) i).coeFn_toLp
    filter_upwards [c, coeFn_mult (tame_chosen (measurableSet_bothIn (mE i))) (g i), cg i] with κ s1 s2 s3
    rw [s1, s2, s3]
    by_cases hκ : κ ∈ bothIn (E i)
    · rw [near_of_mem G i hκ, chosen, indicator_of_mem hκ, one_mul]
    · rw [near_of_notMem G i hκ, chosen, indicator_of_notMem hκ, zero_mul]
  have fle : ∀ i, ∀ᵐ κ, ‖f i κ‖ ≤ ‖g i κ‖ := fun i => by
    rw [fg i]
    filter_upwards [coeFn_mult (tame_chosen (measurableSet_bothIn (mE i))) (g i)] with κ s
    rw [s, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_chosen_le _ _)
  have ge : ∀ i, ∀ᵐ κ, ‖g i κ‖ ≤ C₁ * A := fun i => by
    filter_upwards [cg i, h₁ hG hF (site p p' i.1) (-site p p' i.2)] with κ s1 s2
    rw [s1]; exact s2.1
  -- integrals with a weight
  have weigh : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → ∀ i : Fin 2 × Fin 2, ∫⁻ κ : Both Space3 Space3, ENNReal.ofReal (((a * ‖(site p p' i.1 + κ.fst) + (-site p p' i.2 + κ.snd)‖ + b) *
      ‖G (site p p' i.1 + κ.fst) (-site p p' i.2 + κ.snd)‖) ^ 2) ≤ ENNReal.ofReal ((2 * (a * A + b * C * A)) ^ 2) := fun {a b} a0 b0 i => by
    rw [lintegral_weight hR hD M hG _ _ (w := fun P => a * ‖P‖ + b) (by fun_prop)]
    have u : ∫⁻ P, ENNReal.ofReal ((a * (‖P‖ * ‖F P‖)) ^ 2) ≤ ENNReal.ofReal ((a * A) ^ 2) := by
      simp only [mul_pow a]
      simp only [ENNReal.ofReal_mul (sq_nonneg a)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right hF.moment _
    refine (lintegral_mono fun P => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2)).trans (lintegral_add_sq_le (u := fun P => a * (‖P‖ * ‖F P‖)) (b := b * C) (by positivity) (by positivity) A0 u im bm)
    have := mul_le_mul_of_nonneg_left (nF P) b0
    linarith
  have size : ∀ i, ‖g i‖ ≤ 2 * (C * A) := fun i => by
    refine le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_) (by positivity)
    rw [ofReal_norm_sq_packet]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) ((weigh le_rfl zero_le_one i).trans (le_of_eq (by ring_nf)))
    filter_upwards [cg i] with κ s
    rw [s, enorm_sq_eq]; ring_nf
  have spread : ∀ i k, Spread (pairVelocity (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) k) (2 * (w * A + w * d * C * A)) (g i) := fun i k => by
    obtain ⟨m1, m2⟩ := measurable_both (S₁ := Space3) (S₂ := Space3)
    have mG : Measurable fun κ : Both Space3 Space3 => G (site p p' i.1 + κ.fst) (-site p p' i.2 + κ.snd) :=
      (hG.measurable : Measurable fun y : Space3 × Space3 => G y.1 y.2).comp ((measurable_const.add m1).prodMk (measurable_const.add m2))
    obtain ⟨q, hq⟩ : ∃ q : Both Space3 Space3 → ℝ, q = fun κ => (w * ‖(site p p' i.1 + κ.fst) + (-site p p' i.2 + κ.snd)‖ + w * d) * ‖G (site p p' i.1 + κ.fst) (-site p p' i.2 + κ.snd)‖ := ⟨_, rfl⟩
    have mq : Measurable q := by rw [hq]; exact ((((measurable_const.add m1).add (measurable_const.add m2)).norm.const_mul w).add_const _).mul mG.norm
    have q0 : ∀ κ, 0 ≤ q κ := fun κ => by rw [hq]; positivity
    have b := weigh w0 (mul_nonneg w0 d0) i
    have nq : ∀ κ, ‖((q κ : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (q κ ^ 2) := fun κ => by rw [enorm_sq_eq, Complex.norm_real, Real.norm_of_nonneg (q0 κ)]
    have mem : MemLp (fun κ => ((q κ : ℝ) : ℂ)) 2 (volume : Measure (Both Space3 Space3)) := by
      refine (memLp_two_iff_integrable_sq_norm (Complex.measurable_ofReal.comp mq).aestronglyMeasurable).2 ⟨((Complex.measurable_ofReal.comp mq).norm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun κ => ?_)) (b.trans_lt ENNReal.ofReal_lt_top)
      rw [← enorm_sq_eq, Function.comp_apply, nq, hq]
    refine ⟨mem.toLp _, ?_, ?_⟩
    · refine le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_) (by positivity)
      rw [ofReal_norm_sq_packet]
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) b
      filter_upwards [mem.coeFn_toLp] with κ s
      rw [s, nq, hq]
    · filter_upwards [mem.coeFn_toLp, cg i, h₁ hG hF (site p p' i.1) (-site p p' i.2)] with κ s1 s2 s3
      rw [s1, s2, Complex.norm_real, Real.norm_of_nonneg (q0 κ), hq]
      by_cases hk : k₂ < ‖M.μ₂ • (site p p' i.1 + κ.fst) - M.μ₁ • (-site p p' i.2 + κ.snd)‖
      · simp only [s3.2 hk, norm_zero, mul_zero, le_refl]
      · refine mul_le_mul_of_nonneg_right ((norm_pairVelocity_le M B P₀ p p' T₁ T₂ i k κ).trans ?_) (norm_nonneg _)
        rw [← hw, hd]
        have := mul_le_mul_of_nonneg_left (not_lt.1 hk) w0
        linarith
  -- all together
  obtain ⟨a, ha⟩ : ∃ a, a = (C₁ * A) ^ 2 * β := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  refine ⟨2 * (C * A) + 1, 2 * (w * A + w * d * C * A), C₂ * A + Real.sqrt a + a, by positivity, by positivity, fun {t} ht => ?_⟩
  have t0 : 0 < t := by linarith
  have s1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.2 ht
  have s0 : 0 < Real.sqrt t := by linarith
  have st : Real.sqrt t ≤ t := by
    have := Real.mul_self_sqrt t0.le
    nlinarith
  rw [← hf]
  have edgeE := fun i => (aE i).edge (measurableSet_bothIn (mE i)) hβ t0 (ge i)
  refine ⟨fun i => ?_, fun i η => ?_, fun i k => ?_, fun i η => ?_⟩
  · rw [fg i]
    refine (norm_mult_le (tame_chosen (measurableSet_bothIn (mE i))).meas (fun κ => norm_chosen_le _ κ) _).trans ?_
    rw [one_mul]; exact (size i).trans (by linarith)
  · rw [fg i]
    have b := (show Steady t (C₂ * A / t) (g i) by rw [hg]; exact h₂ hF2 hG hF p p' i t0).cut (measurableSet_bothIn (mE i)) (edgeE i) η
    refine b.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [← ha, Real.sqrt_div a0, add_div, add_div]
    have b1 : C₂ * A / t ≤ C₂ * A / Real.sqrt t := by gcongr
    have b2 : 0 ≤ a / Real.sqrt t := by positivity
    linarith
  · rw [fg i]
    exact (spread i k).mult (tame_chosen (measurableSet_bothIn (mE i))).meas fun κ => norm_chosen_le _ κ
  · have b := aS.edge mS hβ t0 (f := f i) (B := C₁ * A) (by filter_upwards [fle i, ge i] with κ s1 s2 using s1.trans s2) η
    refine b.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [← ha]
    have : 0 ≤ C₂ * A + Real.sqrt a := by positivity
    calc a / t ≤ a / Real.sqrt t := by gcongr
      _ ≤ _ := by gcongr; linarith

end LongTail

end PhyslibColdAtoms.Scattering
