/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.EnergyAverage
import PhyslibColdAtoms.Scattering.WavesOfARange

/-!
# A colliding wave packet

## Overview

A packet of relative motion of two atoms is a sum of the exact scattering waves `ψ_K` of all wave
vectors `K`, each with an amplitude `φ(K)` and the phase of its energy,
`Ψ(x, t) = ∫ φ(K) ψ_K(x) e^{-ic|K|²t} dK` with `c = ħ/2m_r`. Each `ψ_K` is a plane wave, an outgoing wave
`f e^{ikr}/r` and a rest, and so is the packet. At late and at early times the energies of the rest
average out, and only the free packet and the scattered one are left.

## Key results

* `IsPacket`, `LongTail.packet`, `freePacket`, `LongTail.scatteredPacket` : the packets.
* `LongTail.packet_eq` : the colliding packet is the free one, the scattered one and a rest.
* `LongTail.tendsto_rest` : **the rest disappears**, `∫ |Ψ - Ψ_free - Ψ_scattered|² → 0` beyond the core.

## Hypotheses

The potential is that of `LongTail`: a core with the wave zero on it, a bounded potential that may
jump, and `|U| ≤ D/r⁶` from some distance on. The amplitudes `φ` are continuous and zero except for
wave numbers from `k₁ > 0` to `k₂`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology

/-- The wave vectors with lengths from `k₁` to `k₂`. -/
def shell (k₁ k₂ : ℝ) : Set Space3 := {K | ‖K‖ ∈ Icc k₁ k₂}

lemma isClosed_shell (k₁ k₂ : ℝ) : IsClosed (shell k₁ k₂) := isClosed_Icc.preimage continuous_norm

lemma isCompact_shell (k₁ k₂ : ℝ) : IsCompact (shell k₁ k₂) :=
  (isCompact_closedBall (0 : Space3) k₂).of_isClosed_subset (isClosed_shell k₁ k₂) fun K hK => by
    rw [mem_closedBall_zero_iff]; exact hK.2

/-- **A packet of relative motion**: `φ(K)` is the amplitude of the wave vector `K`, continuous, and
zero except for lengths from `k₁ > 0` to `k₂`. -/
structure IsPacket (k₁ k₂ : ℝ) (φ : Space3 → ℂ) : Prop where
  pos : 0 < k₁
  le : k₁ ≤ k₂
  continuous : Continuous φ
  range : ∀ K, K ∉ shell k₁ k₂ → φ K = 0

/-- The waves `w_K` with the amplitudes `φ(K)`, each with the phase of its energy after the time `t`. -/
noncomputable def superpose (φ : Space3 → ℂ) (c t : ℝ) (w : Space3 → ℂ) : ℂ :=
  ∫ K, energyPhase c t ‖K‖ * (φ K * w K)

namespace IsPacket

variable {k₁ k₂ c t : ℝ} {φ w v : Space3 → ℂ} (h : IsPacket k₁ k₂ φ)
include h

lemma integrable : Integrable φ :=
  h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_shell k₁ k₂) h.range)

lemma integrable_mul (hw : ContinuousOn w (shell k₁ k₂)) : Integrable fun K => φ K * w K := by
  have h1 : IntegrableOn (fun K => φ K * w K) (shell k₁ k₂) :=
    (h.continuous.continuousOn.mul hw).integrableOn_compact (isCompact_shell k₁ k₂)
  refine (integrableOn_iff_integrable_of_support_subset fun K hK => ?_).1 h1
  by_contra hn
  exact hK (by simp only [h.range K hn, zero_mul])

lemma integrable_phase (hw : ContinuousOn w (shell k₁ k₂)) :
    Integrable fun K => energyPhase c t ‖K‖ * (φ K * w K) :=
  (h.integrable_mul hw).bdd_mul ((continuous_energyPhase c t).comp continuous_norm).aestronglyMeasurable
    (ae_of_all _ fun K => (norm_energyPhase c t ‖K‖).le)

lemma superpose_add (hw : ContinuousOn w (shell k₁ k₂)) (hv : ContinuousOn v (shell k₁ k₂)) :
    superpose φ c t (fun K => w K + v K) = superpose φ c t w + superpose φ c t v := by
  rw [superpose, superpose, superpose, ← integral_add (h.integrable_phase hw) (h.integrable_phase hv)]
  exact integral_congr_ae (ae_of_all _ fun K => by ring)

lemma superpose_congr (hwv : ∀ K ∈ shell k₁ k₂, w K = v K) : superpose φ c t w = superpose φ c t v := by
  refine integral_congr_ae (ae_of_all _ fun K => ?_)
  by_cases hK : K ∈ shell k₁ k₂
  · dsimp only; rw [hwv K hK]
  · dsimp only; rw [h.range K hK, zero_mul, zero_mul]

lemma norm_superpose_le {B : ℝ} (hB : ∀ K ∈ shell k₁ k₂, ‖w K‖ ≤ B) :
    ‖superpose φ c t w‖ ≤ B * ∫ K, ‖φ K‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (h.integrable.norm.const_mul B) (ae_of_all _ fun K => ?_)
  rw [norm_mul, norm_energyPhase, one_mul, norm_mul]
  by_cases hK : K ∈ shell k₁ k₂
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hB K hK) (norm_nonneg _)
  · rw [h.range K hK]; simp

/-- At late and at early times the energies average out. -/
lemma tendsto_superpose (hw : ContinuousOn w (shell k₁ k₂)) (hc : c ≠ 0) :
    Tendsto (fun t => superpose φ c t w) (cocompact ℝ) (𝓝 0) :=
  tendsto_integral_energy (h.integrable_mul hw) hc

/-- A superposition of continuous waves is continuous. -/
lemma continuousOn_superpose {W : Space3 → Space3 → ℂ} {s : Set Space3} (hs : IsOpen s)
    (h1 : ∀ x ∈ s, ContinuousOn (fun K => W K x) (shell k₁ k₂)) (h2 : ∀ K ∈ shell k₁ k₂, ContinuousOn (W K) s)
    {B : Space3 → ℝ} (hB : ContinuousOn B s) (h3 : ∀ K ∈ shell k₁ k₂, ∀ x ∈ s, ‖W K x‖ ≤ B x) :
    ContinuousOn (fun x => superpose φ c t fun K => W K x) s := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have hn := hs.mem_nhds hx
  refine continuousAt_of_dominated (bound := fun K => (B x + 1) * ‖φ K‖) ?_ ?_
    (h.integrable.norm.const_mul _) ?_
  · filter_upwards [hn] with y hy using (h.integrable_phase (h1 y hy)).aestronglyMeasurable
  · have h4 := (hB.continuousAt hn).eventually_lt_const (lt_add_one (B x))
    filter_upwards [hn, h4] with y hy h5
    refine ae_of_all _ fun K => ?_
    rw [norm_mul, norm_energyPhase, one_mul, norm_mul]
    by_cases hK : K ∈ shell k₁ k₂
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right ((h3 K hK y hy).trans h5.le) (norm_nonneg _)
    · rw [h.range K hK]; simp
  · refine ae_of_all _ fun K => ?_
    by_cases hK : K ∈ shell k₁ k₂
    · exact continuousAt_const.mul (continuousAt_const.mul ((h2 K hK).continuousAt hn))
    · simp only [h.range K hK, zero_mul, mul_zero]; exact continuousAt_const

end IsPacket

/-- The free packet: plane waves with the amplitudes `φ(K)`. -/
noncomputable def freePacket (φ : Space3 → ℂ) (c t : ℝ) (x : Space3) : ℂ :=
  superpose φ c t fun K => Complex.exp (Complex.I * (inner ℝ K x : ℝ))

lemma IsPacket.continuous_freePacket {k₁ k₂ c : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ) (t : ℝ) :
    Continuous (freePacket φ c t) := by
  have h1 : ContinuousOn (freePacket φ c t) univ := by
    refine h.continuousOn_superpose (W := fun K x => Complex.exp (Complex.I * (inner ℝ K x : ℝ))) isOpen_univ
      (fun x _ => ?_) (fun K _ => ?_) (B := fun _ => 1) continuousOn_const fun K _ x _ => ?_
    · exact (by fun_prop : Continuous fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ))).continuousOn
    · exact (by fun_prop : Continuous fun x : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ))).continuousOn
    · rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le
  exact continuousOn_univ.1 h1

namespace LongTail

variable (L : LongTail) (φ : Space3 → ℂ) (c t : ℝ)

/-- **The colliding packet**: the exact waves of the two atoms with the amplitudes `φ(K)`. Here
`c = ħ/2m_r`, so that `ħ²K²/2m_r` is the energy `ħcK²` of the wave `K`. -/
noncomputable def packet (x : Space3) : ℂ :=
  superpose φ c t fun K => L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x

/-- **The scattered packet**: the outgoing waves `f e^{ikr}/r` with the same amplitudes. -/
noncomputable def scatteredPacket (x : Space3) : ℂ :=
  superpose φ c t fun K => L.outgoing ‖K‖ (‖K‖⁻¹ • K) x

variable {L φ c t} {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
  (h : IsPacket k₁ k₂ φ)
include hR hD h

lemma continuousOn_outgoing {x : Space3} (hx : x ≠ 0) :
    ContinuousOn (fun K : Space3 => L.outgoing ‖K‖ (‖K‖⁻¹ • K) x) (shell k₁ k₂) := by
  have h1 : ContinuousOn (fun K : Space3 => L.ampAt ‖K‖ (‖K‖⁻¹ • K) x) (shell k₁ k₂) :=
    ContinuousOn.comp (g := fun y : Space3 × Space3 => L.ampAt ‖y.1‖ (‖y.1‖⁻¹ • y.1) y.2)
      (f := fun K : Space3 => (K, x)) (continuousOn_ampAt hR hD h.pos h.le)
      (by fun_prop : Continuous fun K : Space3 => (K, x)).continuousOn fun K hK => ⟨hK, hx⟩
  have h2 : Continuous fun K : Space3 => Complex.exp (Complex.I * (‖K‖ * ‖x‖ : ℝ)) := by fun_prop
  exact (h1.mul h2.continuousOn).div_const _

lemma continuousOn_outgoing_place {K : Space3} (hK : K ∈ shell k₁ k₂) :
    ContinuousOn (L.outgoing ‖K‖ (‖K‖⁻¹ • K)) {x | x ≠ 0} := by
  have h1 : ContinuousOn (fun x : Space3 => L.ampAt ‖K‖ (‖K‖⁻¹ • K) x) {x | x ≠ 0} :=
    ContinuousOn.comp (g := fun y : Space3 × Space3 => L.ampAt ‖y.1‖ (‖y.1‖⁻¹ • y.1) y.2)
      (f := fun x : Space3 => (K, x)) (continuousOn_ampAt hR hD h.pos h.le)
      (by fun_prop : Continuous fun x : Space3 => (K, x)).continuousOn fun x hx => ⟨hK, hx⟩
  have h2 : Continuous fun x : Space3 => Complex.exp (Complex.I * (‖K‖ * ‖x‖ : ℝ)) := by fun_prop
  have h3 : Continuous fun x : Space3 => (‖x‖ : ℂ) := by fun_prop
  exact (h1.mul h2.continuousOn).div h3.continuousOn fun x hx =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)

/-- The colliding packet is the free one, the scattered one and a rest. -/
lemma packet_eq {x : Space3} (hx : L.core < ‖x‖) : L.packet φ c t x =
    freePacket φ c t x + L.scatteredPacket φ c t x +
      superpose φ c t fun K => L.rest ‖K‖ (‖K‖⁻¹ • K) x := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (L.core_nonneg.trans_lt hx).ne'
  have c1 : ContinuousOn (fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ))) (shell k₁ k₂) :=
    (by fun_prop : Continuous fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ))).continuousOn
  have c2 := continuousOn_outgoing hR hD h hx0
  have c3 : ContinuousOn (fun K : Space3 => L.rest ‖K‖ (‖K‖⁻¹ • K) x) (shell k₁ k₂) :=
    continuousOn_rest hR hD h.pos h.le hx
  have c4 : ContinuousOn (fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ)) +
      L.outgoing ‖K‖ (‖K‖⁻¹ • K) x) (shell k₁ k₂) := c1.add c2
  rw [freePacket, scatteredPacket, ← h.superpose_add c1 c2, ← h.superpose_add c4 c3, packet]
  refine h.superpose_congr fun K hK => ?_
  have hk := h.pos.trans_le hK.1
  rw [rest, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  ring

/-- One integrable bound for the rest at all times. -/
private lemma rest_facts : ∃ G : Space3 → ℝ, Integrable G ∧
    (∀ t, ContinuousOn (fun x => superpose φ c t fun K => L.rest ‖K‖ (‖K‖⁻¹ • K) x) {x | L.core < ‖x‖}) ∧
    ∀ t, ∀ x, L.core < ‖x‖ → ‖superpose φ c t fun K => L.rest ‖K‖ (‖K‖⁻¹ • K) x‖ ^ 2 ≤ G x := by
  have ho : IsOpen {x : Space3 | L.core < ‖x‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨H, hH0, hH⟩ := exists_range_bound hR hD h.pos h.le
  obtain ⟨C, hC⟩ : ∃ C, C = (H * ∫ K, ‖φ K‖) ^ 2 := ⟨_, rfl⟩
  have hpos : ∀ x ∈ {x : Space3 | L.core < ‖x‖}, 0 < ‖x‖ := fun x hx => L.core_nonneg.trans_lt hx
  have hb : ∀ K ∈ shell k₁ k₂, ∀ x ∈ {x : Space3 | L.core < ‖x‖},
      ‖L.rest ‖K‖ (‖K‖⁻¹ • K) x‖ ≤ H * (1 + ‖x‖) ^ (-(5 / 8) : ℝ) / ‖x‖ := fun K hK x hx =>
    (hH ‖K‖ hK _ (shell_facts h.pos hK).2 x).2 hx
  refine ⟨fun x => C * ((1 + ‖x‖) ^ (-(5 / 4) : ℝ) / ‖x‖ ^ 2), ?_, fun t => ?_, fun t x hx => ?_⟩
  · refine Integrable.const_mul ?_ C
    refine (integrable_fun_norm_addHaar (volume : Measure Space3)
      (f := fun r : ℝ => (1 + r) ^ (-(5 / 4) : ℝ) / r ^ 2)).2 ?_
    have h1 := integrableOn_add_rpow_Ioi_of_lt (a := -(5 / 4)) (c := 0) (m := 1) (by norm_num) (by norm_num)
    refine h1.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    rw [add_comm]
    field_simp
  · have hw : ContinuousOn (fun x : Space3 => H * (1 + ‖x‖) ^ (-(5 / 8) : ℝ) / ‖x‖) {x | L.core < ‖x‖} := by
      refine ContinuousOn.div (continuousOn_const.mul ?_) continuous_norm.continuousOn fun x hx => (hpos x hx).ne'
      refine ContinuousOn.rpow_const (continuous_const.add continuous_norm).continuousOn fun x hx => ?_
      have := hpos x hx
      exact Or.inl (by linarith)
    exact h.continuousOn_superpose (c := c) (t := t) (W := fun K => L.rest ‖K‖ (‖K‖⁻¹ • K)) ho
      (fun x hx => continuousOn_rest hR hD h.pos h.le hx)
      (fun K hK => continuousOn_rest_place hR hD h.pos h.le hK) hw hb
  · have hx0 := hpos x hx
    have h1 := h.norm_superpose_le (c := c) (t := t) fun K hK => hb K hK x hx
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
    have e2 : ((1 + ‖x‖) ^ (-(5 / 8) : ℝ)) ^ 2 = (1 + ‖x‖) ^ (-(5 / 4) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    dsimp only
    rw [hC, ← e2]
    ring

/-- The difference to the free and the scattered packet is square integrable. -/
lemma integrableOn_rest (t : ℝ) : IntegrableOn (fun x =>
    ‖L.packet φ c t x - (freePacket φ c t x + L.scatteredPacket φ c t x)‖ ^ 2) {x | L.core < ‖x‖} := by
  have ho : IsOpen {x : Space3 | L.core < ‖x‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨G, hG, h1, h2⟩ := rest_facts (c := c) hR hD h
  have h3 : IntegrableOn (fun x => ‖superpose φ c t fun K => L.rest ‖K‖ (‖K‖⁻¹ • K) x‖ ^ 2) {x | L.core < ‖x‖} := by
    refine Integrable.mono' hG.integrableOn (((h1 t).norm.pow 2).aestronglyMeasurable ho.measurableSet)
      ((ae_restrict_iff' ho.measurableSet).2 (ae_of_all _ fun x hx => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h2 t x hx
  refine h3.congr_fun (fun x hx => ?_) ho.measurableSet
  simp only [packet_eq hR hD h hx, add_sub_cancel_left]

/-- **At late times the colliding packet is the free packet plus the scattered one**, and at early
times too: the probability of the difference, over all space beyond the core, tends to zero. -/
theorem tendsto_rest (hc : c ≠ 0) {T : Filter ℝ} [T.IsCountablyGenerated] (hT : T ≤ cocompact ℝ) :
    Tendsto (fun t => ∫ x in {x : Space3 | L.core < ‖x‖},
      ‖L.packet φ c t x - (freePacket φ c t x + L.scatteredPacket φ c t x)‖ ^ 2) T (𝓝 0) := by
  have ho : IsOpen {x : Space3 | L.core < ‖x‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨G, hG, h1, h2⟩ := rest_facts (c := c) hR hD h
  have e : ∀ t, ∫ x in {x : Space3 | L.core < ‖x‖},
      ‖L.packet φ c t x - (freePacket φ c t x + L.scatteredPacket φ c t x)‖ ^ 2 =
      ∫ x in {x : Space3 | L.core < ‖x‖}, ‖superpose φ c t fun K => L.rest ‖K‖ (‖K‖⁻¹ • K) x‖ ^ 2 := fun t =>
    setIntegral_congr_fun ho.measurableSet fun x hx => by
      rw [packet_eq hR hD h hx, add_sub_cancel_left]
  simp only [e]
  have h0 : ∫ _x in {x : Space3 | L.core < ‖x‖}, (0 : ℝ) = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall fun t => ((h1 t).norm.pow 2).aestronglyMeasurable ho.measurableSet)
    (Eventually.of_forall fun t => (ae_restrict_iff' ho.measurableSet).2 (ae_of_all _ fun x hx => ?_))
    hG.integrableOn ((ae_restrict_iff' ho.measurableSet).2 (ae_of_all _ fun x hx => ?_))
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h2 t x hx
  · have h3 := h.tendsto_superpose (continuousOn_rest hR hD h.pos h.le hx) hc
    simpa using (h3.mono_left hT).norm.pow 2

lemma continuousOn_scatteredPacket (t : ℝ) : ContinuousOn (L.scatteredPacket φ c t) {x | x ≠ 0} := by
  obtain ⟨H, hH0, hH⟩ := exists_range_bound hR hD h.pos h.le
  refine h.continuousOn_superpose (W := fun K => L.outgoing ‖K‖ (‖K‖⁻¹ • K)) isOpen_ne
    (fun x hx => continuousOn_outgoing hR hD h hx) (fun K hK => continuousOn_outgoing_place hR hD h hK)
    (B := fun x => H / ‖x‖) (continuousOn_const.div continuous_norm.continuousOn fun x hx => norm_ne_zero_iff.2 hx)
    fun K hK x hx => ?_
  rw [outgoing, norm_div, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, norm_norm]
  gcongr
  exact (hH ‖K‖ hK _ (shell_facts h.pos hK).2 x).1

/-- The packet is continuous beyond the core. -/
lemma continuousOn_packet (t : ℝ) : ContinuousOn (L.packet φ c t) {x | L.core < ‖x‖} := by
  obtain ⟨G, -, h1, -⟩ := rest_facts (c := c) hR hD h
  have h2 : ContinuousOn (freePacket φ c t) {x | L.core < ‖x‖} := (h.continuous_freePacket t).continuousOn
  have h3 : ContinuousOn (L.scatteredPacket φ c t) {x | L.core < ‖x‖} :=
    (continuousOn_scatteredPacket hR hD h t).mono fun x hx => norm_ne_zero_iff.1 (L.core_nonneg.trans_lt hx).ne'
  exact ((h2.add h3).add (h1 t)).congr fun x hx => packet_eq hR hD h hx

end LongTail

end PhyslibColdAtoms.Scattering
