/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.Backwards

/-!
# Packets come close to every square-integrable amplitude

## Overview

The packets of `PacketParts` have continuous amplitudes on a range of wave numbers away from zero. A Gaussian is
not one of them. But cut down to the wave numbers from `1/(n+1)` to `n+2` it is, and the cut amplitudes approach
the whole one in the mean square. So a linear map of packets that multiplies the norm by a constant continues to
all square-integrable amplitudes.

## Key results

* `SquareIntegrable` : the square-integrable functions of a wave vector, or of a place.
* `tendsto_cutPacket` : the cut amplitudes come as close as you like.
* `dense_packets` : **packets come as close as you like to every square-integrable function**.
* `IsPacketMap`, `IsPacketMap.extend`, `IsPacketMap.norm_extend` : from packets to all of them.
* `tendsto_zero_of_packets` : a limit that holds for packets holds for all of them.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- The square-integrable functions of a wave vector, or of a place. -/
abbrev SquareIntegrable : Type := Lp ℂ 2 (volume : Measure Space3)

lemma norm_toLp_sq {f : Space3 → ℂ} (hf : MemLp f 2) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h1 : ‖hf.toLp f‖ ^ 2 = (inner ℂ (hf.toLp f) (hf.toLp f)).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h1, L2.inner_def]
  have h2 : ∫ x, inner ℂ (hf.toLp f x) (hf.toLp f x) = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h2, integral_complex_ofReal, Complex.ofReal_re]

lemma norm_sq_eq_integral (f : SquareIntegrable) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  conv_lhs => rw [← Lp.toLp_coeFn f (Lp.memLp f)]
  exact norm_toLp_sq (Lp.memLp f)

/-! ## A. Cutting an amplitude down to a range of wave numbers -/

/-- One for wave numbers from `2/(n+1)` to `n+1`, zero below `1/(n+1)` and beyond `n+2`, and continuous. -/
noncomputable def cutRange (n : ℕ) (k : ℝ) : ℝ := max 0 (min 1 (min ((n + 1) * k - 1) (n + 2 - k)))

lemma continuous_cutRange (n : ℕ) : Continuous (cutRange n) := by unfold cutRange; fun_prop

lemma cutRange_nonneg (n : ℕ) (k : ℝ) : 0 ≤ cutRange n k := le_max_left _ _

lemma cutRange_le_one (n : ℕ) (k : ℝ) : cutRange n k ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma cutRange_eq_zero {n : ℕ} {k : ℝ} (hk : k ∉ Icc (1 / ((n : ℝ) + 1)) (n + 2)) : cutRange n k = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  have h0 : (0 : ℝ) < n + 1 := by positivity
  by_cases h : 1 / ((n : ℝ) + 1) ≤ k
  · exact (min_le_right _ _).trans (by linarith [not_le.1 fun h2 => hk ⟨h, h2⟩])
  · have h2 := (lt_div_iff₀ h0).1 (not_le.1 h)
    exact (min_le_left _ _).trans (by linarith)

lemma tendsto_cutRange {k : ℝ} (hk : 0 < k) : Tendsto (fun n => cutRange n k) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (max (2 / k) k)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 2 ≤ (n : ℝ) * k := (div_le_iff₀ hk).1 (((le_max_left _ _).trans hN).trans hn')
  have h2 : k ≤ n := ((le_max_right _ _).trans hN).trans hn'
  rw [cutRange, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

/-- An amplitude cut down to a range of wave numbers. -/
noncomputable def cutPacket (n : ℕ) (θ : Space3 → ℂ) (K : Space3) : ℂ := cutRange n ‖K‖ * θ K

lemma isPacket_cutPacket (n : ℕ) {θ : Space3 → ℂ} (hθ : Continuous θ) :
    IsPacket (1 / ((n : ℝ) + 1)) (n + 2) (cutPacket n θ) where
  pos := by positivity
  le := by
    have h0 : (0 : ℝ) ≤ n := by positivity
    exact ((div_le_one (by positivity)).2 (by linarith)).trans (by linarith)
  continuous := (Complex.continuous_ofReal.comp ((continuous_cutRange n).comp continuous_norm)).mul hθ
  range K hK := by rw [cutPacket, cutRange_eq_zero hK, Complex.ofReal_zero, zero_mul]

lemma IsPacket.memLp {k₁ k₂ : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ) : MemLp φ 2 :=
  (memLp_two_iff_integrable_sq_norm h.continuous.aestronglyMeasurable).2 h.integrable_norm_sq

/-- **The cut amplitudes come as close as you like**, in the mean square. -/
lemma tendsto_cutPacket {θ : Space3 → ℂ} (hθ : Continuous θ) (h2 : MemLp θ 2) :
    Tendsto (fun n => ((isPacket_cutPacket n hθ).memLp.toLp _ : SquareIntegrable)) atTop (𝓝 (h2.toLp θ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have key : Tendsto (fun n => ∫ K, ‖cutPacket n θ K - θ K‖ ^ 2) atTop (𝓝 0) := by
    have h0 : ∫ _K : Space3, (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun K => ‖θ K‖ ^ 2) (fun n => ?_)
      ((memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2) (fun n => ae_of_all _ fun K => ?_) ?_
    · exact (((isPacket_cutPacket n hθ).continuous.sub hθ).norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have e : cutPacket n θ K - θ K = -((1 - cutRange n ‖K‖ : ℝ) * θ K) := by rw [cutPacket]; push_cast; ring
      have h3 := cutRange_nonneg n ‖K‖
      have h4 := cutRange_le_one n ‖K‖
      rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) 2
    · have hne : ∀ᵐ K : Space3, K ≠ 0 := by simp [ae_iff]
      filter_upwards [hne] with K hK
      have h3 := (Complex.continuous_ofReal.tendsto _).comp (tendsto_cutRange (norm_pos_iff.2 hK))
      have h4 := (((h3.mul_const (θ K)).sub_const (θ K)).norm).pow 2
      simpa [cutPacket] using h4
  have e : ∀ n, ‖((isPacket_cutPacket n hθ).memLp.toLp _ : SquareIntegrable) - h2.toLp θ‖ =
      Real.sqrt (∫ K, ‖cutPacket n θ K - θ K‖ ^ 2) := fun n => by
    rw [← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq]; rfl
  simp only [e]
  simpa using key.sqrt

/-! ## B. The packets among all square-integrable functions -/

/-- **The packets**: continuous amplitudes that are zero except for wave numbers from some `k₁ > 0` to some `k₂`. -/
noncomputable def packets : Submodule ℂ SquareIntegrable where
  carrier := {f | ∃ φ k₁ k₂, IsPacket k₁ k₂ φ ∧ f =ᵐ[volume] φ}
  zero_mem' := ⟨fun _ => 0, 1, 1, ⟨one_pos, le_rfl, continuous_const, fun _ _ => rfl⟩, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro f g ⟨φ, k₁, k₂, h, e⟩ ⟨χ, p₁, p₂, h', e'⟩
    refine ⟨fun K => φ K + χ K, min k₁ p₁, max k₂ p₂, ?_, ?_⟩
    · have a := h.mono (lt_min h.pos h'.pos) (min_le_left _ p₁) (le_max_left _ p₂)
      have b := h'.mono (lt_min h.pos h'.pos) (min_le_right k₁ _) (le_max_right k₂ _)
      exact ⟨a.pos, a.le, a.continuous.add b.continuous, fun K hK => by rw [a.range K hK, b.range K hK, add_zero]⟩
    · filter_upwards [Lp.coeFn_add f g, e, e'] with K h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
  smul_mem' := by
    rintro a f ⟨φ, k₁, k₂, h, e⟩
    refine ⟨fun K => a * φ K, k₁, k₂, ⟨h.pos, h.le, continuous_const.mul h.continuous, fun K hK => by
      rw [h.range K hK, mul_zero]⟩, ?_⟩
    filter_upwards [Lp.coeFn_smul a f, e] with K h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]

lemma IsPacket.toLp_mem {k₁ k₂ : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ) : (h.memLp.toLp φ : SquareIntegrable) ∈ packets :=
  ⟨φ, k₁, k₂, h, h.memLp.coeFn_toLp⟩

/-- **Packets come as close as you like to every square-integrable function.** -/
theorem dense_packets : Dense (packets : Set SquareIntegrable) := by
  rw [Metric.dense_iff]
  intro f r hr
  obtain ⟨g, -, h1, hg, hg2⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (ε := ENNReal.ofReal (r / 3))
    (by norm_num) (by simpa using hr)
  have h2 : ‖f - hg2.toLp g‖ ≤ r / 3 := by
    have e : f - hg2.toLp g = ((Lp.memLp f).sub hg2).toLp _ := by rw [MemLp.toLp_sub (Lp.memLp f) hg2, Lp.toLp_coeFn]
    rw [e, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_cutPacket hg hg2)).eventually_lt_const
    (by positivity : 0 < r / 3)).exists
  refine ⟨_, ?_, (isPacket_cutPacket n hg).toLp_mem⟩
  rw [mem_ball_iff_norm]
  have h3 := norm_sub_le_norm_sub_add_norm_sub ((isPacket_cutPacket n hg).memLp.toLp _ : SquareIntegrable) (hg2.toLp g) f
  rw [norm_sub_rev (hg2.toLp g) f] at h3
  linarith

/-! ## C. From packets to all square-integrable functions -/

/-- A linear map of packets that multiplies the mean square by `A²`. -/
structure IsPacketMap (A : ℝ) (T : (Space3 → ℂ) → Space3 → ℂ) : Prop where
  nonneg : 0 ≤ A
  memLp : ∀ {k₁ k₂ φ}, IsPacket k₁ k₂ φ → MemLp (T φ) 2
  add : ∀ {k₁ k₂ φ χ}, IsPacket k₁ k₂ φ → IsPacket k₁ k₂ χ → ∀ x, T (fun K => φ K + χ K) x = T φ x + T χ x
  smul : ∀ {k₁ k₂ φ}, IsPacket k₁ k₂ φ → ∀ (a : ℂ) x, T (fun K => a * φ K) x = a * T φ x
  sq : ∀ {k₁ k₂ φ}, IsPacket k₁ k₂ φ → ∫ x, ‖T φ x‖ ^ 2 = A ^ 2 * ∫ K, ‖φ K‖ ^ 2

/-- The amplitude of a packet, as a continuous function. -/
private noncomputable def amplitudeOf (f : packets) : Space3 → ℂ := f.2.choose

private lemma amplitudeOf_spec (f : packets) : ∃ k₁ k₂, IsPacket k₁ k₂ (amplitudeOf f) ∧
    (f : SquareIntegrable) =ᵐ[volume] amplitudeOf f := f.2.choose_spec

private lemma amplitudeOf_eq {k₁ k₂ : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ) {f : packets}
    (hf : (f : SquareIntegrable) =ᵐ[volume] φ) : amplitudeOf f = φ := by
  obtain ⟨p₁, p₂, h', e⟩ := amplitudeOf_spec f
  exact (Continuous.ae_eq_iff_eq volume h'.continuous h.continuous).1 (e.symm.trans hf)

variable {A : ℝ} {T : (Space3 → ℂ) → Space3 → ℂ}

private lemma memLp_amplitudeOf (hT : IsPacketMap A T) (f : packets) : MemLp (T (amplitudeOf f)) 2 := by
  obtain ⟨p₁, p₂, h, -⟩ := amplitudeOf_spec f
  exact hT.memLp h

/-- The map on the packets. -/
private noncomputable def onPackets (hT : IsPacketMap A T) : packets →ₗ[ℂ] SquareIntegrable where
  toFun f := (memLp_amplitudeOf hT f).toLp _
  map_add' f g := by
    obtain ⟨k₁, k₂, h, e⟩ := amplitudeOf_spec f
    obtain ⟨p₁, p₂, h', e'⟩ := amplitudeOf_spec g
    have a := h.mono (lt_min h.pos h'.pos) (min_le_left _ p₁) (le_max_left _ p₂)
    have b := h'.mono (lt_min h.pos h'.pos) (min_le_right k₁ _) (le_max_right k₂ _)
    have hs : IsPacket (min k₁ p₁) (max k₂ p₂) fun K => amplitudeOf f K + amplitudeOf g K :=
      ⟨a.pos, a.le, a.continuous.add b.continuous, fun K hK => by rw [a.range K hK, b.range K hK, add_zero]⟩
    have e1 : amplitudeOf (f + g) = fun K => amplitudeOf f K + amplitudeOf g K := by
      refine amplitudeOf_eq hs ?_
      filter_upwards [Lp.coeFn_add (f : SquareIntegrable) (g : SquareIntegrable), e, e'] with K h1 h2 h3
      rw [Submodule.coe_add, h1, Pi.add_apply, h2, h3]
    rw [← MemLp.toLp_add]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (ae_of_all _ fun x => ?_)
    rw [e1, hT.add a b, Pi.add_apply]
  map_smul' c f := by
    obtain ⟨k₁, k₂, h, e⟩ := amplitudeOf_spec f
    have hs : IsPacket k₁ k₂ fun K => c * amplitudeOf f K :=
      ⟨h.pos, h.le, continuous_const.mul h.continuous, fun K hK => by rw [h.range K hK, mul_zero]⟩
    have e1 : amplitudeOf (c • f) = fun K => c * amplitudeOf f K := by
      refine amplitudeOf_eq hs ?_
      filter_upwards [Lp.coeFn_smul c (f : SquareIntegrable), e] with K h1 h2
      rw [Submodule.coe_smul, h1, Pi.smul_apply, h2, smul_eq_mul]
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (ae_of_all _ fun x => ?_)
    rw [e1, hT.smul h, Pi.smul_apply, smul_eq_mul]

private lemma norm_onPackets (hT : IsPacketMap A T) (f : packets) : ‖onPackets hT f‖ = A * ‖(f : SquareIntegrable)‖ := by
  obtain ⟨k₁, k₂, h, e⟩ := amplitudeOf_spec f
  have h1 : ‖onPackets hT f‖ ^ 2 = (A * ‖(f : SquareIntegrable)‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_integral (f : SquareIntegrable)]
    refine (norm_toLp_sq (memLp_amplitudeOf hT f)).trans ((hT.sq h).trans ?_)
    congr 1
    exact integral_congr_ae (by filter_upwards [e] with K hK; rw [hK])
  exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg hT.nonneg (norm_nonneg _)) two_ne_zero).1 h1

private lemma denseRange_packets : DenseRange packets.subtype := by
  have := dense_packets
  rwa [DenseRange, Submodule.coe_subtype, Subtype.range_coe]

/-- **The map on all square-integrable functions** that continues a map of packets. -/
noncomputable def IsPacketMap.extend (hT : IsPacketMap A T) : SquareIntegrable →L[ℂ] SquareIntegrable :=
  (onPackets hT).extendOfNorm packets.subtype

/-- On a packet it is the map given. -/
theorem IsPacketMap.extend_toLp (hT : IsPacketMap A T) {k₁ k₂ : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ) :
    hT.extend (h.memLp.toLp φ) = (hT.memLp h).toLp (T φ) := by
  have h1 := LinearMap.extendOfNorm_eq (f := onPackets hT) (e := packets.subtype) denseRange_packets
    ⟨A, fun f => (norm_onPackets hT f).le⟩ ⟨_, h.toLp_mem⟩
  refine h1.trans ((MemLp.toLp_eq_toLp_iff (memLp_amplitudeOf hT ⟨_, h.toLp_mem⟩) (hT.memLp h)).2 (ae_of_all _ fun x => ?_))
  rw [amplitudeOf_eq h (f := ⟨_, h.toLp_mem⟩) h.memLp.coeFn_toLp]

/-- What holds for every packet and for limits holds for every square-integrable function. -/
theorem packets_induction {p : SquareIntegrable → Prop} (hp : IsClosed {f | p f})
    (h : ∀ {k₁ k₂ φ} (h : IsPacket k₁ k₂ φ), p (h.memLp.toLp φ)) (f : SquareIntegrable) : p f := by
  refine dense_packets.induction (fun g hg => ?_) hp f
  obtain ⟨φ, k₁, k₂, hφ, e⟩ := hg
  have : g = hφ.memLp.toLp φ := Lp.ext (e.trans hφ.memLp.coeFn_toLp.symm)
  rw [this]; exact h hφ

/-- **It multiplies the norm by `A`.** -/
theorem IsPacketMap.norm_extend (hT : IsPacketMap A T) (f : SquareIntegrable) : ‖hT.extend f‖ = A * ‖f‖ := by
  refine packets_induction (p := fun f => ‖hT.extend f‖ = A * ‖f‖)
    (isClosed_eq (hT.extend.continuous.norm) (continuous_const.mul continuous_norm)) (fun {k₁ k₂ φ} h => ?_) f
  have h1 := norm_onPackets hT ⟨_, h.toLp_mem⟩
  have h2 := LinearMap.extendOfNorm_eq (f := onPackets hT) (e := packets.subtype) denseRange_packets
    ⟨A, fun f => (norm_onPackets hT f).le⟩ ⟨_, h.toLp_mem⟩
  exact (congrArg norm h2).trans h1

/-- **Maps with one bound that vanish on every packet in a limit vanish on every function in that limit.** -/
theorem tendsto_zero_of_packets {ι : Type*} {l : Filter ι} {B : ι → SquareIntegrable →L[ℂ] SquareIntegrable} {M : ℝ}
    (hM : ∀ i f, ‖B i f‖ ≤ M * ‖f‖)
    (h : ∀ {k₁ k₂ φ} (h : IsPacket k₁ k₂ φ), Tendsto (fun i => B i (h.memLp.toLp φ)) l (𝓝 0)) (f : SquareIntegrable) :
    Tendsto (fun i => B i f) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, h1⟩ := Metric.mem_closure_iff.1 (dense_packets f) (ε / (2 * (|M| + 1))) (by positivity)
  obtain ⟨φ, k₁, k₂, hφ, e⟩ := hg
  have e : g = hφ.memLp.toLp φ := Lp.ext (e.trans hφ.memLp.coeFn_toLp.symm)
  have h2 := h hφ
  rw [← e] at h2
  filter_upwards [(Metric.tendsto_nhds.1 h2) (ε / 2) (by positivity)] with i hi
  rw [dist_zero_right] at hi ⊢
  rw [dist_eq_norm] at h1
  have h3 : B i f = B i (f - g) + B i g := by rw [map_sub, sub_add_cancel]
  have h4 : ‖B i (f - g)‖ ≤ ε / 2 := by
    refine (hM i _).trans ?_
    calc M * ‖f - g‖ ≤ (|M| + 1) * (ε / (2 * (|M| + 1))) := by
          refine mul_le_mul (by linarith [le_abs_self M]) h1.le (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  rw [h3]
  linarith [norm_add_le (B i (f - g)) (B i g)]

end PhyslibColdAtoms.Scattering
