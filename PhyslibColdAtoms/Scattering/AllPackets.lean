/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SquareIntegrable

/-!
# Collisions of every square-integrable packet

## Overview

What is proved for packets on a range of energies continues to every square-integrable amplitude `φ`, a Gaussian
among them. The colliding packet `flight` is then the limit, in the mean square, of packets of exact waves.

## Key results

* `freeFlight` : the free packet with the amplitudes `φ`.
* `LongTail.scatteringOperator` : **the scattering operator is unitary** on all square-integrable amplitudes.
* `LongTail.scatteringOperator_continuous` : for every continuous amplitude it is
  `φ_out(K) = φ(K) + (i|K|/2π) ∫ φ(|K|e) f(|K|, e → K/|K|) dΩ(e)`.
* `LongTail.flight`, `LongTail.norm_flight` : the colliding packet, with the same number of atoms at every time.
* `LongTail.tendsto_flight_before`, `LongTail.tendsto_flight_after` : **it is the free packet long before, and
  the free packet with the scattered amplitudes long after**.
* `LongTail.flight_equation`, `LongTail.flight_core` : it solves the equation of motion and is zero in the core.

## Hypotheses

A core with the wave zero on it, a bounded potential, and `|U| ≤ D/r⁶` from some distance on. The colliding
packet is a square-integrable function at each time, so its values are fixed only up to a set of volume zero;
that it is continuous in space is not shown.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Laplacian
open scoped Topology ENNReal ComplexConjugate

/-- The factor between the norm of the amplitudes and that of the wave in space, `(2π)^{3/2}`. -/
noncomputable def waveNorm : ℝ := Real.sqrt ((2 * Real.pi) ^ 3)

lemma waveNorm_nonneg : 0 ≤ waveNorm := Real.sqrt_nonneg _

lemma waveNorm_sq : waveNorm ^ 2 = (2 * Real.pi) ^ 3 := Real.sq_sqrt (by positivity)

/-- Two square-integrable functions are as far apart as the integral of the squared difference says. -/
lemma tendsto_toLp_sub {ι : Type*} {l : Filter ι} {f g : ι → Space3 → ℂ} (hf : ∀ i, MemLp (f i) 2)
    (hg : ∀ i, MemLp (g i) 2) (h : Tendsto (fun i => ∫ x, ‖f i x - g i x‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun i => ((hf i).toLp (f i) - (hg i).toLp (g i) : SquareIntegrable)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have e : ∀ i, ‖((hf i).toLp (f i) - (hg i).toLp (g i) : SquareIntegrable)‖ = Real.sqrt (∫ x, ‖f i x - g i x‖ ^ 2) := fun i => by
    rw [← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq]; rfl
  simp only [e]
  simpa using h.sqrt

/-! ## A. The free packet -/

/-- The free packets as a map of the amplitudes. -/
lemma isPacketMap_freePacket (c t : ℝ) : IsPacketMap waveNorm fun φ => freePacket φ c t where
  nonneg := waveNorm_nonneg
  memLp h := LongTail.memLp_freePacket h t
  add h h' x := LongTail.freePacket_outMomenta h h' t x
  smul h a x := by
    rw [freePacket, freePacket, superpose, superpose, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun K => by ring)
  sq h := by rw [waveNorm_sq]; exact LongTail.integral_norm_sq_freePacket h t

/-- **The free packet** with any square-integrable amplitudes, at the time `t`. -/
noncomputable def freeFlight (c t : ℝ) : SquareIntegrable →L[ℂ] SquareIntegrable := (isPacketMap_freePacket c t).extend

lemma norm_freeFlight (c t : ℝ) (f : SquareIntegrable) : ‖freeFlight c t f‖ = waveNorm * ‖f‖ :=
  (isPacketMap_freePacket c t).norm_extend f

namespace LongTail

variable {L : LongTail} {φ θ : Space3 → ℂ} {c : ℝ} {D R k₁ k₂ : ℝ}
variable (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
include hR hD

/-! ## B. The scattering operator -/

lemma scatteredMomenta_add {χ : Space3 → ℂ} (h : Continuous φ) (h' : Continuous χ) (K : Space3) :
    L.scatteredMomenta (fun K => φ K + χ K) K = L.scatteredMomenta φ K + L.scatteredMomenta χ K := by
  by_cases hK : K = 0
  · simp [scatteredMomenta, hK]
  have hk : 0 < ‖K‖ := norm_pos_iff.2 hK
  have e : K = ‖K‖ • ((⟨‖K‖⁻¹ • K, by simp [norm_smul, hk.ne']⟩ : Direction) : Space3) := by simp [smul_smul, hk.ne']
  generalize (⟨‖K‖⁻¹ • K, by simp [norm_smul, hk.ne']⟩ : Direction) = n at e
  generalize ‖K‖ = k at *
  subst e
  have cF : Continuous fun e : Direction => L.fullAmplitude k e n :=
    continuous_right (K := fun a b => waveSum (fun l => L.partialAmplitude l k) b a)
      (continuous_swap (continuous_waveSum (summable_partialAmplitude hR hD hk))) n
  have i : ∀ {φ : Space3 → ℂ}, Continuous φ → Integrable (fun e : Direction => φ (k • (e : Space3)) * L.fullAmplitude k e n) solidAngle :=
    fun h => ((h.comp (continuous_subtype_val.const_smul k)).mul cF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [scatteredMomenta_smul _ n hk, scatteredMomenta_smul _ n hk, scatteredMomenta_smul _ n hk, ← mul_add, ← integral_add (i h) (i h')]
  simp only [add_mul]

omit hR hD in
lemma scatteredMomenta_const_mul (a : ℂ) (φ : Space3 → ℂ) (K : Space3) :
    L.scatteredMomenta (fun K => a * φ K) K = a * L.scatteredMomenta φ K := by
  rw [scatteredMomenta, scatteredMomenta]
  simp only [mul_assoc, integral_const_mul]
  ring

/-- The collision as a map of the amplitudes. -/
lemma isPacketMap_outMomenta : IsPacketMap 1 L.outMomenta where
  nonneg := zero_le_one
  memLp h := (isPacket_outMomenta hR hD h).memLp
  add h h' K := by simp only [outMomenta, scatteredMomenta_add hR hD h.continuous h'.continuous]; ring
  smul h a K := by simp only [outMomenta, scatteredMomenta_const_mul]; ring
  sq h := by rw [one_pow, one_mul]; exact integral_norm_sq_outMomenta hR hD h

/-- The collision on all square-integrable amplitudes, as a map that keeps the norm. -/
private noncomputable def scatteringIsometry : SquareIntegrable →ₗᵢ[ℂ] SquareIntegrable where
  toLinearMap := (isPacketMap_outMomenta hR hD).extend.toLinearMap
  norm_map' f := by simpa using (isPacketMap_outMomenta hR hD).norm_extend f

private lemma scatteringIsometry_toLp (h : IsPacket k₁ k₂ φ) :
    scatteringIsometry hR hD (h.memLp.toLp φ) = (isPacket_outMomenta hR hD h).memLp.toLp (L.outMomenta φ) :=
  (isPacketMap_outMomenta hR hD).extend_toLp h

private lemma surjective_scatteringIsometry : Function.Surjective (scatteringIsometry hR hD) := by
  refine packets_induction (p := fun f => ∃ g, scatteringIsometry hR hD g = f)
    (scatteringIsometry hR hD).isometry.isClosedEmbedding.isClosed_range fun {k₁ k₂ φ} h => ?_
  refine ⟨(isPacket_inMomenta hR hD h).memLp.toLp _, ?_⟩
  rw [scatteringIsometry_toLp hR hD (isPacket_inMomenta hR hD h)]
  exact (MemLp.toLp_eq_toLp_iff _ _).2 (ae_of_all _ fun K => by rw [outMomenta_inMomenta hR hD h])

/-- **The scattering operator**: it turns the momentum amplitudes before a collision into those after it, for
every square-integrable amplitude. It is linear, keeps the norm and reaches every amplitude, so it is unitary. -/
noncomputable def scatteringOperator : SquareIntegrable ≃ₗᵢ[ℂ] SquareIntegrable :=
  LinearIsometryEquiv.ofSurjective (scatteringIsometry hR hD) (surjective_scatteringIsometry hR hD)

/-- On a packet it is the formula with the amplitude `f`. -/
theorem scatteringOperator_toLp (h : IsPacket k₁ k₂ φ) :
    scatteringOperator hR hD (h.memLp.toLp φ) = (isPacket_outMomenta hR hD h).memLp.toLp (L.outMomenta φ) :=
  scatteringIsometry_toLp hR hD h

/-- On a packet its inverse is the formula with `f*`. -/
theorem scatteringOperator_symm_toLp (h : IsPacket k₁ k₂ θ) :
    (scatteringOperator hR hD).symm (h.memLp.toLp θ) = (isPacket_inMomenta hR hD h).memLp.toLp (L.inMomenta θ) := by
  rw [LinearIsometryEquiv.symm_apply_eq, scatteringOperator_toLp hR hD (isPacket_inMomenta hR hD h)]
  exact (MemLp.toLp_eq_toLp_iff _ _).2 (ae_of_all _ fun K => by rw [outMomenta_inMomenta hR hD h])

omit hR hD in
lemma outMomenta_cutPacket (n : ℕ) (θ : Space3 → ℂ) (K : Space3) :
    L.outMomenta (cutPacket n θ) K = cutRange n ‖K‖ * L.outMomenta θ K := by
  have e : ∀ e : Direction, cutPacket n θ (‖K‖ • (e : Space3)) = cutRange n ‖K‖ * θ (‖K‖ • (e : Space3)) := fun e => by
    rw [cutPacket, norm_smul, norm_direction, mul_one, norm_norm]
  rw [outMomenta, outMomenta, scatteredMomenta, scatteredMomenta]
  simp only [e, mul_assoc, integral_const_mul]
  rw [cutPacket]
  ring

/-- **The same formula holds for every continuous square-integrable amplitude**, a Gaussian among them:
`φ_out(K) = φ(K) + (i|K|/2π) ∫ φ(|K|e) f(|K|, e → K/|K|) dΩ(e)`. -/
theorem scatteringOperator_continuous (hθ : Continuous θ) (h2 : MemLp θ 2) :
    scatteringOperator hR hD (h2.toLp θ) =ᵐ[volume] L.outMomenta θ := by
  have h1 := ((scatteringOperator hR hD).continuous.tendsto _).comp (tendsto_cutPacket hθ h2)
  obtain ⟨ns, hns, h3⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h4 : ∀ᵐ K : Space3, ∀ n, scatteringOperator hR hD ((isPacket_cutPacket n hθ).memLp.toLp _) K =
      cutRange n ‖K‖ * L.outMomenta θ K := by
    refine ae_all_iff.2 fun n => ?_
    rw [scatteringOperator_toLp hR hD (isPacket_cutPacket n hθ)]
    filter_upwards [(isPacket_outMomenta hR hD (isPacket_cutPacket n hθ)).memLp.coeFn_toLp] with K hK
    rw [hK, outMomenta_cutPacket]
  have hne : ∀ᵐ K : Space3, K ≠ 0 := by simp [ae_iff]
  filter_upwards [h3, h4, hne] with K a b hK
  have h5 := ((Complex.continuous_ofReal.tendsto _).comp ((tendsto_cutRange (norm_pos_iff.2 hK)).comp
    hns.tendsto_atTop)).mul_const (L.outMomenta θ K)
  rw [Complex.ofReal_one, one_mul] at h5
  refine tendsto_nhds_unique (a.congr fun i => ?_) h5
  exact b (ns i)

/-! ## C. The colliding packet -/

/-- The packets of exact waves as a map of the amplitudes. -/
lemma isPacketMap_wholePacket (hc : 0 < c) (t : ℝ) : IsPacketMap waveNorm fun φ => L.wholePacket φ c t where
  nonneg := waveNorm_nonneg
  memLp h := memLp_wholePacket hR hD h t
  add {k₁ k₂ φ χ} h h' x := by
    by_cases hx : x ∈ {x : Space3 | L.core < ‖x‖}
    · have cW := continuousOn_waveInSpace_vector hR hD h hx
      simp only [wholePacket, indicator_of_mem hx, packet, superpose]
      rw [← integral_add (h.integrable_phase cW) (h'.integrable_phase cW)]
      exact integral_congr_ae (ae_of_all _ fun K => by ring)
    · simp only [wholePacket, indicator_of_notMem hx, add_zero]
  smul h a x := by
    by_cases hx : x ∈ {x : Space3 | L.core < ‖x‖}
    · simp only [wholePacket, indicator_of_mem hx, packet, superpose]
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun K => by ring)
    · simp only [wholePacket, indicator_of_notMem hx, mul_zero]
  sq h := by rw [waveNorm_sq]; exact integral_norm_sq_wholePacket hR hD h hc t

/-- **The colliding packet** with any square-integrable amplitudes, at the time `t`: the limit, in the mean
square, of packets of exact waves. -/
noncomputable def flight (hc : 0 < c) (t : ℝ) : SquareIntegrable →L[ℂ] SquareIntegrable :=
  (isPacketMap_wholePacket hR hD hc t).extend

lemma flight_toLp (hc : 0 < c) (t : ℝ) (h : IsPacket k₁ k₂ φ) :
    flight hR hD hc t (h.memLp.toLp φ) = (memLp_wholePacket hR hD h t).toLp (L.wholePacket φ c t) :=
  (isPacketMap_wholePacket hR hD hc t).extend_toLp h

/-- **It holds the same number of atoms at every time.** -/
theorem norm_flight (hc : 0 < c) (t : ℝ) (f : SquareIntegrable) : ‖flight hR hD hc t f‖ = waveNorm * ‖f‖ :=
  (isPacketMap_wholePacket hR hD hc t).norm_extend f

/-- Long before the collision, in all of space. -/
lemma packet_in (h : IsPacket k₁ k₂ φ) (hc : 0 < c) :
    Tendsto (fun t => ∫ x, ‖L.wholePacket φ c t x - freePacket φ c t x‖ ^ 2) atBot (𝓝 0) := by
  have ho := measurableSet_beyond L.core
  have hi : ∀ t, Integrable fun x => ‖L.wholePacket φ c t x - freePacket φ c t x‖ ^ 2 := fun t => by
    have hm := (memLp_wholePacket (c := c) hR hD h t).sub (memLp_freePacket (c := c) h t)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have h1 := (packet_before hR hD h hc).add (tendsto_freePacket_core (c := c) h atBot_le_cocompact hc.ne' L.core)
  rw [add_zero] at h1
  refine h1.congr fun t => ?_
  rw [← integral_add_compl ho (hi t)]
  congr 1
  · exact setIntegral_congr_fun ho fun x hx => by simp only [wholePacket, indicator_of_mem hx]
  · exact setIntegral_congr_fun ho.compl fun x hx => by
      simp only [wholePacket, indicator_of_notMem hx, zero_sub, norm_neg]

/-- **Long before the collision it is the free packet**, for every square-integrable amplitude. -/
theorem tendsto_flight_before (hc : 0 < c) (f : SquareIntegrable) :
    Tendsto (fun t => ‖flight hR hD hc t f - freeFlight c t f‖) atBot (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.1 ?_
  refine tendsto_zero_of_packets (B := fun t => flight hR hD hc t - freeFlight c t) (M := 2 * waveNorm)
    (fun t g => ?_) (fun {k₁ k₂ φ} h => ?_) f
  · have h1 := norm_sub_le (flight hR hD hc t g) (freeFlight c t g)
    rw [norm_flight, norm_freeFlight] at h1
    exact h1.trans (by linarith)
  · have := tendsto_toLp_sub (fun t => memLp_wholePacket (c := c) hR hD h t) (fun t => memLp_freePacket (c := c) h t)
      (packet_in hR hD h hc)
    refine this.congr fun t => ?_
    rw [sub_apply, flight_toLp hR hD hc t h, freeFlight, (isPacketMap_freePacket c t).extend_toLp h]

/-- **Long after the collision it is the free packet with the scattered amplitudes**, for every
square-integrable amplitude. -/
theorem tendsto_flight_after (hc : 0 < c) (f : SquareIntegrable) :
    Tendsto (fun t => ‖flight hR hD hc t f - freeFlight c t (scatteringOperator hR hD f)‖) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.1 ?_
  refine tendsto_zero_of_packets (B := fun t => flight hR hD hc t - (freeFlight c t).comp
    ((scatteringOperator hR hD).toContinuousLinearEquiv : SquareIntegrable →L[ℂ] SquareIntegrable)) (M := 2 * waveNorm)
    (fun t g => ?_) (fun {k₁ k₂ φ} h => ?_) f
  · have h1 := norm_sub_le (flight hR hD hc t g) (freeFlight c t (scatteringOperator hR hD g))
    rw [norm_flight, norm_freeFlight, LinearIsometryEquiv.norm_map] at h1
    exact h1.trans (by linarith)
  · have h' := isPacket_outMomenta hR hD h
    have := tendsto_toLp_sub (fun t => memLp_wholePacket (c := c) hR hD h t) (fun t => memLp_freePacket (c := c) h' t)
      (packet_out hR hD h hc)
    refine this.congr fun t => ?_
    have e : ((freeFlight c t).comp ((scatteringOperator hR hD).toContinuousLinearEquiv :
        SquareIntegrable →L[ℂ] SquareIntegrable)) (h.memLp.toLp φ) =
        (memLp_freePacket (c := c) h' t).toLp (freePacket (L.outMomenta φ) c t) := by
      change freeFlight c t (scatteringOperator hR hD (h.memLp.toLp φ)) = _
      rw [scatteringOperator_toLp hR hD h, freeFlight, (isPacketMap_freePacket c t).extend_toLp h']
    rw [sub_apply, flight_toLp hR hD hc t h, e]

/-- **It is zero in the core.** -/
theorem flight_core (hc : 0 < c) (t : ℝ) (f : SquareIntegrable) :
    ∀ᵐ x : Space3, ‖x‖ ≤ L.core → flight hR hD hc t f x = 0 := by
  have ho := (measurableSet_beyond L.core).compl
  let P := LpToLpRestrictCLM Space3 ℂ ℂ (volume : Measure Space3) 2 {x : Space3 | L.core < ‖x‖}ᶜ
  have key : P (flight hR hD hc t f) = 0 := by
    refine packets_induction (p := fun f => P (flight hR hD hc t f) = 0)
      (isClosed_eq (P.continuous.comp (flight hR hD hc t).continuous) continuous_const) (fun {k₁ k₂ φ} h => ?_) f
    rw [flight_toLp hR hD hc t h]
    refine Lp.ext ((LpToLpRestrictCLM_coeFn ℂ _ _).trans ?_)
    filter_upwards [ae_restrict_of_ae (memLp_wholePacket (c := c) hR hD h t).coeFn_toLp, ae_restrict_mem ho,
      Lp.coeFn_zero ℂ 2 (volume.restrict {x : Space3 | L.core < ‖x‖}ᶜ)] with x h1 hx h2
    rw [h1, h2, wholePacket, indicator_of_notMem hx]; rfl
  have h1 := (LpToLpRestrictCLM_coeFn (F := ℂ) (p := 2) (μ := (volume : Measure Space3)) ℂ {x : Space3 | L.core < ‖x‖}ᶜ
    (flight hR hD hc t f)).symm
  change _ =ᵐ[_] (P (flight hR hD hc t f) : Space3 → ℂ) at h1
  rw [key] at h1
  have h2 := h1.trans (Lp.coeFn_zero ℂ 2 _)
  rw [Filter.EventuallyEq, ae_restrict_iff' ho] at h2
  filter_upwards [h2] with x hx hx'
  exact hx (not_lt.2 hx')

/-! ## D. The equation of motion -/

omit hR hD in
/-- The average over a real square-integrable function, as a continuous map. -/
private lemma exists_average {w : Space3 → ℝ} (hw : MemLp (fun x => (w x : ℂ)) 2) :
    ∃ a : SquareIntegrable →L[ℂ] ℂ, ∀ g : SquareIntegrable, a g = ∫ x, w x • g x := by
  refine ⟨innerSL ℂ (hw.toLp _), fun g => ?_⟩
  rw [innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]

omit hR hD in
private lemma memLp_test {ζ : Space3 → ℝ} (hζ : IsTestInSpace L.core ζ) : MemLp (fun x => (ζ x : ℂ)) 2 ∧
    MemLp (fun x => ((L.U ‖x‖ * ζ x - (Δ ζ) x : ℝ) : ℂ)) 2 := by
  have h1 : MemLp ζ 2 := hζ.smooth.continuous.memLp_of_hasCompactSupport hζ.compact
  have h2 : MemLp (Δ ζ) 2 := hζ.continuous_laplacian.memLp_of_hasCompactSupport
    (HasCompactSupport.intro hζ.compact fun x hx => laplacian_eq_zero_of_notMem hx)
  have hm : AEStronglyMeasurable (fun x : Space3 => L.U ‖x‖) volume :=
    (L.boundedBy.meas.comp measurable_norm).aestronglyMeasurable
  have h3 : MemLp (fun x => L.U ‖x‖ * ζ x) 2 := by
    refine MemLp.of_le_mul (c := L.bound) h1 (hm.mul h1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (L.boundedBy.abs_le _) (norm_nonneg _)
  exact ⟨h1.ofReal, (h3.sub h2).ofReal⟩

/-- **It solves the equation of motion** `i ∂Ψ/∂t = c (-Δ + U) Ψ` on average over smooth functions `ζ`, for
every square-integrable amplitude. -/
theorem flight_equation (hc : 0 < c) (f : SquareIntegrable) {ζ : Space3 → ℝ} (hζ : IsTestInSpace L.core ζ) (t : ℝ) :
    HasDerivAt (fun t => ∫ x, ζ x • flight hR hD hc t f x)
      (-(Complex.I * c) * ∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • flight hR hD hc t f x) t := by
  obtain ⟨a, ha⟩ := exists_average (memLp_test hζ).1
  obtain ⟨b, hb⟩ := exists_average (memLp_test hζ).2
  simp only [← ha, ← hb]
  obtain ⟨g, hg, hgf⟩ := mem_closure_iff_seq_limit.1 (dense_packets f)
  have hp : ∀ n t, HasDerivAt (fun t => a (flight hR hD hc t (g n))) (-(Complex.I * c) * b (flight hR hD hc t (g n))) t := by
    intro n t
    obtain ⟨φ, k₁, k₂, h, e⟩ := hg n
    have e : g n = h.memLp.toLp φ := Lp.ext (e.trans h.memLp.coeFn_toLp.symm)
    have e0 : ∀ (w : Space3 → ℝ), (∀ x, ¬L.core < ‖x‖ → w x = 0) → ∀ t,
        ∫ x, w x • flight hR hD hc t (g n) x = ∫ x, w x • L.packet φ c t x := fun w hw t => by
      rw [e, flight_toLp hR hD hc t h]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_wholePacket (c := c) hR hD h t).coeFn_toLp] with x hx
      rw [hx]
      by_cases hx' : L.core < ‖x‖
      · rw [wholePacket, indicator_of_mem (show x ∈ {x : Space3 | L.core < ‖x‖} from hx')]
      · rw [hw x hx', zero_smul, zero_smul]
    have hz : ∀ x, ¬L.core < ‖x‖ → x ∉ tsupport ζ := fun x hx h1 => hx (hζ.beyond h1)
    simp only [ha, hb]
    rw [e0 _ (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (hz x hx), laplacian_eq_zero_of_notMem (hz x hx), mul_zero, sub_zero]) t]
    simp only [e0 ζ fun x hx => image_eq_zero_of_notMem_tsupport (hz x hx)]
    exact packet_equation hR hD h hζ t
  have hlim : Tendsto (fun n => ‖g n - f‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hgf
  refine hasDerivAt_of_tendstoUniformly (l := atTop) (f := fun n t => a (flight hR hD hc t (g n)))
    (f' := fun n t => -(Complex.I * c) * b (flight hR hD hc t (g n)))
    (g := fun t => a (flight hR hD hc t f)) (g' := fun t => -(Complex.I * c) * b (flight hR hD hc t f)) ?_ (Eventually.of_forall fun n => hp n) (fun t =>
      ((a.continuous.comp (flight hR hD hc t).continuous).tendsto f).comp hgf) t
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h1 : Tendsto (fun n => c * (‖b‖ * (waveNorm * ‖g n - f‖))) atTop (𝓝 0) := by
    simpa using (((hlim.const_mul waveNorm).const_mul ‖b‖).const_mul c)
  filter_upwards [h1.eventually_lt_const hε] with n hn t
  refine lt_of_le_of_lt ?_ hn
  rw [dist_comm, dist_eq_norm, ← mul_sub, ← map_sub, ← map_sub, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hc.le]
  refine mul_le_mul_of_nonneg_left ((b.le_opNorm _).trans ?_) hc.le
  rw [norm_flight]

end LongTail

end PhyslibColdAtoms.Scattering
