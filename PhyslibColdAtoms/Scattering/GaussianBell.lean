/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CollisionBell
import PhyslibColdAtoms.Scattering.GaussianBeam
import PhyslibColdAtoms.Scattering.GaussianPacket

/-!
# The Bell test on a colliding Gaussian packet

## Overview

A Gaussian packet has atoms of the beam in every direction, so the two directions of a Bell test are never free of
them. This file extends the Bell test of `CollisionBell` to every continuous square-integrable amplitude `φ`, and
bounds what these atoms cost. In a direction `n` the pair has the amplitude `φ(kn) + g(n)`: the beam, and the
scattered atoms with `g ≈ -(ik/2π) a ∫ φ(ke) dΩ(e)` for a slow pair with the scattering length `a`. If the beam's
amplitude in the two directions is at most `β` times `|g|`, the best `S` is `2√2 (1 - 2β²/(1 - β)²)` or more, up to
an error as small as one likes for a slow pair.

## Key results

* `momenta_freeFlight` : the momenta of a free packet with any square-integrable amplitude.
* `LongTail.tendsto_momenta_flight` : **the momenta of the atoms after the collision**, for every
  square-integrable amplitude.
* `LongTail.tendsto_flight_bellS`, `LongTail.flight_chsh` : **`S` settles**, to its value for `φ_out`.
* `LongTail.flight_chsh_small` : small selections in two directions.
* `LongTail.norm_scatteredMomenta_sub_le'` : the scattered atoms are spread nearly evenly over the directions.
* `LongTail.chsh_outMomenta_ge` : the bound on `S` with the beam's atoms in the two directions.
* `SixTail.flight_chsh_near_max` : slow pairs, with the beam's share `β` measured against the scattering length.
* `SixTail.gaussian_chsh` : a Gaussian packet about the wave vector `kn₀` has
  `β = 2(sk)² e^{-(sk)²|n - n₀|²} / (k|a|(1 - e^{-4(sk)²}))`.
* `SixTail.gaussian_chsh_near_max` : **`S > 2√2 - δ` for a Gaussian packet** that is slow and has a narrow enough
  spread of momenta, in any two directions other than the beam's.

## Hypotheses

Those of `AllPackets` and `CollisionBell`: a core with the wave zero on it, a bounded potential, `|U| ≤ D/r⁶` from
some distance on, ideal pulses long after the collision, one pair in each trial, and a total momentum that is a
separate factor of the wave (`PairBell` allows any correlation). The Gaussian packet is centred on the collision (`x₀ = 0`). For the last three results
the scattering length is not zero and the wave at zero energy has no resonance (`outerSin 0 ≠ 0`).
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped Topology ENNReal

/-! ## A. The momenta of any square-integrable packet -/

/-- **The momenta of a free packet** with any square-integrable amplitude `g` are `g(K) e^{-ic|K|²t}`. -/
theorem momenta_freeFlight (c t : ℝ) (g : SquareIntegrable) :
    ∀ᵐ K, momenta (freeFlight c t g) K = energyPhase c t ‖K‖ * g K := by
  have hπ := Real.pi_pos
  have cE : Continuous fun K : Space3 => energyPhase c t ‖K‖ := (continuous_energyPhase c t).comp continuous_norm
  have mE : ∀ f : SquareIntegrable, MemLp (fun K => energyPhase c t ‖K‖ * f K) 2 := fun f =>
    (Lp.memLp f).of_le (cE.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
      (ae_of_all _ fun K => by rw [norm_mul, norm_energyPhase, one_mul])
  have mM : ∀ f : SquareIntegrable, MemLp (momenta (freeFlight c t f)) 2 := fun f => memLp_momenta (Lp.memLp _)
  have mD := (mM g).sub (mE g)
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ K, ‖momenta (freeFlight c t g) K - energyPhase c t ‖K‖ * g K‖ ^ 2 := ⟨_, rfl⟩
  have bound : ∀ {k₁ k₂ : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ), I ≤ 4 * ‖g - h.memLp.toLp φ‖ ^ 2 := by
    intro k₁ k₂ φ h
    obtain ⟨f, hf⟩ : ∃ f : SquareIntegrable, f = h.memLp.toLp φ := ⟨_, rfl⟩
    have e1 : ∀ᵐ K, momenta (freeFlight c t f) K = energyPhase c t ‖K‖ * f K := by
      have a1 : freeFlight c t f = (LongTail.memLp_freePacket (c := c) h t).toLp (freePacket φ c t) := by
        rw [hf]; exact (isPacketMap_freePacket c t).extend_toLp h
      have a2 : momenta (freeFlight c t f) = momenta (freePacket φ c t) := by
        funext K
        rw [momenta_eq (Lp.memLp _), momenta_eq (LongTail.memLp_freePacket (c := c) h t), Lp.toLp_coeFn, a1]
      have a3 : f =ᵐ[volume] φ := by rw [hf]; exact h.memLp.coeFn_toLp
      rw [a2]
      filter_upwards [momenta_freePacket (c := c) h t, a3] with K h1 h2
      rw [h1, h2]
    have s1 := momenta_sub (Lp.memLp (freeFlight c t g)) (Lp.memLp (freeFlight c t f))
    have e2 : ∫ K, ‖momenta (freeFlight c t g) K - momenta (freeFlight c t f) K‖ ^ 2 = ‖g - f‖ ^ 2 := by
      have p1 := integral_norm_sq_momenta ((Lp.memLp (freeFlight c t g)).sub (Lp.memLp (freeFlight c t f)))
      have p2 : ∫ x, ‖(freeFlight c t g - freeFlight c t f : SquareIntegrable) x‖ ^ 2 =
          ∫ x, ‖((freeFlight c t g : Space3 → ℂ) - freeFlight c t f) x‖ ^ 2 := integral_congr_ae (by
        filter_upwards [Lp.coeFn_sub (freeFlight c t g) (freeFlight c t f)] with x hx; rw [hx])
      rw [← p2, ← norm_sq_eq_integral, ← map_sub, norm_freeFlight, mul_pow waveNorm, waveNorm_sq] at p1
      have p3 := mul_left_cancel₀ (by positivity) p1
      rw [← p3]
      refine integral_congr_ae ?_
      filter_upwards [s1] with K hK
      rw [← hK]; rfl
    have e3 : ∫ K, ‖f K - g K‖ ^ 2 = ‖g - f‖ ^ 2 := by
      rw [norm_sub_rev, norm_sq_eq_integral]
      exact integral_congr_ae (by filter_upwards [Lp.coeFn_sub f g] with x hx; rw [hx]; rfl)
    have i1 := ((mM g).sub (mM f)).integrable_norm_pow two_ne_zero
    have i2 := ((Lp.memLp f).sub (Lp.memLp g)).integrable_norm_pow two_ne_zero
    simp only [Pi.sub_apply] at i1 i2
    have i3 : Integrable fun K => 2 * ‖momenta (freeFlight c t g) K - momenta (freeFlight c t f) K‖ ^ 2 +
        2 * ‖f K - g K‖ ^ 2 := (i1.const_mul 2).add (i2.const_mul 2)
    have le : I ≤ ∫ K, (2 * ‖momenta (freeFlight c t g) K - momenta (freeFlight c t f) K‖ ^ 2 +
        2 * ‖f K - g K‖ ^ 2) := by
      rw [hI]
      refine integral_mono_ae (mD.integrable_norm_pow two_ne_zero) i3 ?_
      filter_upwards [e1] with K hK
      have h1 : momenta (freeFlight c t g) K - energyPhase c t ‖K‖ * g K =
          (momenta (freeFlight c t g) K - momenta (freeFlight c t f) K) + energyPhase c t ‖K‖ * (f K - g K) := by
        rw [hK]; ring
      have h2 := norm_add_le (momenta (freeFlight c t g) K - momenta (freeFlight c t f) K)
        (energyPhase c t ‖K‖ * (f K - g K))
      rw [← h1, norm_mul (energyPhase c t ‖K‖), norm_energyPhase, one_mul] at h2
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      refine h3.trans ?_
      nlinarith [sq_nonneg (‖momenta (freeFlight c t g) K - momenta (freeFlight c t f) K‖ - ‖f K - g K‖)]
    rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul, e2, e3] at le
    rw [← hf]; linarith
  have h0 : I = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (by rw [hI]; exact integral_nonneg fun _ => by positivity)
    obtain ⟨f, ⟨φ, k₁, k₂, h, e⟩, hf⟩ := Metric.mem_closure_iff.1 (dense_packets g) (Real.sqrt (ε / 4)) (by positivity)
    have e' : f = h.memLp.toLp φ := Lp.ext (e.trans h.memLp.coeFn_toLp.symm)
    rw [dist_eq_norm, e'] at hf
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hf.le 2
    rw [Real.sq_sqrt (by positivity)] at h1
    linarith [bound h]
  rw [hI] at h0
  have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (mD.integrable_norm_pow two_ne_zero)).1 h0
  filter_upwards [h0] with K hK
  simpa [sub_eq_zero] using hK

namespace LongTail

variable {L : LongTail} {φ : Space3 → ℂ} {c : ℝ} {D R : ℝ}
  (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)

section Momenta

include hR hD

/-- **The momenta of the atoms after the collision**, for every square-integrable amplitude `f`: they settle to those
of the free packet with the amplitude `S f`, where `S` is the scattering operator. -/
theorem tendsto_momenta_flight (hc : 0 < c) (f : SquareIntegrable) :
    Tendsto (fun t => ∫ K, ‖momenta (flight hR hD hc t f) K -
      energyPhase c t ‖K‖ * scatteringOperator hR hD f K‖ ^ 2) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  have h1 := ((tendsto_flight_after hR hD hc f).pow 2).const_mul (((2 * Real.pi) ^ 3)⁻¹)
  rw [zero_pow two_ne_zero, mul_zero] at h1
  refine h1.congr fun t => ?_
  obtain ⟨u, hu⟩ : ∃ u, u = flight hR hD hc t f := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = freeFlight c t (scatteringOperator hR hD f) := ⟨_, rfl⟩
  have h2 := momenta_freeFlight c t (scatteringOperator hR hD f)
  rw [← hv] at h2
  rw [← hu, ← hv, norm_sq_eq_integral, inv_mul_eq_iff_eq_mul₀ (by positivity)]
  have p1 := integral_norm_sq_momenta ((Lp.memLp u).sub (Lp.memLp v))
  have p2 : ∫ x, ‖(u - v : SquareIntegrable) x‖ ^ 2 = ∫ x, ‖((u : Space3 → ℂ) - v) x‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [Lp.coeFn_sub u v] with x hx; rw [hx])
  rw [p2, ← p1]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [momenta_sub (Lp.memLp u) (Lp.memLp v), h2] with K h3 h4
  rw [← h4, ← h3]; rfl

/-- The same for a continuous amplitude, with the formula for `φ_out`. -/
theorem tendsto_momenta_outMomenta (hc : 0 < c) (hφ : Continuous φ) (h2 : MemLp φ 2) :
    Tendsto (fun t => ∫ K, ‖momenta (flight hR hD hc t (h2.toLp φ)) K -
      energyPhase c t ‖K‖ * L.outMomenta φ K‖ ^ 2) atTop (𝓝 0) := by
  refine (tendsto_momenta_flight hR hD hc (h2.toLp φ)).congr fun t => integral_congr_ae ?_
  filter_upwards [scatteringOperator_continuous hR hD hφ h2] with K hK
  rw [hK]

lemma memLp_outMomenta (hφ : Continuous φ) (h2 : MemLp φ 2) : MemLp (L.outMomenta φ) 2 :=
  (Lp.memLp (scatteringOperator hR hD (h2.toLp φ))).ae_eq (scatteringOperator_continuous hR hD hφ h2)

/-! ## B. The Bell test -/

/-- **`S` settles after the collision** for every continuous square-integrable amplitude, a Gaussian among them. -/
theorem tendsto_flight_bellS (hc : 0 < c) (hφ : Continuous φ) (h2 : MemLp φ 2) (p p' : Space3) (B : Set Space3)
    (h0 : 0 < branchWeight (volume.restrict B) (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x))
    (a₀ a₁ b₀ b₁ : ℝ) :
    Tendsto (fun t => echoCHSH c t (flight hR hD hc t (h2.toLp φ)) p p' B a₀ a₁ b₀ b₁) atTop
      (𝓝 (bellS (fun φA φB => packetCorr (volume.restrict B) (fun _ => splitter φA) (fun _ => splitter φB)
        (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)) a₀ a₁ b₀ b₁)) :=
  tendsto_echoCHSH (Ψ := fun t => flight hR hD hc t (h2.toLp φ)) (fun _ => Lp.memLp _) (memLp_outMomenta hR hD hφ h2)
    (tendsto_momenta_outMomenta hR hD hc hφ h2) p p' B h0 a₀ a₁ b₀ b₁

/-- **The best value of `S`** is `2√2` times the contrast of `outMomenta`. -/
theorem flight_chsh (hc : 0 < c) (hφ : Continuous φ) (h2 : MemLp φ 2) (p p' : Space3) (B : Set Space3) {α : ℝ}
    (hα : α = branchPhase (volume.restrict B) (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x))
    (h0 : 0 < branchWeight (volume.restrict B) (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)) :
    Tendsto (fun t => echoCHSH c t (flight hR hD hc t (h2.toLp φ)) p p' B α (α + Real.pi / 2) (3 * Real.pi / 4)
      (5 * Real.pi / 4)) atTop (𝓝 (2 * Real.sqrt 2 * visibility (volume.restrict B) (fun x => L.outMomenta φ (p + x))
        fun x => L.outMomenta φ (p' + x))) :=
  echo_chsh (Ψ := fun t => flight hR hD hc t (h2.toLp φ)) (fun _ => Lp.memLp _) (memLp_outMomenta hR hD hφ h2)
    (tendsto_momenta_outMomenta hR hD hc hφ h2) p p' B hα h0

omit hR hD in
/-- Near a wave number `k > 0` a continuous amplitude is the same as a packet on a range of energies. -/
lemma exists_packet_near (hφ : Continuous φ) {k : ℝ} (hk : 0 < k) :
    ∃ (k₁ k₂ : ℝ) (χ : Space3 → ℂ), IsPacket k₁ k₂ χ ∧ k ∈ Icc k₁ k₂ ∧ ∀ K : Space3, ‖K‖ ∈ Icc (k / 2) (2 * k) →
      χ K = φ K ∧ L.outMomenta χ K = L.outMomenta φ K ∧ L.scatteredMomenta χ K = L.scatteredMomenta φ K := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max (4 / k) (2 * k))
  have h1 : 4 ≤ n * k := (div_le_iff₀ hk).1 ((le_max_left _ _).trans hn)
  have h2 : 2 * k ≤ n := (le_max_right _ _).trans hn
  have h3 : ∀ q ∈ Icc (k / 2) (2 * k), cutRange n q = 1 := fun q hq => by
    have h4 : (n : ℝ) * (k / 2) ≤ n * q := mul_le_mul_of_nonneg_left hq.1 (by positivity)
    have h5 := hq.1
    have h6 := hq.2
    rw [cutRange, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
  refine ⟨_, _, cutPacket n φ, isPacket_cutPacket n hφ, ?_, fun K hK => ?_⟩
  · by_contra h
    have h4 := cutRange_eq_zero h
    rw [h3 k ⟨by linarith, by linarith⟩] at h4
    exact one_ne_zero h4
  · have a1 : cutPacket n φ K = φ K := by rw [cutPacket, h3 _ hK, Complex.ofReal_one, one_mul]
    have a2 : L.outMomenta (cutPacket n φ) K = L.outMomenta φ K := by
      rw [outMomenta_cutPacket, h3 _ hK, Complex.ofReal_one, one_mul]
    refine ⟨a1, a2, ?_⟩
    rw [outMomenta, outMomenta, a1] at a2
    exact add_left_cancel a2

/-- **Small selections in two directions**: `S` comes as close as one likes to its value for the amplitudes
`φ_out(kn)` and `φ_out(kn')`, the beam's atoms in these directions included. -/
theorem flight_chsh_small (hc : 0 < c) (hφ : Continuous φ) (h2 : MemLp φ 2) {k : ℝ} (hk : 0 < k) {n n' : Direction}
    (h0 : L.outMomenta φ (k • (n : Space3)) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop,
      directionCHSH (fun n => L.outMomenta φ (k • (n : Space3))) n n' - δ <
        echoCHSH c t (flight hR hD hc t (h2.toLp φ)) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) α
          (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨k₁, k₂, χ, h, -, hχ⟩ := exists_packet_near (L := L) hφ hk
  have near : ∀ (m : Direction) (x : Space3), ‖x‖ < k / 2 →
      L.outMomenta φ (k • (m : Space3) + x) = L.outMomenta χ (k • (m : Space3) + x) := fun m x hx => by
    have a1 := norm_add_le (k • (m : Space3)) x
    have a2 := norm_sub_le (k • (m : Space3) + x) x
    rw [add_sub_cancel_right] at a2
    rw [norm_ray hk] at a1 a2
    exact (hχ _ ⟨by linarith, by linarith⟩).2.1.symm
  rw [directionCHSH_eq (Or.inl h0)]
  exact echo_chsh_small (Ψ := fun t => flight hR hD hc t (h2.toLp φ)) (fun _ => Lp.memLp _) (memLp_outMomenta hR hD hφ h2)
    (tendsto_momenta_outMomenta hR hD hc hφ h2) (isPacket_outMomenta hR hD h).continuous (half_pos hk) (near n) (near n') h0 hδ

/-- The scattered atoms are spread nearly evenly, for any continuous amplitude. -/
lemma norm_scatteredMomenta_sub_le' (hφ : Continuous φ) {k A ρ : ℝ} {f₀ : ℂ} (hk : 0 < k) (hρ : 0 ≤ ρ)
    (hf : ∀ e n : Direction, ‖L.fullAmplitude k e n - f₀‖ ≤ ρ * ‖f₀‖)
    (hA : ∫ e : Direction, ‖φ (k • (e : Space3))‖ ∂solidAngle ≤ A * ‖∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle‖)
    (m : Direction) : ‖L.scatteredMomenta φ (k • (m : Space3)) - evenShare f₀ φ k‖ ≤ A * ρ * ‖evenShare f₀ φ k‖ := by
  obtain ⟨k₁, k₂, χ, h, hkm, hχ⟩ := exists_packet_near (L := L) hφ hk
  have on : ∀ e : Direction, ‖k • (e : Space3)‖ ∈ Icc (k / 2) (2 * k) := fun e => by
    rw [norm_ray hk]; exact ⟨by linarith, by linarith⟩
  have e1 : ∀ e : Direction, χ (k • (e : Space3)) = φ (k • (e : Space3)) := fun e => (hχ _ (on e)).1
  have h1 := norm_scatteredMomenta_sub_le hR hD h hkm hρ hf (A := A) (by simpa only [e1] using hA) m
  have e2 : evenShare f₀ χ k = evenShare f₀ φ k := by simp only [evenShare, e1]
  rwa [e2, (hχ _ (on m)).2.2] at h1

/-- **What the beam's atoms in the two directions cost**: if the amplitude hardly changes over the packet and the
directions, `|f - f₀| ≤ ρ|f₀|`, the beam does not cancel in the sum over its directions, `∫ |φ| ≤ A |∫ φ|`, and the
beam's amplitude in the two directions is at most `β` times the one of the scattered atoms, then
`S ≥ 2√2 (1 - 2ε²/(1 - ε)²)` with `ε = Aρ + β`. -/
theorem chsh_outMomenta_ge (hφ : Continuous φ) {k A ρ β : ℝ} {f₀ : ℂ} (hk : 0 < k) (hf₀ : f₀ ≠ 0) (hρ : 0 ≤ ρ)
    (hf : ∀ e n : Direction, ‖L.fullAmplitude k e n - f₀‖ ≤ ρ * ‖f₀‖)
    (hb : ∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle ≠ 0)
    (hA : ∫ e : Direction, ‖φ (k • (e : Space3))‖ ∂solidAngle ≤ A * ‖∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle‖)
    (hβ : 0 ≤ A * ρ + β) (hs : A * ρ + β < 1) {n n' : Direction} (hn : ‖φ (k • (n : Space3))‖ ≤ β * ‖evenShare f₀ φ k‖)
    (hn' : ‖φ (k • (n' : Space3))‖ ≤ β * ‖evenShare f₀ φ k‖) :
    L.outMomenta φ (k • (n : Space3)) ≠ 0 ∧
      2 * Real.sqrt 2 * (1 - 2 * (A * ρ + β) ^ 2 / (1 - (A * ρ + β)) ^ 2) ≤
        directionCHSH (fun n => L.outMomenta φ (k • (n : Space3))) n n' := by
  classical
  have hπ := Real.pi_pos
  have hg0 : 0 < ‖evenShare f₀ φ k‖ := by
    have := norm_pos_iff.2 hf₀
    have := norm_pos_iff.2 hb
    rw [norm_evenShare f₀ φ hk]; positivity
  have close := norm_scatteredMomenta_sub_le' hR hD hφ hk hρ hf hA
  generalize evenShare f₀ φ k = g at *
  have cl : ∀ m : Direction, ‖φ (k • (m : Space3))‖ ≤ β * ‖g‖ →
      ‖L.outMomenta φ (k • (m : Space3)) - g‖ ≤ (A * ρ + β) * ‖g‖ := fun m hm => by
    have h1 := norm_add_le (φ (k • (m : Space3))) (L.scatteredMomenta φ (k • (m : Space3)) - g)
    rw [outMomenta, add_sub_assoc]
    linarith [close m]
  -- only the two directions matter
  obtain ⟨F, hF⟩ : ∃ F : Direction → ℂ, ∀ m, F m = if m = n ∨ m = n' then L.outMomenta φ (k • (m : Space3)) else g :=
    ⟨_, fun _ => rfl⟩
  have hFc : ∀ m, ‖F m - g‖ ≤ (A * ρ + β) * ‖g‖ := fun m => by
    rw [hF]
    split_ifs with hm
    · rcases hm with rfl | rfl
      · exact cl _ hn
      · exact cl _ hn'
    · rw [sub_self, norm_zero]; positivity
  have hlt : (A * ρ + β) * ‖g‖ < ‖g‖ := by nlinarith
  have f1 : F n = L.outMomenta φ (k • (n : Space3)) := by rw [hF, ite_eq_left (Or.inl rfl)]
  have f2 : F n' = L.outMomenta φ (k • (n' : Space3)) := by rw [hF, ite_eq_left (Or.inr rfl)]
  have h1 := chsh_ge_of_close hFc hlt n n'
  have h2 : directionCHSH F n n' = directionCHSH (fun n => L.outMomenta φ (k • (n : Space3))) n n' := by
    simp only [directionCHSH, f1, f2]
  refine ⟨by rw [← f1]; exact norm_pos_iff.1 (norm_pos_of_close hFc hlt n).2, ?_⟩
  rw [← h2]
  refine le_trans (le_of_eq ?_) h1
  have : ‖g‖ - (A * ρ + β) * ‖g‖ = (1 - (A * ρ + β)) * ‖g‖ := by ring
  rw [this, mul_pow, mul_pow]
  have := hg0.ne'
  have : (1 - (A * ρ + β)) ≠ 0 := (sub_pos.2 hs).ne'
  field_simp

end Momenta

end LongTail

/-! ## C. Slow pairs -/

private lemma continuousAt_bound {β : ℝ} (hβ : β < 1) :
    ContinuousAt (fun u : ℝ => 2 * Real.sqrt 2 * (1 - 2 * u ^ 2 / (1 - u) ^ 2)) β := by
  have d1 : Continuous fun u : ℝ => 2 * u ^ 2 := by fun_prop
  have d2 : Continuous fun u : ℝ => (1 - u) ^ 2 := by fun_prop
  have d3 : ContinuousAt (fun u : ℝ => 2 * u ^ 2 / (1 - u) ^ 2) β :=
    d1.continuousAt.div d2.continuousAt (pow_ne_zero 2 (sub_pos.2 hβ).ne')
  exact continuousAt_const.mul (continuousAt_const.sub d3)

/-- A small enough share of the beam costs `S` less than `δ/2`. -/
lemma exists_small_share {δ : ℝ} (hδ : 0 < δ) : ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      2 * Real.sqrt 2 - δ / 2 < 2 * Real.sqrt 2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) := by
  have c1 := continuousAt_bound (zero_lt_one (α := ℝ))
  have h1 := c1.eventually (lt_mem_nhds (show 2 * Real.sqrt 2 - δ / 2 <
    2 * Real.sqrt 2 * (1 - 2 * 0 ^ 2 / (1 - 0) ^ 2) by norm_num; exact hδ))
  obtain ⟨u, ⟨a, b⟩, d⟩ := ((h1.and (gt_mem_nhds (zero_lt_one (α := ℝ)))).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨u, d, b, a⟩

namespace SixTail

variable {L : LongTail} {D R κ : ℝ} (H : SixTail L D R κ)
include H

/-- **How slow is slow enough**: below some `k₀` the amplitude is so nearly the same for all beams and directions, and so
nearly as large as `|a|`, that both together cost `S` less than `δ/2`. -/
lemma exists_slow (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) (A : ℝ) {β δ : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β < 1) (hδ : 0 < δ) :
    ∃ ρ k₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ |A| * ρ + β / (1 - ρ) ∧ |A| * ρ + β / (1 - ρ) < 1 ∧
      2 * Real.sqrt 2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - δ / 2 <
        2 * Real.sqrt 2 * (1 - 2 * (|A| * ρ + β / (1 - ρ)) ^ 2 / (1 - (|A| * ρ + β / (1 - ρ))) ^ 2) ∧
      ((1 + (|A| * ρ + β / (1 - ρ))) / (1 - (|A| * ρ + β / (1 - ρ)))) ^ 2 ≤ 22 / 21 * ((1 + β) / (1 - β)) ^ 2 ∧
      20 / 21 * (1 - β) ≤ (1 - ρ) * (1 - (|A| * ρ + β / (1 - ρ))) ∧ 0 < k₀ ∧
      ∀ k ∈ Ioo 0 k₀, L.amplitude k ≠ 0 ∧ (1 - ρ) * |L.scatteringLength| < ‖L.amplitude k‖ ∧
        ∀ e n : Direction, ‖L.fullAmplitude k e n - L.amplitude k‖ ≤ ρ * ‖L.amplitude k‖ := by
  have ha' : 0 < |L.scatteringLength| := abs_pos.2 ha
  obtain ⟨ρ, hρ, hρ1, hpos, hs, hv, hF, hG⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ |A| * ρ + β / (1 - ρ) ∧ |A| * ρ + β / (1 - ρ) < 1 ∧
      2 * Real.sqrt 2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - δ / 2 <
        2 * Real.sqrt 2 * (1 - 2 * (|A| * ρ + β / (1 - ρ)) ^ 2 / (1 - (|A| * ρ + β / (1 - ρ))) ^ 2) ∧
      ((1 + (|A| * ρ + β / (1 - ρ))) / (1 - (|A| * ρ + β / (1 - ρ)))) ^ 2 ≤ 22 / 21 * ((1 + β) / (1 - β)) ^ 2 ∧
      20 / 21 * (1 - β) ≤ (1 - ρ) * (1 - (|A| * ρ + β / (1 - ρ))) := by
    have c0 : ContinuousAt (fun ρ : ℝ => 1 - ρ) 0 := (continuous_const.sub continuous_id).continuousAt
    have c1 : ContinuousAt (fun ρ : ℝ => |A| * ρ + β / (1 - ρ)) 0 :=
      (continuous_const.mul continuous_id).continuousAt.add
        (continuousAt_const.div c0 (show (1 : ℝ) - 0 ≠ 0 by rw [sub_zero]; exact one_ne_zero))
    have e0 : |A| * 0 + β / (1 - 0) = β := by simp
    have c2 := continuousAt_bound hβ1
    have t1 : Tendsto (fun ρ : ℝ => |A| * ρ + β / (1 - ρ)) (𝓝 0) (𝓝 β) := by
      have := c1.tendsto
      rwa [e0] at this
    obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun u : ℝ => 2 * Real.sqrt 2 * (1 - 2 * u ^ 2 / (1 - u) ^ 2) := ⟨_, rfl⟩
    rw [← hF] at c2
    have t2 : Tendsto (fun ρ : ℝ => F (|A| * ρ + β / (1 - ρ))) (𝓝 0) (𝓝 (F β)) := c2.tendsto.comp t1
    have h1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), F β - δ / 2 < F (|A| * ρ + β / (1 - ρ)) :=
      t2.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hδ)))
    simp only [hF] at h1
    have h2 := t1.eventually (gt_mem_nhds hβ1)
    have hb0 : 0 < 1 - β := sub_pos.2 hβ1
    have c3 : ContinuousAt (fun u : ℝ => ((1 + u) / (1 - u)) ^ 2) β := by
      have d1 : ContinuousAt (fun u : ℝ => 1 + u) β := by fun_prop
      have d2 : ContinuousAt (fun u : ℝ => 1 - u) β := by fun_prop
      exact (d1.div d2 hb0.ne').pow 2
    have h3 := (c3.tendsto.comp t1).eventually (gt_mem_nhds (show ((1 + β) / (1 - β)) ^ 2 < 22 / 21 * ((1 + β) / (1 - β)) ^ 2 by
      have : 0 < ((1 + β) / (1 - β)) ^ 2 := by positivity
      linarith))
    have t3 : Tendsto (fun ρ : ℝ => (1 - ρ) * (1 - (|A| * ρ + β / (1 - ρ)))) (𝓝 0) (𝓝 ((1 - 0) * (1 - β))) :=
      c0.tendsto.mul (t1.const_sub 1)
    have h4 := t3.eventually (lt_mem_nhds (show 20 / 21 * (1 - β) < (1 - 0) * (1 - β) by linarith))
    obtain ⟨ρ, ⟨⟨⟨⟨a, b⟩, f⟩, g⟩, d⟩, e⟩ := (((((h1.and h2).and h3).and h4).and (gt_mem_nhds (zero_lt_one (α := ℝ)))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have e' : 0 < ρ := e
    have : 0 < 1 - ρ := sub_pos.2 d
    exact ⟨ρ, e', d, by positivity, b, a, f.le, g.le⟩
  obtain ⟨k₀, hk₀, hiso⟩ := H.exists_isotropic h0 ha hρ
  -- at low energy the size of the amplitude is `|a|`
  have low : ∀ᶠ k in 𝓝[>] (0 : ℝ), (1 - ρ) * |L.scatteringLength| < ‖L.amplitude k‖ := by
    have h1 := ((L.tendsto_amplitude h0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).norm
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg] at h1
    exact h1.eventually (lt_mem_nhds (by nlinarith))
  obtain ⟨k₁, hk₁, hlow⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 low
  refine ⟨ρ, min k₀ k₁, hρ, hρ1, hpos, hs, hv, hF, hG, lt_min hk₀ hk₁, fun k hk => ?_⟩
  obtain ⟨hf₀, hf⟩ := hiso k ⟨hk.1, hk.2.trans_le (min_le_left _ _)⟩
  exact ⟨hf₀, hlow ⟨hk.1, hk.2.trans_le (min_le_right _ _)⟩, hf⟩

/-- **Slow pairs, with the beam's atoms in the two directions**: if the beam's amplitude there is at most `β < 1`
times the one of the scattered atoms, `(k|a|/2π) |∫ φ(ke) dΩ(e)|` with the scattering length `a`, then for every
`δ > 0` a slow enough pair gives `S > 2√2 (1 - 2β²/(1 - β)²) - δ`, for all small enough selections and late enough
times. -/
theorem flight_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) (A : ℝ) {β δ : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β < 1) (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ {φ : Space3 → ℂ} {c : ℝ} (_ : Continuous φ) (h2 : MemLp φ 2 volume) (hc : 0 < c), ∀ k ∈ Ioo 0 k₀,
      ∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle ≠ 0 →
      ∫ e : Direction, ‖φ (k • (e : Space3))‖ ∂solidAngle ≤
        A * ‖∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle‖ →
      ∀ n n' : Direction,
        ‖φ (k • (n : Space3))‖ ≤ β * (k / (2 * Real.pi) * (|L.scatteringLength| *
          ‖∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle‖)) →
        ‖φ (k • (n' : Space3))‖ ≤ β * (k / (2 * Real.pi) * (|L.scatteringLength| *
          ‖∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle‖)) →
        ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop, 2 * Real.sqrt 2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - δ <
          echoCHSH c t (LongTail.flight H.core_lt H.tail_le hc t (h2.toLp φ)) (k • (n : Space3)) (k • (n' : Space3))
            (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  have hπ := Real.pi_pos
  obtain ⟨ρ, k₀, hρ, hρ1, hpos, hs, hv, -, -, hk₀, hslow⟩ := H.exists_slow h0 ha A hβ hβ1 hδ
  refine ⟨k₀, hk₀, fun {φ c} hφ h2 hc k hk hb hA n n' hn hn' => ?_⟩
  obtain ⟨hf₀, hl, hf⟩ := hslow k hk
  have hk0 := hk.1
  have share : β * (k / (2 * Real.pi) * (|L.scatteringLength| * ‖∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle‖)) ≤
      β / (1 - ρ) * ‖evenShare (L.amplitude k) φ k‖ := by
    rw [norm_evenShare _ φ hk0]
    have h1 : 0 < 1 - ρ := sub_pos.2 hρ1
    have h3 : |L.scatteringLength| ≤ ‖L.amplitude k‖ / (1 - ρ) := (le_div_iff₀ h1).2 (by linarith)
    calc _ ≤ β * (k / (2 * Real.pi) * (‖L.amplitude k‖ / (1 - ρ) * ‖∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle‖)) := by
          gcongr
      _ = _ := by field_simp
  have hA' : ∫ e : Direction, ‖φ (k • (e : Space3))‖ ∂solidAngle ≤
      |A| * ‖∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle‖ :=
    hA.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg _))
  obtain ⟨hne, hge⟩ := LongTail.chsh_outMomenta_ge H.core_lt H.tail_le hφ hk0 hf₀ hρ.le hf hb hA' hpos hs
    (hn.trans share) (hn'.trans share)
  obtain ⟨η₀, hη₀, hη⟩ := LongTail.flight_chsh_small H.core_lt H.tail_le hc hφ h2 hk0 (n' := n') hne (half_pos hδ)
  refine ⟨η₀, hη₀, fun η hηm => ?_⟩
  obtain ⟨α, hα⟩ := hη η hηm
  refine ⟨α, hα.mono fun t ht => ?_⟩
  linarith

end SixTail

/-! ## D. The Gaussian packet -/

/-- On the sphere through its centre a Gaussian amplitude is `e^{-(sk)²|e - n₀|²}`. -/
lemma gaussianPacket_ray (s : ℝ) {k : ℝ} (hk : 0 < k) (n₀ e : Direction) :
    gaussianPacket s (k • (n₀ : Space3)) 0 (k • (e : Space3)) =
      (Real.exp (-((s * k) ^ 2 * ‖(e : Space3) - n₀‖ ^ 2)) : ℝ) := by
  rw [gaussianPacket, inner_zero_right, ← smul_sub, norm_smul, Real.norm_of_nonneg hk.le]
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
  congr 2
  ring

/-- The Gaussian beam summed over its directions. -/
lemma integral_gaussianPacket_ray {s k : ℝ} (hs : 0 < s) (hk : 0 < k) (n₀ : Direction) :
    ∫ e : Direction, gaussianPacket s (k • (n₀ : Space3)) 0 (k • (e : Space3)) ∂solidAngle =
      (Real.pi * (1 - Real.exp (-(4 * (s * k) ^ 2))) / (s * k) ^ 2 : ℝ) := by
  simp only [gaussianPacket_ray s hk]
  rw [integral_complex_ofReal, integral_exp_beam (mul_pos hs hk).ne']

namespace SixTail

variable {L : LongTail} {D R κ : ℝ} (H : SixTail L D R κ)
include H

/-- **The Bell test on a colliding Gaussian packet** about the wave vector `kn₀`, with the amplitude
`e^{-s²|K - kn₀|²}`. In a direction `n` the beam has the share `2(sk)² e^{-(sk)²|n - n₀|²} / (k|a|(1 - e^{-4(sk)²}))`
of the amplitude of the scattered atoms. If this is at most `β < 1` in both directions, a slow enough pair gives
`S > 2√2 (1 - 2β²/(1 - β)²) - δ`. -/
theorem gaussian_chsh (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {β δ : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (n₀ n n' : Direction),
      2 * (s * k) ^ 2 * Real.exp (-((s * k) ^ 2 * ‖(n : Space3) - n₀‖ ^ 2)) ≤
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * (s * k) ^ 2)))) →
      2 * (s * k) ^ 2 * Real.exp (-((s * k) ^ 2 * ‖(n' : Space3) - n₀‖ ^ 2)) ≤
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * (s * k) ^ 2)))) →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop, 2 * Real.sqrt 2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - δ <
        echoCHSH c t (LongTail.flight H.core_lt H.tail_le hc t (gaussian hs (k • (n₀ : Space3)) 0)) (k • (n : Space3))
          (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  have hπ := Real.pi_pos
  obtain ⟨k₀, hk₀, hmain⟩ := H.flight_chsh_near_max h0 ha 1 hβ hβ1 hδ
  refine ⟨k₀, hk₀, fun k hk s c hs hc n₀ n n' hn hn' => ?_⟩
  have hk0 := hk.1
  have hx : 0 < s * k := mul_pos hs hk0
  have hE : 0 < 1 - Real.exp (-(4 * (s * k) ^ 2)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith [pow_pos hx 2]
  have hI := integral_gaussianPacket_ray hs hk0 n₀
  have hIp : 0 < Real.pi * (1 - Real.exp (-(4 * (s * k) ^ 2))) / (s * k) ^ 2 := by positivity
  have hIn : ‖∫ e : Direction, gaussianPacket s (k • (n₀ : Space3)) 0 (k • (e : Space3)) ∂solidAngle‖ =
      Real.pi * (1 - Real.exp (-(4 * (s * k) ^ 2))) / (s * k) ^ 2 := by
    rw [hI, Complex.norm_real, Real.norm_of_nonneg hIp.le]
  have hnorm : ∀ e : Direction, ‖gaussianPacket s (k • (n₀ : Space3)) 0 (k • (e : Space3))‖ =
      Real.exp (-((s * k) ^ 2 * ‖(e : Space3) - n₀‖ ^ 2)) := fun e => by
    rw [gaussianPacket_ray s hk0, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have conv : ∀ m : Direction, 2 * (s * k) ^ 2 * Real.exp (-((s * k) ^ 2 * ‖(m : Space3) - n₀‖ ^ 2)) ≤
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * (s * k) ^ 2)))) →
      ‖gaussianPacket s (k • (n₀ : Space3)) 0 (k • (m : Space3))‖ ≤ β * (k / (2 * Real.pi) * (|L.scatteringLength| *
          ‖∫ e : Direction, gaussianPacket s (k • (n₀ : Space3)) 0 (k • (e : Space3)) ∂solidAngle‖)) := fun m hm => by
    rw [hnorm, hIn]
    have e : β * (k / (2 * Real.pi) * (|L.scatteringLength| * (Real.pi * (1 - Real.exp (-(4 * (s * k) ^ 2))) / (s * k) ^ 2))) =
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * (s * k) ^ 2)))) / (2 * (s * k) ^ 2) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨g1, -, g3⟩ := gaussianPacket_facts hs (k • (n₀ : Space3)) 0
  refine hmain g1 g3 hc k hk ?_ ?_ n n' (conv n hn) (conv n' hn')
  · rw [← norm_pos_iff, hIn]; exact hIp
  · simp only [hnorm]
    rw [hIn, integral_exp_beam hx.ne', one_mul]

/-- **`S > 2√2 - δ` for a Gaussian packet**: for every `δ > 0`, a pair that is slow enough and has a narrow enough
spread of momenta (`s` large) breaks the Bell inequality this strongly, in any two directions other than the beam's. -/
theorem gaussian_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ n₀ n n' : Direction, n ≠ n₀ → n' ≠ n₀ → ∃ s₀ > (0 : ℝ),
      ∀ {s c : ℝ} (hs : 0 < s) (hc : 0 < c), s₀ < s →
        ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop, 2 * Real.sqrt 2 - δ <
          echoCHSH c t (LongTail.flight H.core_lt H.tail_le hc t (gaussian hs (k • (n₀ : Space3)) 0)) (k • (n : Space3))
            (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨β, hβ, hβ1, hv⟩ := exists_small_share hδ
  obtain ⟨k₀, hk₀, hmain⟩ := H.gaussian_chsh h0 ha hβ.le hβ1 (half_pos hδ)
  refine ⟨k₀, hk₀, fun k hk n₀ n n' hn hn' => ?_⟩
  have hk0 := hk.1
  have ha' : 0 < |L.scatteringLength| := abs_pos.2 ha
  -- the beam's share falls faster than any power
  have share : ∀ m : Direction, m ≠ n₀ → ∀ᶠ s : ℝ in atTop,
      2 * (s * k) ^ 2 * Real.exp (-((s * k) ^ 2 * ‖(m : Space3) - n₀‖ ^ 2)) ≤
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * (s * k) ^ 2)))) := fun m hm => by
    have hd : 0 < ‖(m : Space3) - n₀‖ ^ 2 := by
      have : (m : Space3) - n₀ ≠ 0 := sub_ne_zero.2 fun h => hm (Subtype.ext h)
      have := norm_pos_iff.2 this
      positivity
    have t0 : Tendsto (fun s : ℝ => (s * k) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_mul_const hk0)
    have t1 : Tendsto (fun x : ℝ => 2 * x * Real.exp (-(x * ‖(m : Space3) - n₀‖ ^ 2))) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.atTop_mul_const hd)
      have h2 := h1.const_mul (2 / ‖(m : Space3) - n₀‖ ^ 2)
      rw [mul_zero] at h2
      refine h2.congr fun x => ?_
      simp only [Function.comp, id, pow_one]
      have := hd.ne'
      generalize ‖(m : Space3) - n₀‖ ^ 2 = d at *
      field_simp
    have t2 : Tendsto (fun x : ℝ => β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * x))))) atTop
        (𝓝 (β * (k * |L.scatteringLength| * (1 - 0)))) := by
      refine ((tendsto_const_nhds.sub ?_).const_mul _).const_mul _
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    exact ((t1.comp t0).eventually_lt (t2.comp t0) (by rw [sub_zero, mul_one]; positivity)).mono fun s hs => hs.le
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((share n hn).and (share n' hn'))
  refine ⟨max s₀ 1, lt_max_of_lt_right one_pos, fun {s c} hs hc hlt => ?_⟩
  obtain ⟨a, b⟩ := hs₀ s ((le_max_left _ _).trans hlt.le)
  obtain ⟨η₀, hη₀, hη⟩ := hmain k hk hs hc n₀ n n' a b
  refine ⟨η₀, hη₀, fun η hηm => ?_⟩
  obtain ⟨α, hα⟩ := hη η hηm
  exact ⟨α, hα.mono fun t ht => by linarith⟩

end SixTail

end PhyslibColdAtoms.Scattering
