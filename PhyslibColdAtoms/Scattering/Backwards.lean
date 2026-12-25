/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.OnlySolution

/-!
# A collision run backwards

## Overview

The equation of motion of two atoms has no direction of time: the complex conjugate of a solution, run
backwards, is again a solution. So the scattering can be undone. The amplitudes `φ` before the collision
become `φ_out` after it, and
`φ_in(K) = θ(K) - (i|K|/2π) ∫ θ(|K|e) f*(|K|, e → K/|K|) dΩ(e)`
are the amplitudes that become a chosen `θ`. So every free packet after a collision comes from exactly one
free packet before it.

## Key results

* `add_scattered_backwards` : on a sphere of momenta, scattering with `f*` undoes scattering with `f`.
* `LongTail.inMomenta`, `LongTail.isPacket_inMomenta` : the amplitudes before the collision that end as `θ`.
* `LongTail.outMomenta_inMomenta`, `LongTail.inMomenta_outMomenta` : one undoes the other.
* `LongTail.existsUnique_incoming` : **every outgoing packet has exactly one incoming one**.
* `LongTail.packet_ends_as` : the packet of exact waves that ends as the free packet `θ`.
* `LongTail.IsFlight.reversed` : a solution run backwards is a solution.
* `LongTail.packet_reversed` : **the packet run backwards is again a packet of exact waves**, and it starts
  with the reversed momenta of the atoms after the collision.
* `LongTail.IsFlight.eq_packet_of_end` : **the free packet long after the collision fixes the whole flight**.

## Hypotheses

Those of `AtomsConserved` for the amplitudes: a core with the wave zero on it, a bounded potential, and
`|U| ≤ D/r⁶` from some distance on; continuous amplitudes that are zero except for wave numbers from `k₁ > 0`
to `k₂`. For solutions in general, those of `OnlySolution`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Laplacian
open scoped Topology ComplexConjugate

/-! ## A. One sphere of momenta -/

section Sphere

/-- What the scattering with `F` makes of the atoms scattered with `F*`. -/
private lemma integral_twice {F : Direction → Direction → ℂ} {g : Direction → ℂ} {a : ℝ}
    (hF : Continuous fun y : Direction × Direction => F y.1 y.2) (hg : Continuous g) (hs : ∀ e n, F e n = F n e)
    (ho : ∀ e e', ∫ n, F e n * conj (F e' n) ∂solidAngle = (a * (F e e').im : ℝ)) (n : Direction) :
    ∫ m, (∫ e, g e * conj (F e m) ∂solidAngle) * F m n ∂solidAngle =
      a * ∫ e, g e * ((F e n).im : ℝ) ∂solidAngle := by
  have c0 : Continuous fun y : Direction × Direction => conj (F y.2 y.1) :=
    Complex.continuous_conj.comp (continuous_swap hF)
  have c2 : Continuous fun y : Direction × Direction => F y.1 n :=
    (continuous_right (K := fun a b => F b a) (continuous_swap hF) n).comp continuous_fst
  have c1 : Continuous fun y : Direction × Direction => g y.2 * conj (F y.2 y.1) * F y.1 n :=
    ((hg.comp continuous_snd).mul c0).mul c2
  have e1 : ∀ m, (∫ e, g e * conj (F e m) ∂solidAngle) * F m n =
      ∫ e, g e * conj (F e m) * F m n ∂solidAngle := fun m => (integral_mul_const _ _).symm
  simp only [e1]
  rw [integral_directions_swap (F := fun m e => g e * conj (F e m) * F m n) c1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  dsimp only
  calc ∫ m, g e * conj (F e m) * F m n ∂solidAngle
      = ∫ m, g e * (F n m * conj (F e m)) ∂solidAngle :=
        integral_congr_ae (ae_of_all _ fun m => by dsimp only; rw [hs m n]; ring)
    _ = _ := by rw [integral_const_mul, ho, hs n e]; push_cast; ring

variable {f : ℕ → ℂ} {k : ℝ} {g : Direction → ℂ}

/-- **Scattering with `f*` undoes scattering with `f`** on a sphere of momenta. -/
theorem add_scattered_backwards (hs : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * ‖f l‖) (hk : 0 < k)
    (hu : ∀ l, (f l).im = k * ‖f l‖ ^ 2) (hg : Continuous g) {b : Direction → ℂ}
    (hb : ∀ n, b n = g n - Complex.I * k / (2 * Real.pi) * ∫ e, g e * conj (waveSum f e n) ∂solidAngle)
    (n : Direction) :
    b n + Complex.I * k / (2 * Real.pi) * ∫ e, b e * waveSum f e n ∂solidAngle = g n := by
  have cF := continuous_waveSum hs
  have cc := Complex.continuous_conj
  have cn : Continuous fun e => waveSum f e n := continuous_right (K := fun a b => waveSum f b a) (continuous_swap cF) n
  have cB : Continuous fun m => ∫ e, g e * conj (waveSum f e m) ∂solidAngle :=
    continuous_integral_directions (F := fun m e => g e * conj (waveSum f e m))
      ((hg.comp continuous_snd).mul (cc.comp (continuous_swap cF)))
  have ic : ∀ {u : Direction → ℂ}, Continuous u → Integrable u solidAngle := fun hu =>
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 := integral_twice cF hg (waveSum_symm f) (integral_waveSum_mul_conj hs hk hu) n
  have i1 : Integrable (fun e => g e * waveSum f e n) solidAngle := ic (hg.mul cn)
  have i2 : Integrable (fun e => g e * conj (waveSum f e n)) solidAngle := ic (hg.mul (cc.comp cn))
  have i3 : Integrable (fun m => Complex.I * k / (2 * Real.pi) *
      ((∫ e, g e * conj (waveSum f e m) ∂solidAngle) * waveSum f m n)) solidAngle := (ic (cB.mul cn)).const_mul _
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : ∫ e, b e * waveSum f e n ∂solidAngle = (∫ e, g e * waveSum f e n ∂solidAngle) -
      Complex.I * k / (2 * Real.pi) * ((4 * Real.pi / k : ℝ) * ∫ e, g e * ((waveSum f e n).im : ℝ) ∂solidAngle) := by
    rw [← h2, ← integral_const_mul, ← integral_sub i1 i3]
    exact integral_congr_ae (ae_of_all _ fun e => by dsimp only; rw [hb]; ring)
  have e2 : (∫ e, g e * waveSum f e n ∂solidAngle) - ∫ e, g e * conj (waveSum f e n) ∂solidAngle =
      2 * Complex.I * ∫ e, g e * ((waveSum f e n).im : ℝ) ∂solidAngle := by
    rw [← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    dsimp only
    rw [← mul_sub, Complex.sub_conj]; push_cast; ring
  rw [e1, hb n]
  generalize (∫ e, g e * waveSum f e n ∂solidAngle) = A at *
  generalize (∫ e, g e * conj (waveSum f e n) ∂solidAngle) = B at *
  generalize (∫ e, g e * ((waveSum f e n).im : ℝ) ∂solidAngle) = C at *
  rw [sub_eq_iff_eq_add.1 e2]
  push_cast
  field_simp
  ring_nf

end Sphere

namespace LongTail

variable {L : LongTail} {φ θ : Space3 → ℂ} {c : ℝ} {D R k₁ k₂ : ℝ}

/-! ## B. The amplitudes before the collision -/

/-- The complex conjugate amplitudes are a packet too. -/
lemma _root_.PhyslibColdAtoms.Scattering.IsPacket.conj (h : IsPacket k₁ k₂ φ) : IsPacket k₁ k₂ fun K => conj (φ K) :=
  ⟨h.pos, h.le, Complex.continuous_conj.comp h.continuous, fun K hK => by rw [h.range K hK, map_zero]⟩

/-- Reversed momenta are a packet too. -/
lemma _root_.PhyslibColdAtoms.Scattering.IsPacket.neg (h : IsPacket k₁ k₂ φ) : IsPacket k₁ k₂ fun K => φ (-K) :=
  ⟨h.pos, h.le, h.continuous.comp continuous_neg, fun K hK => h.range _ fun hs => hK (by
    simpa only [shell, mem_ofPred_eq, norm_neg] using hs)⟩

/-- **The amplitudes before the collision that end as `θ`**: the scattering of the conjugate, conjugated. -/
noncomputable def inMomenta (L : LongTail) (θ : Space3 → ℂ) (K : Space3) : ℂ :=
  conj (L.outMomenta (fun K => conj (θ K)) K)

/-- On the sphere `|K| = k` they are the beam `θ` and what `f*` scatters out of it, with a minus sign. -/
lemma inMomenta_smul (θ : Space3 → ℂ) (n : Direction) {k : ℝ} (hk : 0 < k) :
    L.inMomenta θ (k • (n : Space3)) = θ (k • (n : Space3)) -
      Complex.I * k / (2 * Real.pi) * ∫ e : Direction, θ (k • (e : Space3)) * conj (L.fullAmplitude k e n) ∂solidAngle := by
  rw [inMomenta, outMomenta, scatteredMomenta_smul _ n hk, map_add, map_mul, ← integral_conj]
  simp only [map_mul, map_div₀, Complex.conj_conj, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

variable (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
include hR hD

/-- **The amplitudes before the collision are a packet with the same energies.** -/
theorem isPacket_inMomenta (h : IsPacket k₁ k₂ θ) : IsPacket k₁ k₂ (L.inMomenta θ) :=
  (isPacket_outMomenta hR hD h.conj).conj

private lemma outMomenta_inMomenta_smul (h : IsPacket k₁ k₂ θ) {k : ℝ} (hk : 0 < k) (n : Direction) :
    L.outMomenta (L.inMomenta θ) (k • (n : Space3)) = θ (k • (n : Space3)) := by
  have hg : Continuous fun n : Direction => θ (k • (n : Space3)) :=
    h.continuous.comp (continuous_subtype_val.const_smul k)
  have ea : ∀ e n : Direction, L.fullAmplitude k e n = waveSum (fun l => L.partialAmplitude l k) e n := fun _ _ => rfl
  have hb : ∀ n : Direction, L.inMomenta θ (k • (n : Space3)) = θ (k • (n : Space3)) - Complex.I * k / (2 * Real.pi) *
      ∫ e : Direction, θ (k • (e : Space3)) * conj (waveSum (fun l => L.partialAmplitude l k) e n) ∂solidAngle :=
    fun n => by rw [inMomenta_smul θ n hk]; simp only [ea]
  rw [outMomenta, scatteredMomenta_smul _ n hk]
  simp only [ea]
  have hs := summable_partialAmplitude hR hD hk
  have hu := im_partialAmplitude hR hD hk
  exact add_scattered_backwards (b := fun n : Direction => L.inMomenta θ (k • (n : Space3))) hs hk hu hg hb n

/-- **The collision turns `φ_in` into `θ`.** -/
theorem outMomenta_inMomenta (h : IsPacket k₁ k₂ θ) : L.outMomenta (L.inMomenta θ) = θ := by
  funext K
  by_cases hK : K ∈ shell k₁ k₂
  swap
  · rw [(isPacket_outMomenta hR hD (isPacket_inMomenta hR hD h)).range K hK, h.range K hK]
  have hk : 0 < ‖K‖ := h.pos.trans_le hK.1
  obtain ⟨n, hn⟩ : ∃ n : Direction, K = ‖K‖ • (n : Space3) :=
    ⟨⟨‖K‖⁻¹ • K, by simp [norm_smul, hk.ne']⟩, by simp [smul_smul, hk.ne']⟩
  have h1 := outMomenta_inMomenta_smul hR hD h hk n
  rwa [← hn] at h1

/-- **The amplitudes before a collision are recovered from those after it.** -/
theorem inMomenta_outMomenta (h : IsPacket k₁ k₂ φ) : L.inMomenta (L.outMomenta φ) = φ := by
  have h1 := outMomenta_inMomenta hR hD h.conj
  have e : L.inMomenta (fun K => conj (φ K)) = fun K => conj (L.outMomenta φ K) := by
    funext K
    have e1 : (fun K => conj (conj (φ K))) = φ := funext fun K => Complex.conj_conj _
    rw [inMomenta, e1]
  rw [e] at h1
  funext K
  rw [inMomenta, h1, Complex.conj_conj]

/-- **Every outgoing packet has exactly one incoming one**: for all amplitudes `θ` after the collision there
are amplitudes before it that become `θ`, and no others do. -/
theorem existsUnique_incoming (h : IsPacket k₁ k₂ θ) : ∃! φ, IsPacket k₁ k₂ φ ∧ L.outMomenta φ = θ :=
  ⟨L.inMomenta θ, ⟨isPacket_inMomenta hR hD h, outMomenta_inMomenta hR hD h⟩, fun φ hφ => by
    rw [← hφ.2, inMomenta_outMomenta hR hD hφ.1]⟩

/-- The incoming packet holds as many atoms as the outgoing one. -/
theorem integral_norm_sq_inMomenta (h : IsPacket k₁ k₂ θ) : ∫ K, ‖L.inMomenta θ K‖ ^ 2 = ∫ K, ‖θ K‖ ^ 2 := by
  rw [← integral_norm_sq_outMomenta hR hD (isPacket_inMomenta hR hD h), outMomenta_inMomenta hR hD h]

/-- **The start that makes a chosen end**: the packet of exact waves with the amplitudes `φ_in` is the free
packet `θ` long after the collision. -/
theorem packet_ends_as (h : IsPacket k₁ k₂ θ) (hc : 0 < c) :
    Tendsto (fun t => ∫ x, ‖L.wholePacket (L.inMomenta θ) c t x - freePacket θ c t x‖ ^ 2) atTop (𝓝 0) := by
  have := packet_out (c := c) hR hD (isPacket_inMomenta hR hD h) hc
  rwa [outMomenta_inMomenta hR hD h] at this

omit hR hD

/-! ## C. Backwards in time -/

/-- **A solution run backwards is a solution**: with `Ψ(x, t)` also its conjugate `Ψ*(x, -t)`. -/
theorem IsFlight.reversed {Ψ : ℝ → Space3 → ℂ} (h : L.IsFlight c Ψ) : L.IsFlight c fun t x => conj (Ψ (-t) x) where
  continuousOn := Complex.continuous_conj.comp_continuousOn (h.continuousOn.comp
    (f := fun p : ℝ × Space3 => (-p.1, p.2)) (by fun_prop) fun p hp => ⟨mem_univ _, hp.2⟩)
  core s T ε hε := by
    filter_upwards [h.core (-T) (-s) ε hε] with x hx t ht
    rw [RCLike.norm_conj]
    exact hx (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  atoms s T := by
    obtain ⟨M, hM⟩ := h.atoms (-T) (-s)
    refine ⟨M, fun t ht => ?_⟩
    simp only [RCLike.norm_conj]
    exact hM (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  equation ζ hζ t := by
    have e : ∀ (w : Space3 → ℝ) (t : ℝ), ∫ x, w x • conj (Ψ (-t) x) = conj (∫ x, w x • Ψ (-t) x) := fun w t => by
      rw [← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [Complex.real_smul, map_mul, Complex.conj_ofReal])
    simp only [e]
    have h1 : HasDerivAt (fun t => conj (∫ x, ζ x • Ψ (-t) x))
        (conj ((-1 : ℝ) • (-(Complex.I * c) * ∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • Ψ (-t) x))) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t ((h.equation ζ hζ (-t)).scomp t (hasDerivAt_neg t))
    convert h1 using 1
    simp

/-- The free packet run backwards has the reversed momenta. -/
lemma freePacket_reversed (φ : Space3 → ℂ) (c t : ℝ) (x : Space3) :
    freePacket (fun K => conj (φ (-K))) c t x = conj (freePacket φ c (-t) x) := by
  rw [freePacket, freePacket, superpose, superpose, ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun K => ?_)
  simp only [energyPhase, norm_neg, neg_neg, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal,
    inner_neg_left]
  congr 2
  · push_cast; ring_nf
  · push_cast; ring_nf

include hR hD

/-- Long after the collision, beyond the core. -/
lemma packet_out_beyond (h : IsPacket k₁ k₂ φ) (hc : 0 < c) : Tendsto (fun t => ∫ x in {x : Space3 | L.core < ‖x‖},
    ‖L.packet φ c t x - freePacket (L.outMomenta φ) c t x‖ ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (fun t => integral_nonneg fun x => sq_nonneg _) (fun t => ?_) (packet_out hR hD h hc)
  have hm := (memLp_wholePacket (c := c) hR hD h t).sub (memLp_freePacket (c := c) (isPacket_outMomenta hR hD h) t)
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := {x : Space3 | L.core < ‖x‖}) hi
    (ae_of_all _ fun x => sq_nonneg _))
  refine setIntegral_congr_fun (measurableSet_beyond _) fun x hx => ?_
  simp only [wholePacket, indicator_of_mem hx]

/-- **The packet run backwards is again a packet of exact waves.** It starts with the reversed momenta of the
atoms after the collision, `K ↦ φ_out*(-K)`, and runs through the same places in the opposite order. -/
theorem packet_reversed (h : IsPacket k₁ k₂ φ) (hc : 0 < c) (t : ℝ) {x : Space3} (hx : L.core < ‖x‖) :
    L.packet (fun K => conj (L.outMomenta φ (-K))) c t x = conj (L.packet φ c (-t) x) := by
  have h1 := (isFlight_packet hR hD h hc).reversed
  refine (h1.eq_packet_of_free hR hD (isPacket_outMomenta hR hD h).neg.conj hc ?_ t hx).symm
  refine ((packet_out_beyond hR hD h hc).comp tendsto_neg_atBot_atTop).congr fun t => ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [freePacket_reversed]
  rw [← map_sub, RCLike.norm_conj]

/-- **The free packet long after the collision fixes the whole flight**: a solution that ends as the free
packet with the amplitudes `θ` is the packet of exact waves that starts with the amplitudes `φ_in`. -/
theorem IsFlight.eq_packet_of_end {Ψ : ℝ → Space3 → ℂ} (hΨ : L.IsFlight c Ψ) (h : IsPacket k₁ k₂ θ) (hc : 0 < c)
    (h0 : Tendsto (fun t => ∫ x in {x : Space3 | L.core < ‖x‖}, ‖Ψ t x - freePacket θ c t x‖ ^ 2) atTop (𝓝 0))
    (t : ℝ) {x : Space3} (hx : L.core < ‖x‖) : Ψ t x = L.packet (L.inMomenta θ) c t x := by
  have h1 := hΨ.reversed.eq_packet_of_free hR hD h.neg.conj hc (by
    refine (h0.comp tendsto_neg_atBot_atTop).congr fun t => ?_
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [freePacket_reversed]
    rw [← map_sub, RCLike.norm_conj]) (-t) hx
  have h2 := packet_reversed hR hD (isPacket_inMomenta hR hD h) hc (-t) hx
  rw [outMomenta_inMomenta hR hD h] at h2
  rw [h2, neg_neg] at h1
  exact (starRingEnd ℂ).injective h1

end LongTail

end PhyslibColdAtoms.Scattering
