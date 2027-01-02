/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CollisionClock
import PhyslibColdAtoms.Scattering.PacketScattering

/-!
# Opposite momenta throughout a collision

## Overview

A central potential respects every rotation and reflection. This holds at each time for
the wave in space and its measured momentum amplitudes. In particular an even incoming
amplitude gives equal amplitudes at opposite momenta throughout the collision. This
symmetry can hold long before the momentum distribution settles.

## Key results

* `LongTail.flight_turn` and `LongTail.measuredFlight_turn` give the transformation laws
  in space and momentum for any square-integrable input.
* `LongTail.measuredFlight_even_ae` gives parity at each time for an almost everywhere
  even input. `LongTail.measuredFlight_even` specialises this to continuous packets.
* `LongTail.norm_measuredFlight` shows that the measured amplitudes retain the full
  L² norm of the incident state. `LongTail.norm_measuredFlight_sub` gives the distance
  between the measurements of any two states.
* `LongTail.even_trial_all_times` gives a violation at 85% efficiency for every input
  within a seventh of the norm of a nonzero even input.

## Hypotheses

A central potential bounded outside its core, with `|U(r)| ≤ D/r⁶` beyond some radius,
and a positive kinetic coefficient. The conclusions concern each time separately.
Equalities of L² representatives hold up to a set of measure zero.
-/

namespace PhyslibColdAtoms.Scattering.LongTail

open MeasureTheory FourierTransform Set

/-- The two directions in each partial wave enter only through their relative angle. -/
lemma waveInSpace_turn (L : LongTail) (T : Space3 ≃ₗᵢ[ℝ] Space3) (k : ℝ) (e x : Space3) :
    L.waveInSpace k (T e) (T x) = L.waveInSpace k e x := by
  simp only [waveInSpace, spaceTerm, cosAngle, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.norm_map]

/-- Simultaneously turning every incident momentum turns the entire wave, including
the region where it vanishes inside the hard core. -/
lemma wholePacket_turn (L : LongTail) (T : Space3 ≃ₗᵢ[ℝ] Space3) (φ : Space3 → ℂ)
    (c t : ℝ) (x : Space3) :
    L.wholePacket (fun K => φ (T K)) c t x = L.wholePacket φ c t (T x) := by
  simp only [wholePacket, indicator, mem_ofPred_eq, LinearIsometryEquiv.norm_map]
  split
  · unfold packet superpose
    refine Eq.trans ?_ (T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding _)
    simp only [LinearIsometryEquiv.norm_map, ← map_smul, waveInSpace_turn]
  · rfl

private lemma momenta_turnedOp (T : Space3 ≃ₗᵢ[ℝ] Space3) (u : SquareIntegrable) :
    momenta (turnedOp T u) =ᵐ[volume] fun K => momenta u (T K) := by
  have hπ := Real.pi_pos
  have hs := Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
    (show (2 * Real.pi)⁻¹ ≠ 0 by positivity)
  filter_upwards [hs.ae (coeFn_turnedOp T (𝓕 u : SquareIntegrable))] with K h
  rw [momenta_eq (Lp.memLp (turnedOp T u)), momenta_eq (Lp.memLp u), Lp.toLp_coeFn,
    Lp.toLp_coeFn, fourier_turnedOp, h, map_smul]

variable {L : LongTail} {D R c k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)

include hR hD hc

/-- The full collision in space commutes with any orthogonal change of frame. -/
theorem flight_turn (t : ℝ) (T : Space3 ≃ₗᵢ[ℝ] Space3) (g : SquareIntegrable) :
    flight hR hD hc t (turnedOp T g) = turnedOp T (flight hR hD hc t g) := by
  refine packets_induction (p := fun f =>
    flight hR hD hc t (turnedOp T f) = turnedOp T (flight hR hD hc t f))
    (isClosed_eq ((flight hR hD hc t).continuous.comp (turnedOp T).continuous)
      ((turnedOp T).continuous.comp (flight hR hD hc t).continuous)) ?_ g
  intro k₁ k₂ φ h
  have ht := h.turned T
  have e : turnedOp T (h.memLp.toLp φ) = ht.memLp.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_turnedOp T (h.memLp.toLp φ), ht.memLp.coeFn_toLp,
      T.measurePreserving.quasiMeasurePreserving.ae h.memLp.coeFn_toLp] with K a b d
    rw [a, b, d]
  rw [e, flight_toLp hR hD hc t ht, flight_toLp hR hD hc t h]
  refine Lp.ext ?_
  have hu := (memLp_wholePacket (c := c) hR hD h t).coeFn_toLp
  filter_upwards [(memLp_wholePacket (c := c) hR hD ht t).coeFn_toLp,
    coeFn_turnedOp T ((memLp_wholePacket (c := c) hR hD h t).toLp _),
    T.measurePreserving.quasiMeasurePreserving.ae hu] with x a b d
  rw [a, b, d, wholePacket_turn]

/-- A change of frame acts on the measured amplitudes at every time. -/
theorem measuredFlight_turn (t : ℝ) (T : Space3 ≃ₗᵢ[ℝ] Space3) (g : SquareIntegrable) :
    measuredFlight hR hD hc t (turnedOp T g) = turnedOp T (measuredFlight hR hD hc t g) := by
  unfold measuredFlight
  let u := flight hR hD hc t g
  have hu := memLp_momenta (Lp.memLp u)
  refine Lp.ext ?_
  filter_upwards [(memLp_momenta (Lp.memLp (flight hR hD hc t (turnedOp T g)))).coeFn_toLp,
    coeFn_turnedOp T (hu.toLp _), T.measurePreserving.quasiMeasurePreserving.ae hu.coeFn_toLp,
    momenta_turnedOp T u] with K a b d e
  rw [a, b, d, flight_turn hR hD hc t T g, e]

/-- An even square-integrable beam has even measured momentum amplitudes at every time. -/
theorem measuredFlight_even_ae (t : ℝ) (g : SquareIntegrable)
    (he : ∀ᵐ K : Space3, g (-K) = g K) :
    ∀ᵐ K : Space3, measuredFlight hR hD hc t g (-K) = measuredFlight hR hD hc t g K := by
  let T : Space3 ≃ₗᵢ[ℝ] Space3 := LinearIsometryEquiv.neg ℝ
  have hin : turnedOp T g = g := Lp.ext ((coeFn_turnedOp T g).trans he)
  have hout := measuredFlight_turn hR hD hc t T g
  rw [hin] at hout
  have eq := coeFn_turnedOp T (measuredFlight hR hD hc t g)
  rw [← hout] at eq
  exact eq.symm

/-- Pointwise parity of a continuous packet suffices for parity of the measurement. -/
theorem measuredFlight_even (t : ℝ) {φ : Space3 → ℂ}
    (h : IsPacket k₁ k₂ φ) (he : ∀ K, φ (-K) = φ K) :
    ∀ᵐ K : Space3, measuredFlight hR hD hc t (h.memLp.toLp φ) (-K) =
      measuredFlight hR hD hc t (h.memLp.toLp φ) K := by
  refine measuredFlight_even_ae hR hD hc t _ ?_
  have hp := Measure.measurePreserving_neg (volume : Measure Space3)
  filter_upwards [hp.quasiMeasurePreserving.ae h.memLp.coeFn_toLp, h.memLp.coeFn_toLp]
    with K a b
  rw [a, b, he]

/-- Measuring all relative momenta preserves the incident norm throughout the flight. -/
theorem norm_measuredFlight (t : ℝ) (g : SquareIntegrable) :
    ‖measuredFlight hR hD hc t g‖ = ‖g‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  let u := flight hR hD hc t g
  have hm := memLp_momenta (Lp.memLp u)
  have eq : ‖measuredFlight hR hD hc t g‖ ^ 2 = ∫ K, ‖momenta u K‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with K h
    rw [measuredFlight, h]
  have hπ := Real.pi_pos
  rw [eq]
  refine mul_left_cancel₀ (show (2 * Real.pi) ^ 3 ≠ 0 by positivity) ?_
  rw [integral_norm_sq_momenta (Lp.memLp u), ← norm_sq_eq_integral]
  change ‖flight hR hD hc t g‖ ^ 2 = _
  rw [norm_flight hR hD hc t g, mul_pow, waveNorm_sq]

/-- The momentum measurement retains the distance between two incident states. -/
theorem norm_measuredFlight_sub
    (t : ℝ) (f g : SquareIntegrable) :
    ‖measuredFlight hR hD hc t f - measuredFlight hR hD hc t g‖ = ‖f - g‖ := by
  let x := measuredFlight hR hD hc t
  let y := settled hR hD hc t
  rw [← norm_settled_sub hR hD hc t f g]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_integral, norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (x f) (x g), Lp.coeFn_sub (y f) (y g),
    (memLp_settled hR hD hc t f).coeFn_toLp, (memLp_settled hR hD hc t g).coeFn_toLp,
    (memLp_momenta (Lp.memLp (flight hR hD hc t f))).coeFn_toLp,
    (memLp_momenta (Lp.memLp (flight hR hD hc t g))).coeFn_toLp] with K hf hg a b u v
  change ‖(x f - x g) K‖ ^ 2 = ‖(y f - y g) K‖ ^ 2
  rw [hf, hg, Pi.sub_apply, Pi.sub_apply]
  simp only [x, y, measuredFlight, settled, a, b, u, v, ← mul_sub, norm_mul,
    RCLike.norm_conj, norm_energyPhase, one_mul]

/-- An even input already supplies the two equal branches at every time.
A nearby input need not itself be even. -/
theorem even_trial_all_times
    (t : ℝ) {f g : SquareIntegrable} (he : ∀ᵐ K : Space3, f (-K) = f K)
    (hn : 0 < ‖f‖) (hg : ‖g - f‖ ≤ ‖f‖ / 7) :
    2 < oppositeTrialS (measuredFlight hR hD hc t g) := by
  let y := measuredFlight hR hD hc t f
  let θ (K : Space3) := (y K + y (-K)) / 2
  have ht : (fun K => y K) =ᵐ[volume] θ := by
    filter_upwards [measuredFlight_even_ae hR hD hc t f he] with K hK
    change y (-K) = y K at hK
    simp only [θ, hK]
    ring
  have hm := (Lp.memLp y).ae_eq ht
  have hy : hm.toLp θ = y := Lp.ext (hm.coeFn_toLp.trans ht.symm)
  have hθ : ∀ k, θ (-k) = θ k := by intro k; simp [θ, add_comm]
  apply (oppositeTrialS_gt_two _ hm hθ ?_ ?_).2
  · rwa [hy, show ‖y‖ = ‖f‖ from norm_measuredFlight hR hD hc t f]
  · rw [hy]
    unfold y
    rwa [norm_measuredFlight_sub, norm_measuredFlight]

end PhyslibColdAtoms.Scattering.LongTail
