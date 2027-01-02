/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.OppositeMomenta
import PhyslibColdAtoms.Scattering.EvenPacket

/-!
# A Bell measurement during the settling of a collision

## Overview

At a finite time, take the Fourier transform of the actual interacting wave.
Group the momenta `K` and `-K` into pairs labelled by the positive half-space.
Their free phases agree, even when the wave number varies. The distance from
the asymptotic packet in the freely rotating frame therefore controls the Bell
measurement on the uncorrected momentum amplitudes.

## Key results

* `LongTail.measuredFlight_comparison` restores the free phase on the target packet.
* `LongTail.oppositeTrialS_of_settled` transfers the norm tolerance to the
  laboratory momentum measurement.
* `LongTail.collision_trial` gives a sufficient time in terms of the scattering
  rate, two radial derivatives, and the incoming norm. The incoming packet
  may differ from the nominal one by up to `1/56` in relative norm.
* `LongTail.even_beam_trial` applies the result to a smooth even incoming beam.

## Hypotheses

A single pair at fixed total momentum with a square-integrable relative packet.
The nominal final packet is even. The analysers mix opposite momenta with the
same settings throughout, with independent equal detection efficiency of 85%
and missed atoms assigned `+1`. These are ideal momentum measurements. A
laser sequence or a finite detector response time would need a separate model.
-/

namespace PhyslibColdAtoms.Scattering.LongTail

open MeasureTheory Set
open scoped ComplexConjugate

variable {L : LongTail} {D R c k₁ k₂ M t : ℝ} (hR : L.core < R)
  (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)

/-- The relative momentum state measured at time `t`. No free phase is removed. -/
noncomputable def measuredFlight (t : ℝ) (g : SquareIntegrable) : SquareIntegrable :=
  (memLp_momenta (Lp.memLp (flight hR hD hc t g))).toLp _

include hR hD hc

/-- Restoring the free phase to a comparison packet preserves its norm and
turns the error in the rotating frame into the laboratory momentum error. -/
theorem measuredFlight_comparison (g : SquareIntegrable) {θ : Space3 → ℂ} (hθ : MemLp θ 2 volume)
    (t : ℝ) :
    let F := fun k : Space3 => energyPhase c t ‖k‖ * θ k
    ∃ hm : MemLp F 2 volume, ‖hm.toLp F‖ = ‖hθ.toLp θ‖ ∧
      ‖measuredFlight hR hD hc t g - hm.toLp F‖ = ‖settled hR hD hc t g - hθ.toLp θ‖ := by
  let F (k : Space3) := energyPhase c t ‖k‖ * θ k
  have hm : MemLp F 2 volume := by
    refine hθ.congr_norm (((continuous_energyPhase c t).comp continuous_norm).aestronglyMeasurable.mul
      hθ.aestronglyMeasurable) (ae_of_all _ fun k => ?_)
    rw [norm_mul, norm_energyPhase, one_mul]
  have hnorm : ‖hm.toLp F‖ = ‖hθ.toLp θ‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_integral, norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp, hθ.coeFn_toLp] with k h1 h2
    simp only [h1, h2, F, norm_mul, norm_energyPhase, one_mul]
  let x := measuredFlight hR hD hc t g
  let y := settled hR hD hc t g
  have hdist : ‖x - hm.toLp F‖ = ‖y - hθ.toLp θ‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_integral, norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub x (hm.toLp F), Lp.coeFn_sub y (hθ.toLp θ),
      hm.coeFn_toLp, hθ.coeFn_toLp, (memLp_settled hR hD hc t g).coeFn_toLp,
      (memLp_momenta (Lp.memLp (flight hR hD hc t g))).coeFn_toLp] with k h₁ h₂ h₃ h₄ hy hx
    have hphase : conj (energyPhase c t ‖k‖) * (x k - F k) = y k - θ k := by
      simp only [x, y, measuredFlight, settled, hx, hy, F, mul_sub, ← mul_assoc,
        conj_energyPhase_mul, one_mul]
    rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₃, h₄, ← hphase, norm_mul,
      RCLike.norm_conj, norm_energyPhase, one_mul]
  exact ⟨hm, hnorm, hdist⟩

/-- The finite-time momentum measurement violates the CHSH bound when the
settled state is within one seventh of an even, nonzero reference packet. -/
theorem oppositeTrialS_of_settled (g : SquareIntegrable) {θ : Space3 → ℂ}
    (hθ : MemLp θ 2 volume) (he : ∀ k, θ (-k) = θ k) (hp : 0 < ‖hθ.toLp θ‖)
    (h : ‖settled hR hD hc t g - hθ.toLp θ‖ ≤ ‖hθ.toLp θ‖ / 7) :
    0 < ‖measuredFlight hR hD hc t g‖ ∧ 2 < oppositeTrialS (measuredFlight hR hD hc t g) := by
  let x := measuredFlight hR hD hc t g
  obtain ⟨hm, hnorm, hdist⟩ := measuredFlight_comparison hR hD hc g hθ t
  obtain ⟨hP, hS⟩ := oppositeTrialS_gt_two x hm (by intro k; simp [he])
    (hnorm.symm ▸ hp) (by rw [hdist, hnorm]; exact h)
  rw [opposite_weight] at hP
  exact ⟨lt_of_le_of_ne (norm_nonneg x) (by intro e; rw [← e] at hP; norm_num at hP), hS⟩

/-- A time threshold for a collision and a neighbourhood of its incoming state.
The actual state `g` can be asymmetric. Only the final state of the nominal input
`f` needs to be even. -/
theorem collision_trial {f g : SquareIntegrable} {θ : Space3 → ℂ}
    (hθ : IsPacket k₁ k₂ θ) (hm : RayBounds M θ) (he : ∀ k, θ (-k) = θ k)
    (hf : scatteringOperator hR hD f = hθ.memLp.toLp θ)
    (hn : 0 < ‖f‖) (hg : ‖g - f‖ ≤ ‖f‖ / 56) (ht : 0 < t)
    (hT : 8 * L.settlingRate R D c k₁ k₂ * M ≤ t * ‖f‖) :
    ‖settled hR hD hc t f - scatteringOperator hR hD f‖ ≤ ‖f‖ / 8 ∧
    0 < ‖measuredFlight hR hD hc t g‖ ∧ 2 < oppositeTrialS (measuredFlight hR hD hc t g) := by
  have hs := (norm_settled_sub_le hR hD hc hθ hm ht hf).trans
    (show L.settlingRate R D c k₁ k₂ * M / t ≤ ‖f‖ / 8 from
      (div_le_iff₀ ht).2 (by linarith))
  refine ⟨hs, oppositeTrialS_of_settled hR hD hc g hθ.memLp he ?_ ?_⟩
  · rwa [← hf, LinearIsometryEquiv.norm_map]
  · rw [← hf, LinearIsometryEquiv.norm_map]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (settled hR hD hc t f) _).trans ?_
    rw [norm_settled_sub]
    linarith

/-- For a smooth even incoming beam, the asymptotic state is even as well.
Here the coefficient and derivative bound use the outgoing amplitude. -/
theorem even_beam_trial {φ : Space3 → ℂ}
    (hφ : IsPacket k₁ k₂ φ) (hm : RayBounds M (L.outMomenta φ)) (he : ∀ k, φ (-k) = φ k)
    (hn : 0 < ‖hφ.memLp.toLp φ‖) (ht : 0 < t)
    (hT : 8 * L.settlingRate R D c k₁ k₂ * M ≤ t * ‖hφ.memLp.toLp φ‖) :
    2 < oppositeTrialS (measuredFlight hR hD hc t (hφ.memLp.toLp φ)) :=
  (collision_trial hR hD hc (isPacket_outMomenta hR hD hφ) hm (L.outMomenta_even he)
    (scatteringOperator_toLp hR hD hφ) hn (by simp; positivity) ht hT).2.2

end PhyslibColdAtoms.Scattering.LongTail
