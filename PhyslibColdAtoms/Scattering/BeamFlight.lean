/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SmoothPairs

/-!
# The flight time from the beam alone

## Overview

A smooth beam of pairs collides, flies for the time `t`, and goes through its laser pulses. `SettledBell` gives the flight time that keeps `S` within `ε` of the model, under conditions on the wave
after the collision. `SmoothPairs` derives these conditions from the beam and the shape of the selections. So here nothing is asked of the wave after the collision any more.

## Key results

* `LongTail.exists_flight_time_of_beam` : **there is a number `C` such that every flight of at least `(C (1 + 1/ε))²` keeps `S` within `ε` of the model.**

## Hypotheses

* The potential is bounded outside a core and `|U| ≤ D/r⁶` from some distance on.
* The beam is smooth (`SmoothBeam`): no pairs of zero relative velocity, two bounded slopes along each ray, and a bounded slope across the rays and in the total momentum.
* The selections have edges of finite area (`EdgeArea`), such as balls, and some pairs are selected.
* The pulses are those of `FlightTimeBell`: finite strength and duration, beams that are sums of plane waves, two momentum states for each atom, one pair per trial.

`C` is shown to exist. It isn't worked out as a number. The square comes from the sharp edges of the selection.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

lemma SmoothBeam.nearSmooth {k₁ k₂ A : ℝ} {F : Space3 → SquareIntegrable} (h : SmoothBeam k₁ k₂ A F) : NearSmooth k₁ k₂ A 0 F := by
  obtain ⟨φ, hφ, m, e, hm, -, -, im, bm⟩ := h.packets
  exact ⟨h.nonneg, le_rfl, φ, hφ, m, fun _ => 0, hm, fun P => by rw [e P, sub_self, norm_zero], im, by simp, bm, by simp⟩

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)

/-- **The flight time from the beam alone.** For a smooth beam, selections with edges of finite area and given pulses there is a number `C`, the same for all `ε` and `t`, such that `S` from the counts of
pairs is within `ε` of the model for every flight with `t ≥ (C (1 + 1/ε))²`. -/
theorem exists_flight_time_of_beam {k₁ k₂ A : ℝ} (hF : SmoothBeam k₁ k₂ A F) {K : FlightNumbers} (o : K.Ordered) (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ)
    (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i))
    {S : Set (Both Space3 Space3)} (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β) (aE : ∀ i, EdgeArea (bothIn (E i)) β) (aS : EdgeArea S β)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) (hP : 0 < pairsIn S f) :
    ∃ C, 0 ≤ C ∧ ∀ {ε t : ℝ}, 0 < ε → K.τ ≤ t → (C * (1 + 1 / ε)) ^ 2 ≤ t →
    ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ →
    ∀ {y z : ℝ → ℝ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
    (∀ φ₁ φ₂, PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (y φ₁ φ₂) (z φ₁ φ₂)) →
    (∀ φ₁ φ₂ i, y φ₁ φ₂ 0 i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E i) Φ i κ) →
    ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (z φ₁ φ₂ K.ρ₁ (i, j))) a₀ a₁ b₀ b₁ -
      countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤ ε := by
  obtain ⟨N, V, c, N0, c0, wave⟩ := exists_wave_of_beam hR hD M hF2 hG hF K B P₀ p p' T₁ T₂ mE mS hβ aE aS
  obtain ⟨C, C0, hC⟩ := exists_flight_time hR hD M k₁ k₂
  obtain ⟨K', hK⟩ : ∃ K' : FlightNumbers, K' = { K with N := N, V := V } := ⟨_, rfl⟩
  have o' : K'.Ordered := by rw [hK]; exact ⟨o.w_pos, o.σ_le, o.ρ₀_nonneg, o.ρ_le, o.ρ₁_le⟩
  have b₁' : K'.Bound (B.flying₁ M P₀ p p' T₁) := by
    rw [hK]; exact ⟨b₁.mirror_le, b₁.split_le, b₁.mirror_waves, b₁.split_waves, b₁.c_le, b₁.kick_le, b₁.part, b₁.mirror_end, b₁.split_start, b₁.split_end⟩
  have b₂' : K'.Bound (B.flying₂ M P₀ p p' T₂) := by
    rw [hK]; exact ⟨b₂.mirror_le, b₂.split_le, b₂.mirror_waves, b₂.split_waves, b₂.c_le, b₂.kick_le, b₂.part, b₂.mirror_end, b₂.split_start, b₂.split_end⟩
  have eN : K'.N = N := by rw [hK]
  have A0 := hF.nonneg
  obtain ⟨P, hPe⟩ : ∃ P, P = pairsIn S f := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = |K'.flightCost c c + 1024 * K'.N * C * A| / P := ⟨_, rfl⟩
  have P0 : 0 < P := hPe ▸ hP
  have x0 : 0 ≤ x := by rw [hx]; positivity
  obtain ⟨u, hu⟩ : ∃ u, u = |K'.pathCost c| / N + 12 * C * A / N := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  refine ⟨1 + x + u, by positivity, fun {ε t} hε hτ ht {Φ} hΦ {y z} fly start a₀ a₁ b₀ b₁'' => ?_⟩
  have ie : 0 < 1 / ε := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt t := ⟨_, rfl⟩
  have big : (1 + x + u) * (1 + 1 / ε) ≤ s := by rw [hs]; exact Real.le_sqrt_of_sq_le ht
  have q1 : 0 ≤ (x + u) * (1 / ε) := by positivity
  have s1 : 1 + x + u + 1 / ε + x * (1 / ε) ≤ s := by nlinarith [mul_nonneg u0 ie.le]
  have q2 : 0 ≤ x * (1 / ε) := by positivity
  have s0 : 1 ≤ s := by linarith
  have t1 : 1 ≤ t := by
    have : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt (le_trans (sq_nonneg _) ht)
    nlinarith
  have st : s ≤ t := by
    have : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt (le_trans (sq_nonneg _) ht)
    nlinarith
  have w := wave t1
  rw [← hf, ← hK, ← hs] at w
  have hs0 : 0 < s := by linarith
  have us : u ≤ s := by linarith
  have k := hC hF2 hG hF.nearSmooth o' B P₀ p p' T₁ T₂ b₁' b₂' mE hf hs0 st (by rw [hK]; exact hτ) mS w le_rfl le_rfl hP hε ?_ ?_ ?_ hΦ (by rw [hK]; exact fly) start a₀ a₁ b₀ b₁''
  · rw [mul_zero, zero_div, add_zero, show K'.ρ₁ = K.ρ₁ by rw [hK]] at k
    exact k
  · rw [eN]
    have h1 : |K'.pathCost c| / N ≤ s := le_trans (by rw [hu]; exact le_add_of_nonneg_right (by positivity)) us
    rw [div_le_iff₀ N0] at h1
    exact (le_abs_self _).trans (h1.trans_eq (mul_comm _ _))
  · rw [← hPe]
    have h2 : (K'.flightCost c c + 1024 * K'.N * C * A) / (P * ε) ≤ x * (1 / ε) := by
      rw [hx, div_mul_div_comm, mul_one]
      exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    linarith
  · rw [eN, mul_zero, add_zero]
    have h1 : 12 * C * A / N ≤ s := le_trans (by rw [hu]; exact le_add_of_nonneg_left (by positivity)) us
    rw [div_le_iff₀ N0] at h1
    rw [show 6 * (2 * C * A / s) = 12 * C * A / s by ring, div_le_iff₀ hs0]
    linarith

end LongTail

end PhyslibColdAtoms.Scattering
