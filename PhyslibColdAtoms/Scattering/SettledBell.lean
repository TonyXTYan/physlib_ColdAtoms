/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FlightTimeBell
import PhyslibColdAtoms.Scattering.MomentaSlopes

/-!
# How long the flights must be, the collision included

## Overview

`FlightTimeBell` bounds how long the flights must be for a given loss of `S`, up to the distance `g` of the collision's wave from
its final momenta. `SettlingRate` shows that `g` falls like `1/t` for smooth final momenta, and `MomentaSlopes` that a smooth beam
gives them. Together they give one flight time: `S` stays within `ε + 1536 N Q/P` of the model if `s > (flightCost + 1024 N C A)/(P ε)`.
Here `0 < s ≤ t`. Use `s = t` for inverse-time bounds on both the wave and the selection boundary,
or `s = √t` if a sharp cut gives inverse-square-root bounds. In the latter case `t` must exceed the
square of the threshold. `A` is the size of the amplitude of the incoming beam and of its slopes, summed over the total momenta, and `Q` the size of the part of the beam that isn't smooth.
`C` depends on the potential, the masses and the range of the wave numbers. It is shown to exist and isn't a number to plan with.

`s` also has to be long enough for `pathCost ≤ N s` and `6 (2 C A/s + 3 Q) ≤ N`. `BeamFlight` derives the conditions on the wave from the beam and the selection.

## Key results

* `NearSmooth` : beams that come close to packets with two bounded slopes along each ray, for every total momentum.
* `LongTail.exists_gap_rate` : **how fast the whole wave of a pair settles**.
* `LongTail.exists_flight_time` : **the flight time that keeps `S`**, up to the constant `C`.

## Hypotheses

Those of `FlightTimeBell` and `MomentaSlopes`, among them that the wave is steady and that few pairs are near the edge of the selection, `lam ≤ Lam/s` and `e ≤ E'/s` with fixed `Lam` and `E'`. The part of the incoming beam that isn't covered by smooth packets has the
size `Q` and stays in the result as `1536 N Q/P`. It is zero when the beam is made of such packets. Nothing is asked of the slopes of the final momenta. The constant `C` is shown to exist. It isn't worked out as a number.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-- **Beams that come close to smooth packets.** For each total momentum `P` the wave `F P` is within `q P` of a packet with
wave numbers from `k₁` to `k₂` that has two slopes along each ray, bounded by `m P`. `A` and `Q` are the sizes of `m` and `q` over all `P`. -/
structure NearSmooth (k₁ k₂ A Q : ℝ) (F : Space3 → SquareIntegrable) : Prop where
  A_nonneg : 0 ≤ A
  Q_nonneg : 0 ≤ Q
  exists_packets : ∃ (θ : Space3 → Space3 → ℂ) (h : ∀ P, IsPacket k₁ k₂ (θ P)) (m q : Space3 → ℝ), (∀ P, RayBounds (m P) (θ P)) ∧
    (∀ P, ‖F P - (h P).memLp.toLp (θ P)‖ ≤ q P) ∧ Integrable (fun P => m P ^ 2) ∧ Integrable (fun P => q P ^ 2) ∧ ∫ P, m P ^ 2 ≤ A ^ 2 ∧ ∫ P, q P ^ 2 ≤ Q ^ 2

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} {G : Space3 → Space3 → ℂ}
include hR hD

/-- **How fast the whole wave of a pair settles** after the collision, all total momenta together. `A` and `Q` belong to the incoming beam. -/
theorem exists_gap_rate (k₁ k₂ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {F : Space3 → SquareIntegrable} {G : Space3 → Space3 → ℂ}, IsFinal hR hD M F G →
    ∀ {A Q t : ℝ}, NearSmooth k₁ k₂ A Q F → 0 < t → ∀ {Φ : Space3 → Space3 → ℂ},
      IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ →
        ∫⁻ y : Space3 × Space3, ‖waveGap M t Φ G (M.split y).1 (M.split y).2‖ₑ ^ 2 ≤ ENNReal.ofReal ((2 * C * A / t + 3 * Q) ^ 2) := by
  obtain ⟨C, C0, hC⟩ := exists_settling_rate_of_beam_add hR hD M.c_pos k₁ k₂
  refine ⟨C, C0, fun {F G} hG {A Q t} hE ht {Φ} hΦ => ?_⟩
  obtain ⟨A0, Q0, θ, h, m, q, hm, hq, im, iq, bm, bq⟩ := hE
  rw [lintegral_waveGap hR hD M hG hΦ]
  have i1 : Integrable fun P => 2 * (C / t) ^ 2 * m P ^ 2 + 8 * q P ^ 2 := (im.const_mul _).add (iq.const_mul _)
  refine (lintegral_mono (g := fun P => ENNReal.ofReal (2 * (C / t) ^ 2 * m P ^ 2 + 8 * q P ^ 2)) fun P => ENNReal.ofReal_le_ofReal ?_).trans ?_
  · have m0 : 0 ≤ m P := (norm_nonneg _).trans ((hm P).size 0)
    have h1 := (hC (F P) (h P) (hm P) ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hq P) two_pos.le))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    rw [show C * m P / t = C / t * m P by ring]
    nlinarith [sq_nonneg (C / t * m P - 2 * q P)]
  · rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun P => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add (im.const_mul _) (iq.const_mul _), integral_const_mul, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left bm (by positivity : 0 ≤ 2 * (C / t) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left bq (by positivity : (0 : ℝ) ≤ 8)
    refine (add_le_add h1 h2).trans ?_
    have h3 : 0 ≤ C * A / t := by positivity
    rw [show 2 * (C / t) ^ 2 * A ^ 2 = 2 * (C * A / t) ^ 2 by ring, show 2 * C * A / t = 2 * (C * A / t) by ring]
    nlinarith [mul_nonneg h3 Q0, sq_nonneg (C * A / t), sq_nonneg Q]

/-- **How long the flights must be, the collision included.** The pair collides, flies for the time `t`, and then goes through its laser beams. `S`
from the numbers of pairs is within `ε + 1536 N Q/P` of the `S` of the model for the final momenta of the collision, for every flight with
`s > (flightCost + 1024 N C A)/(P ε)`. `s` is `t` or `√t`, for which `lam ≤ Lam/s` and `e ≤ E'/s` have to hold. `A` and `Q` belong to the incoming beam `F`. For a beam of smooth packets `Q` is zero. -/
theorem exists_flight_time (k₁ k₂ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ}
    (hG : IsFinal hR hD M F G) {A Q : ℝ}, NearSmooth k₁ k₂ A Q F →
    ∀ {K : FlightNumbers}, K.Ordered → ∀ (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ), K.Bound (B.flying₁ M P₀ p p' T₁) → K.Bound (B.flying₂ M P₀ p p' T₂) →
    ∀ {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i)) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
    f = (fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) → ∀ {t s lam e Lam E' ε : ℝ}, 0 < s → s ≤ t → K.τ ≤ t →
    ∀ {S : Set (Both Space3 Space3)}, MeasurableSet S → K.Wave (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) S t lam e f → lam ≤ Lam / s → e ≤ E' / s →
    0 < pairsIn S f → 0 < ε → K.pathCost Lam ≤ K.N * s → (K.flightCost Lam E' + 1024 * K.N * C * A) / (pairsIn S f * ε) < s → 6 * (2 * C * A / s + 3 * Q) ≤ K.N →
    ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ →
    ∀ {y z : ℝ → ℝ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
    (∀ φ₁ φ₂, PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (y φ₁ φ₂) (z φ₁ φ₂)) →
    (∀ φ₁ φ₂ i, y φ₁ φ₂ 0 i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E i) Φ i κ) →
    ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (z φ₁ φ₂ K.ρ₁ (i, j))) a₀ a₁ b₀ b₁ -
      countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤
        ε + 1536 * K.N * Q / pairsIn S f := by
  obtain ⟨C, C0, hC⟩ := exists_gap_rate hR hD M k₁ k₂
  refine ⟨C, C0, ?_⟩
  intro F hF2 G hG A Q hE K o B P₀ p p' T₁ T₂ b₁ b₂ E mE f hf t s lam e Lam E' ε hs hst hτ S mS wave hl he hP hε long time small Φ hΦ y z fly start a₀ a₁ b₀ b₁'
  have A0 := hE.A_nonneg
  have Q0 := hE.Q_nonneg
  have ht : 0 < t := hs.trans_le hst
  have N0 : 0 ≤ K.N := (norm_nonneg _).trans (wave.size 0)
  obtain ⟨P, hPe⟩ : ∃ P, P = pairsIn S f := ⟨_, rfl⟩
  rw [← hPe] at hP time ⊢
  -- the part of the flight time for the pulses
  obtain ⟨x, hx⟩ : ∃ x, x = 1024 * K.N * C * A / (P * s) := ⟨_, rfl⟩
  have h1 : K.flightCost Lam E' / P / s < ε - x := by
    rw [div_lt_iff₀ (by positivity)] at time
    rw [hx, lt_sub_iff_add_lt, div_div, ← add_div, div_lt_iff₀ (by positivity)]
    linarith
  have c0 : 0 ≤ K.flightCost Lam E' := by
    obtain ⟨a0, m0, n0, r0, σ0, -, sl⟩ := FlightNumbers.Bound.signs b₁ o
    have V0 := (wave.spread 0 0).nonneg
    have τ0 : 0 ≤ K.τ := σ0.trans o.σ_le
    have ρ0 : 0 ≤ K.ρ₁ - K.ρ₀ := sub_nonneg.2 o.ρ_le
    have w0 := o.w_pos
    have hπ := Real.pi_pos
    have L0 : 0 ≤ Lam := by
      have h2 := (wave.steady 0).nonneg.trans hl
      rwa [le_div_iff₀ hs, zero_mul] at h2
    have E0 : 0 ≤ E' := by
      have h2 : 0 ≤ e := by
        have h3 := (integral_nonneg fun κ => by positivity).trans (wave.edge 0 0)
        rwa [norm_zero, add_zero, mul_one] at h3
      have h4 := h2.trans he
      rwa [le_div_iff₀ hs, zero_mul] at h4
    rw [FlightNumbers.flightCost, FlightNumbers.pathCost, FlightNumbers.overlap, placeRate]
    positivity
  have ε0 : 0 < ε - x := (by positivity : 0 ≤ K.flightCost Lam E' / P / s).trans_lt h1
  have t1 : K.flightCost Lam E' / (P * (ε - x)) ≤ s := by
    rw [div_div, div_lt_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have g1 := hC hG hE ht hΦ
  have g0 : 0 ≤ 2 * C * A / s + 3 * Q := by positivity
  have g2 : ∫⁻ y : Space3 × Space3, ‖waveGap M t Φ G (M.split y).1 (M.split y).2‖ₑ ^ 2 ≤ ENNReal.ofReal ((2 * C * A / s + 3 * Q) ^ 2) :=
    g1.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by gcongr) 2))
  have k := flight_time_chsh hR hD M hF2 hG o B P₀ p p' T₁ T₂ b₁ b₂ mE hf hs hst hτ mS wave hl he (hPe ▸ hP) ε0 long (hPe ▸ t1) g0 small hΦ g2 fly start a₀ a₁ b₀ b₁'
  refine k.trans (le_of_eq ?_)
  rw [← hPe, hx]
  field_simp
  ring

end LongTail

end PhyslibColdAtoms.Scattering
