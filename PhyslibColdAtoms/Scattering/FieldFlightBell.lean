/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FieldFlight

/-!
# `S` with couplings on the flight between the pulses

## Overview

This file takes `way_flight_le` from the wave of the pair to the numbers of pairs, and to `S`. The wave after the collision is that of a smooth beam, as in `BeamFlight`.

## Key results

* `abs_chsh_sub_le_of_ends` : `S` of any pair that ends near the ideal one.
* `LongTail.exists_way_flight_time` : **there is a number `C`, and every flight of at least the time `(C (1 + 1/ε))²` has an `S` within `ε + 32 Z (2 + Z) ‖f‖²/P` of that of the model.** `C` holds for all lasers with the same numbers at once.

## Hypotheses

Those of `BeamFlight` and of `FieldFlight`. There is one pair per trial, and no force between the two atoms after the collision.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]

/-! ## A. The counts -/

section Counts

variable {A₁ A₂ : FlyingAtom} {K : FlightNumbers} (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered)
include b₁ b₂ o

/-- **The counts of a pair that ends within `x` of the ideal one**, up to a phase `γ`. -/
theorem abs_count_sub_le_of_end {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : K.τ ≤ t) {Q : Set (Both Space3 Space3)} (mQ : MeasurableSet Q) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : K.Wave A₁ A₂ Q t lam e f)
    {a₂ b₂' : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (fly : PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂') (start : sizeOf₂ (a₂ 0 - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d)
    {E : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {γ : ℂ} (g1 : ‖γ‖ = 1) (i j : Fin 2) {x : ℝ} (hx : sizeOf₂ (E - γ • extend (b₂' K.ρ₁)) ≤ x) :
    |countIn Q (E (rung₂ (i, j))) - ∫ κ in Q, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ| ≤ x * (2 * (sizeOf₂ f + d) + x) + K.countError t lam e d := by
  have c := fly.abs_count_sub_le b₁ b₂ o ht hτ mQ hf start i j 0
  have nz := fly.norm_end_le_size b₁ b₂ o start (i, j)
  have k2 := (norm_le_sizeOf₂ _ (rung₂ (i, j))).trans hx
  rw [Pi.sub_apply, Pi.smul_apply] at k2
  have e1 : extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (b₂' K.ρ₁) (rung₂ (i, j)) = b₂' K.ρ₁ (i, j) := rfl
  rw [e1] at k2
  have n2 : ‖γ • b₂' K.ρ₁ (i, j)‖ = ‖b₂' K.ρ₁ (i, j)‖ := by rw [norm_smul, g1, one_mul]
  have x0 : 0 ≤ x := (norm_nonneg _).trans k2
  have n1 : ‖E (rung₂ (i, j))‖ ≤ ‖b₂' K.ρ₁ (i, j)‖ + x := by
    have := norm_sub_norm_le (E (rung₂ (i, j))) (γ • b₂' K.ρ₁ (i, j)); linarith
  have same : countIn Q (γ • b₂' K.ρ₁ (i, j)) = countIn Q (b₂' K.ρ₁ (i, j)) := by
    rw [countIn_eq mQ, countIn_eq mQ, map_smul, norm_smul, g1, one_mul]
  have s := (abs_countIn_sub_le mQ (E (rung₂ (i, j))) (γ • b₂' K.ρ₁ (i, j))).trans (mul_le_mul k2 (show _ ≤ 2 * (sizeOf₂ f + d) + x by linarith) (by positivity) x0)
  rw [same] at s
  exact (abs_sub_le _ _ _).trans (add_le_add s c)

/-- What a finite flight costs, times the flight time, when the pair ends within `Z T + H/s` of the ideal one. -/
noncomputable def endLoss (K : FlightNumbers) (Lam d₀ H Z T : ℝ) : ℝ := Z * T * (2 * d₀ + H) + H * (2 * T + Z * T) + H * (2 * d₀ + H) + 8 * K.N * d₀ + |K.flightCost Lam Lam| / 32

/-- **`S` of a pair that ends within `Z T + H/s` of the ideal one.** -/
theorem abs_chsh_sub_le_of_ends {t s c d₀ H Z : ℝ} (H0 : 0 ≤ H) (d00 : 0 ≤ d₀) (s1 : 1 ≤ s) (hst : s ≤ t) (hτ : K.τ ≤ t) {Q : Set (Both Space3 Space3)} (mQ : MeasurableSet Q) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hf : K.Wave A₁ A₂ Q t (c / s) (c / s) f) {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (start : sizeOf₂ (ψ - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d₀ / s) (hd : 3 * (d₀ / s) ≤ K.N) (long : K.pathCost c ≤ K.N * s) (hP : 0 < pairsIn Q f)
    {E : ℝ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (ends : ∀ φ₁ φ₂ (a₂ b₂' : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)), PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂' → a₂ 0 = ψ →
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ sizeOf₂ (E φ₁ φ₂ - γ • extend (b₂' K.ρ₁)) ≤ Z * sizeOf₂ f + H / s) (a₀ a₁ b₀ b₁' : ℝ) :
    |countCHSH (fun φ₁ φ₂ i j => countIn Q (E φ₁ φ₂ (rung₂ (i, j)))) a₀ a₁ b₀ b₁' - countCHSH (fun φ₁ φ₂ i j => ∫ κ in Q, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁'| ≤
      32 * (Z * (2 + Z) * sizeOf₂ f ^ 2 + endLoss K c d₀ H Z (sizeOf₂ f) / s) / pairsIn Q f := by
  have hs : 0 < s := by linarith
  have ht : 0 < t := by linarith
  have N0 : 0 ≤ K.N := (norm_nonneg _).trans (hf.size 0)
  have V0 : 0 ≤ K.V := (hf.spread 0 0).nonneg
  have l0 := (hf.steady 0).nonneg
  have σ0 : 0 ≤ K.σ := A₁.mirror.duration_nonneg.trans b₁.mirror_end
  obtain ⟨A, -, hB⟩ : ∃ A, 0 ≤ A ∧ ∀ κ, A₁.mirrorBeam.strength κ ≤ A ∧ A₁.splitBeam.strength κ ≤ A ∧ A₂.mirrorBeam.strength κ ≤ A ∧ A₂.splitBeam.strength κ ≤ A := by
    have one : ∀ {A : FlyingAtom} {g : Space3 → ℝ}, WaveSum (fun v => (g ((2 * A.c)⁻¹ • v) : ℂ)) K.m K.n → ∀ κ, g κ ≤ K.m := fun {A g} h κ => by
      have k := h.bounds.1 ((2 * A.c) • κ)
      rw [inv_smul_smul₀ (by have := A.c_pos; positivity), Complex.norm_real] at k
      exact (le_abs_self _).trans k
    exact ⟨K.m, (norm_nonneg _).trans (b₁.mirror_waves.bounds.1 0), fun κ => ⟨one b₁.mirror_waves κ, one b₁.split_waves κ, one b₂.mirror_waves κ, one b₂.split_waves κ⟩⟩
  have cc := countError_le (E := c) (e := c / s) b₁ o hs hst N0 V0 l0 (by positivity : 0 ≤ d₀ / s) le_rfl le_rfl hd long
  unfold endLoss
  obtain ⟨T, hT⟩ : ∃ T, T = sizeOf₂ f := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; exact sizeOf₂_nonneg f
  obtain ⟨v, hv⟩ : ∃ v, v = 1 / s := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have v1 : v ≤ 1 := by rw [hv]; exact (div_le_one hs).2 s1
  have dv : ∀ y, y / s = y * v := fun y => by rw [hv]; ring
  rw [← hT, dv]
  have big : ∀ φ₁ φ₂ i j, |countIn Q (E φ₁ φ₂ (rung₂ (i, j))) - ∫ κ in Q, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ| ≤
      Z * (2 + Z) * T ^ 2 + (Z * T * (2 * d₀ + H) + H * (2 * T + Z * T) + H * (2 * d₀ + H) + 8 * K.N * d₀ + |K.flightCost c c| / 32) * v := fun φ₁ φ₂ i j => by
    obtain ⟨a₂, b₂', fly, first⟩ := exists_pairFlight A₁ A₂ hB t σ0 o.ρ_le φ₁ φ₂ ψ
    obtain ⟨γ, g1, near⟩ := ends φ₁ φ₂ a₂ b₂' fly first
    have k := abs_count_sub_le_of_end (d := d₀ / s) b₁ b₂ o ht hτ mQ hf fly (by rw [first]; exact start) g1 i j near
    refine k.trans ((add_le_add_right cc _).trans ?_)
    rw [← hT, dv, dv, dv]
    have q1 := mul_le_mul_of_nonneg_right (le_abs_self (K.flightCost c c)) v0
    have q2 : v * v ≤ v := mul_le_of_le_one_left v0 v1
    have q3 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ H * (2 * d₀ + H) by positivity)
    nlinarith
  exact abs_countCHSH_sub_le_of_counts big (fun _ _ _ _ => countIn_nonneg _ _) hP (fun φ₁ φ₂ => sum_modelCount A₁ A₂ φ₁ φ₂ Q f) a₀ a₁ b₀ b₁'

end Counts

/-! ## B. After a collision -/

namespace LongTail

variable [DecidableEq ρ₁] [DecidableEq ρ₂] {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)

/-- **The flight time with couplings that act at all times**, also on the way between the pulses. -/
theorem exists_way_flight_time (ρ₁ ρ₂ : Type) [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {κ₁ κ₂ A : ℝ} (hF : SmoothBeam κ₁ κ₂ A F) {K : FlightNumbers} (o : K.Ordered) (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ)
    (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i))
    {S : Set (Both Space3 Space3)} (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β) (aE : ∀ i, EdgeArea (bothIn (E i)) β) (aS : EdgeArea S β)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) (hP : 0 < pairsIn S f) (Z : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {ε t : ℝ}, 0 < ε → K.τ ≤ t → (C * (1 + 1 / ε)) ^ 2 ≤ t →
    ∀ {B₁ B₂ : ℝ} {k₁ : AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ Unit B₁} {k₂ : AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ Unit B₂}, K.Cover k₁ () → K.Cover k₂ () → ∀ {D₁ D₂ : Set Space3} {z₁ z₂ w₁ w₂ y₁ y₂ : ℝ}, 0 ≤ z₁ + z₂ → 0 ≤ w₁ + w₂ → 0 ≤ y₁ + y₂ →
      2 * (z₁ + z₂) + 4 * (w₁ + w₂) + 4 * (y₁ + y₂) ≤ Z → k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁ → k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂ → (∀ i, ∀ κ ∈ bothIn (E i), κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) →
    ∀ {F₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {F₂ : Lasers (Fin 2 ⊕ ρ₂) Space3}, WayLasers F₁ → WayLasers F₂ → IdleWay F₁ D₁ K.σ (t + K.ρ₀) y₁ → IdleWay F₂ D₂ K.σ (t + K.ρ₀) y₂ →
    ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ → ∀ {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
    (∀ i, ψ i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E i) Φ i κ) →
    ∀ {a c b : ℝ → ℝ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, (∀ φ₁ φ₂, WayPulses (k₁.mirror ()) F₁ (k₁.split () φ₁) (k₂.mirror ()) F₂ (k₂.split () φ₂) t (2 * t) K.σ K.ρ₀ K.ρ₁ (a φ₁ φ₂) (c φ₁ φ₂) (b φ₁ φ₂)) → (∀ φ₁ φ₂, a φ₁ φ₂ 0 = extend ψ) →
    ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (b φ₁ φ₂ K.ρ₁ (rung₂ (i, j)))) a₀ a₁ b₀ b₁ -
      countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤ ε + 32 * (Z * (2 + Z) * sizeOf₂ f ^ 2) / pairsIn S f := by
  obtain ⟨K', c', N0, ⟨eσ, e₀, e₁, eτ⟩, o', b₁', b₂', cover, wave⟩ := exists_numbers hR hD M hF2 hG hF o B P₀ p p' T₁ T₂ b₁ b₂ mE mS hβ aE aS
  obtain ⟨C, C0, hC⟩ := exists_gap_rate hR hD M κ₁ κ₂
  have A0 := hF.nonneg
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = 4 * C * A := ⟨_, rfl⟩
  have d00 : 0 ≤ d₀ := by rw [hd₀]; positivity
  obtain ⟨H, hH⟩ : ∃ H, H = 2 * (4 * d₀ + |K'.nearPath (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) c'|) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [hH]; positivity
  obtain ⟨C', C0', time⟩ := exists_time_constant N0 hP (K'.pathCost c') d₀ (endLoss K' c' d₀ H Z (sizeOf₂ f))
  refine ⟨C', C0', fun {ε t} hε hτ ht {B₁ B₂ k₁ k₂} h₁ h₂ {D₁ D₂ z₁ z₂ w₁ w₂ y₁ y₂} z0 w0 y0 hZ i₁ i₂ window {F₁ F₂} u₁ u₂ r₁ r₂ {Φ} hΦ {ψ} start {a c b} fly begins a₀ a₁ b₀ b₁'' => ?_⟩
  rw [← eσ, ← e₀, ← e₁] at i₁ i₂
  rw [← eσ, ← e₀] at r₁ r₂
  obtain ⟨s1, st, hd, long, err⟩ := time hε ht
  have hs0 : 0 < √t := by linarith
  have ht0 : 0 < t := by linarith
  have w := wave (s1.trans st)
  rw [← hf] at w
  -- the start
  have gap := hC hG hF.nearSmooth ht0 hΦ
  rw [mul_zero, add_zero] at gap
  have st0 : sizeOf₂ (ψ - fun i => mult (fun κ => ph (-(t * (pairMirror (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)).energy i κ))) (f i)) ≤ 2 * (2 * C * A / t) := by
    rw [hf]; exact start_le hR hD M hF2 hG B P₀ p p' T₁ T₂ mE (by positivity) hΦ gap start
  have st1 := st0.trans (show 2 * (2 * C * A / t) ≤ d₀ / √t by rw [hd₀, show 2 * (2 * C * A / t) = 4 * C * A / t by ring]; gcongr)
  have off : ∀ i, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → f i κ = 0 := fun i => by
    rw [hf]
    filter_upwards [(memLp_near_final hR hD M hF2 hG p p' (mE i) i).coeFn_toLp] with κ h1 h2
    rw [h1]; exact near_of_notMem G i fun h => h2 (window i κ h)
  rw [← eσ, ← e₀, ← e₁] at fly
  rw [← e₁]
  have τ' : K'.τ ≤ t := by rwa [eτ]
  have V0 : 0 ≤ K'.V := (w.spread 0 0).nonneg
  have nc := FlightNumbers.nearCost_le b₁' o' N0.le V0 (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) (Lam := c') (d := d₀ / √t) hs0 st
  refine (abs_chsh_sub_le_of_ends (Z := Z) b₁' b₂' o' H0 d00 s1 st τ' mS w st1 hd long hP (E := fun φ₁ φ₂ => b φ₁ φ₂ K'.ρ₁) (fun φ₁ φ₂ x x' h first => ?_) a₀ a₁ b₀ b₁'').trans ?_
  · obtain ⟨γ, g1, k⟩ := way_flight_le b₁' b₂' o' (cover h₁) (cover h₂) z0 w0 y0 i₁ i₂ u₁ u₂ ht0 τ' r₁ r₂ w off (d := d₀ / √t) h (by rw [first]; exact st1) (fly φ₁ φ₂) (by rw [begins, first])
    refine ⟨γ, g1, k.trans (add_le_add (mul_le_mul_of_nonneg_right hZ (sizeOf₂_nonneg f)) ?_)⟩
    have k2 := div_le_div_of_nonneg_right (le_abs_self (K'.nearPath (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) c')) hs0.le
    rw [hH, mul_div_assoc, add_div, mul_div_assoc]
    linarith
  · rw [mul_add, add_div, add_comm]
    exact add_le_add_left err _

end LongTail

end PhyslibColdAtoms.Scattering
