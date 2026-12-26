/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BeamFlight
import PhyslibColdAtoms.Scattering.NearFlightTime

/-!
# The flight time for lasers that are near ideal, up to `S`

## Overview

This file takes the bound of `NearFlightTime` from the wave of the pair to the numbers of pairs, and to `S`. The wave after the collision is that of a smooth beam, as in `BeamFlight`.

## Key results

* `abs_near_count_sub_le` : the number of pairs in each pair of outputs.
* `abs_near_chsh_sub_le` : `S` for a wave that is known.
* `LongTail.exists_near_flight_time` : **after a collision there is a number `C`, and every flight of at least the time `(C (1 + 1/ε))²` has an `S` within `ε + 32 Z (2 + Z) ‖f‖²/P` of that of the model.** `Z` is how far the lasers are off, and `P` the number of selected pairs per trial.

## Hypotheses

Those of `BeamFlight` and of `NearFlightTime`. There is one pair per trial, and no force between the two atoms after the collision.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]

/-! ## A. How the error falls with the time -/

namespace FlightNumbers

variable (K : FlightNumbers)

/-- What a finite flight adds for lasers with `J` states of the pair, times the flight time. -/
noncomputable def nearPath (J : ℕ) (Lam : ℝ) : ℝ := 8 * K.a * (√J + 6) * (K.σ + 4 * (K.ρ₁ - K.ρ₀)) * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.slopeAll 1 Lam

variable {K} in
lemma nearCost_le {A : FlyingAtom} (b : K.Bound A) (o : K.Ordered) (N0 : 0 ≤ K.N) (V0 : 0 ≤ K.V) (J : ℕ) {t s Lam d : ℝ} (hs : 0 < s) (hst : s ≤ t) : K.nearCost J t (Lam / s) d ≤ 4 * d + K.nearPath J Lam / s := by
  obtain ⟨a0, m0, n0, r0, σ0, -, -⟩ := FlightNumbers.Bound.signs b o
  have q0 : 0 ≤ K.q := (norm_nonneg _).trans b.kick_le
  have τ0 : 0 ≤ K.τ := σ0.trans o.σ_le
  have ρ0 : 0 ≤ K.ρ₁ - K.ρ₀ := sub_nonneg.2 o.ρ_le
  have sA : 0 ≤ K.slopeAll := by unfold slopeAll; positivity
  have ht : 0 < t := hs.trans_le hst
  have q1 : placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.slopeAll t (Lam / s) ≤ placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.slopeAll 1 Lam / s := by
    simp only [placeRate, div_one]
    calc _ ≤ K.m * (Lam / s + (K.slopeAll * K.N + K.τ * (K.V + 4 * K.r * K.q * K.N)) / s) + K.n * (2 * K.r * K.N / s) := by gcongr
      _ = _ := by ring
  rw [nearCost, nearPath, mul_div_assoc]
  gcongr

/-- **What a finite flight costs with such lasers**, times the flight time and up to a factor. `T` is the size of the pair, `d₀/t` how far it is from its final momenta at the start, and `Z` how far the lasers are from ideal ones. -/
noncomputable def nearLoss (J : ℕ) (Lam d₀ Z T : ℝ) : ℝ :=
  Z * T * (2 * d₀ + (4 * d₀ + |K.nearPath J Lam|)) + (4 * d₀ + |K.nearPath J Lam|) * (2 * T + Z * T) + (4 * d₀ + |K.nearPath J Lam|) * (2 * d₀ + (4 * d₀ + |K.nearPath J Lam|)) + 8 * K.N * d₀ + |K.flightCost Lam Lam| / 32

end FlightNumbers

/-! ## B. The counts -/

section Counts

variable {A₁ A₂ : FlyingAtom} {B₁ B₂ : ℝ} {k₁ : AtomLasers A₁ ρ₁ Unit B₁} {k₂ : AtomLasers A₂ ρ₂ Unit B₂} {K : FlightNumbers} (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered)
include b₁ b₂ o

omit [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- No state holds more atoms than the pair has at the start. -/
lemma PairFlight.norm_end_le_size {t d φ₁ φ₂ : ℝ} {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {y z : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ y z) (start : sizeOf₂ (y 0 - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d) (i : Fin 2 × Fin 2) :
    ‖z K.ρ₁ i‖ ≤ sizeOf₂ f + d := by
  obtain ⟨a0, -, -, -, σ0, -, -⟩ := FlightNumbers.Bound.signs b₁ o
  have R1 := pairLasers_regular a0 (FlyingAtom.regular b₁ φ₁).1 (FlyingAtom.regular b₂ φ₂).1
  have h1 := h.split.sizeOf₂_le (pairLasers_regular a0 (FlyingAtom.regular b₁ φ₁).2 (FlyingAtom.regular b₂ φ₂).2)
    (pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _)) (right_mem_Icc.2 o.ρ_le)
  have h2 := h.mirror.sizeOf₂_le R1 (pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _)) (right_mem_Icc.2 σ0)
  have mE : ∀ n, Measurable fun κ => -(t * (pairMirror A₁ A₂).energy n κ) := fun n => ((R1.energy n).measurable.const_mul t).neg
  have h3 : sizeOf₂ (z K.ρ₀) = sizeOf₂ (y K.σ) := by
    rw [show z K.ρ₀ = fun n => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy n κ))) (y K.σ n) from funext h.flight]
    exact sizeOf₂_phase (θ := fun n κ => -(t * (pairMirror A₁ A₂).energy n κ)) mE (y K.σ)
  have h4 : sizeOf₂ (fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) = sizeOf₂ f := sizeOf₂_phase (θ := fun n κ => -(t * (pairMirror A₁ A₂).energy n κ)) mE f
  have h5 := sizeOf₂_add_le (y 0 - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) (fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i))
  rw [sub_add_cancel] at h5
  linarith [norm_le_sizeOf₂ (z K.ρ₁) i]

variable (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) {D₁ D₂ : Set Space3} {z₁ z₂ w₁ w₂ : ℝ} (z0 : 0 ≤ z₁ + z₂) (w0 : 0 ≤ w₁ + w₂) (i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁) (i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂)
include h₁ h₂ z0 w0 i₁ i₂

/-- **How far the counts of a pair in such lasers are from those of the model** after a flight of the time `t`. -/
theorem abs_near_count_sub_le {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : K.τ ≤ t) {Q : Set (Both Space3 Space3)} (mQ : MeasurableSet Q) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : K.Wave A₁ A₂ Q t lam e f)
    (off : ∀ i, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → f i κ = 0) {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (start : sizeOf₂ (ψ - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d)
    {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hab : k₁.Flight k₂ () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a b) (h0 : a 0 = extend ψ) (i j : Fin 2) {x : ℝ}
    (hx : (2 * (z₁ + z₂) + 4 * (w₁ + w₂)) * sizeOf₂ f + K.nearCost (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) t lam d ≤ x) :
    |countIn Q (b K.ρ₁ (rung₂ (i, j))) - ∫ κ in Q, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ| ≤ x * (2 * (sizeOf₂ f + d) + x) + K.countError t lam e d := by
  have σ0 : 0 ≤ K.σ := A₁.mirror.duration_nonneg.trans b₁.mirror_end
  obtain ⟨A, -, hB⟩ : ∃ A, 0 ≤ A ∧ ∀ κ, A₁.mirrorBeam.strength κ ≤ A ∧ A₁.splitBeam.strength κ ≤ A ∧ A₂.mirrorBeam.strength κ ≤ A ∧ A₂.splitBeam.strength κ ≤ A := by
    have one : ∀ {A : FlyingAtom} {g : Space3 → ℝ}, WaveSum (fun v => (g ((2 * A.c)⁻¹ • v) : ℂ)) K.m K.n → ∀ κ, g κ ≤ K.m := fun {A g} h κ => by
      have k := h.bounds.1 ((2 * A.c) • κ)
      rw [inv_smul_smul₀ (by have := A.c_pos; positivity), Complex.norm_real] at k
      exact (le_abs_self _).trans k
    exact ⟨K.m, (norm_nonneg _).trans (b₁.mirror_waves.bounds.1 0), fun κ => ⟨one b₁.mirror_waves κ, one b₁.split_waves κ, one b₂.mirror_waves κ, one b₂.split_waves κ⟩⟩
  obtain ⟨a₂, b₂', fly, first⟩ := exists_pairFlight A₁ A₂ hB t σ0 o.ρ_le φ₁ φ₂ ψ
  rw [← first] at start h0
  have k := (near_flight_le b₁ b₂ o h₁ h₂ z0 w0 i₁ i₂ ht hτ hf off fly start hab h0).trans hx
  have c := fly.abs_count_sub_le b₁ b₂ o ht hτ mQ hf start i j 0
  have nz := fly.norm_end_le_size b₁ b₂ o start (i, j)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = k₁.turn () φ₁ * k₂.turn () φ₂ := ⟨_, rfl⟩
  have g1 : ‖γ‖ = 1 := by rw [hγ, norm_mul, k₁.norm_turn, k₂.norm_turn, one_mul]
  rw [← hγ] at k
  have k2 := (norm_le_sizeOf₂ _ (rung₂ (i, j))).trans k
  rw [Pi.sub_apply, Pi.smul_apply] at k2
  have e1 : extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (b₂' K.ρ₁) (rung₂ (i, j)) = b₂' K.ρ₁ (i, j) := rfl
  rw [e1] at k2
  have n2 : ‖γ • b₂' K.ρ₁ (i, j)‖ = ‖b₂' K.ρ₁ (i, j)‖ := by rw [norm_smul, g1, one_mul]
  have x0 : 0 ≤ x := (norm_nonneg _).trans k2
  have n1 : ‖b K.ρ₁ (rung₂ (i, j))‖ ≤ ‖b₂' K.ρ₁ (i, j)‖ + x := by
    have := norm_sub_norm_le (b K.ρ₁ (rung₂ (i, j))) (γ • b₂' K.ρ₁ (i, j)); linarith
  have same : countIn Q (γ • b₂' K.ρ₁ (i, j)) = countIn Q (b₂' K.ρ₁ (i, j)) := by
    rw [countIn_eq mQ, countIn_eq mQ, map_smul, norm_smul, g1, one_mul]
  have s := (abs_countIn_sub_le mQ (b K.ρ₁ (rung₂ (i, j))) (γ • b₂' K.ρ₁ (i, j))).trans (mul_le_mul k2 (show _ ≤ 2 * (sizeOf₂ f + d) + x by linarith) (by positivity) x0)
  rw [same] at s
  exact (abs_sub_le _ _ _).trans (add_le_add s c)

/-- **`S` in such lasers after a flight of a given time**, against the model. `s` is `t` or `√t`. -/
theorem abs_near_chsh_sub_le {t s c d₀ Z : ℝ} (hZ : 2 * (z₁ + z₂) + 4 * (w₁ + w₂) ≤ Z) (d00 : 0 ≤ d₀) (s1 : 1 ≤ s) (hst : s ≤ t) (hτ : K.τ ≤ t) {Q : Set (Both Space3 Space3)} (mQ : MeasurableSet Q) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hf : K.Wave A₁ A₂ Q t (c / s) (c / s) f) (off : ∀ i, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → f i κ = 0) {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (start : sizeOf₂ (ψ - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d₀ / s) (hd : 3 * (d₀ / s) ≤ K.N) (long : K.pathCost c ≤ K.N * s) (hP : 0 < pairsIn Q f)
    {a b : ℝ → ℝ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (fly : ∀ φ₁ φ₂, k₁.Flight k₂ () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)) (h0 : ∀ φ₁ φ₂, a φ₁ φ₂ 0 = extend ψ) (a₀ a₁ b₀ b₁' : ℝ) :
    |countCHSH (fun φ₁ φ₂ i j => countIn Q (b φ₁ φ₂ K.ρ₁ (rung₂ (i, j)))) a₀ a₁ b₀ b₁' - countCHSH (fun φ₁ φ₂ i j => ∫ κ in Q, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁'| ≤
      32 * (Z * (2 + Z) * sizeOf₂ f ^ 2 + K.nearLoss (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) c d₀ Z (sizeOf₂ f) / s) / pairsIn Q f := by
  have hs : 0 < s := by linarith
  have ht : 0 < t := by linarith
  have N0 : 0 ≤ K.N := (norm_nonneg _).trans (hf.size 0)
  have V0 : 0 ≤ K.V := (hf.spread 0 0).nonneg
  have l0 := (hf.steady 0).nonneg
  have T0 := sizeOf₂_nonneg f
  have Z0 : 0 ≤ Z := by linarith
  have nc := FlightNumbers.nearCost_le b₁ o N0 V0 (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) (Lam := c) (d := d₀ / s) hs hst
  have cc := countError_le (E := c) (e := c / s) b₁ o hs hst N0 V0 l0 (by positivity : 0 ≤ d₀ / s) le_rfl le_rfl hd long
  unfold FlightNumbers.nearLoss
  obtain ⟨H, hH⟩ : ∃ H, H = 4 * d₀ + |K.nearPath (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) c| := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [hH]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = sizeOf₂ f := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 1 / s := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have v1 : v ≤ 1 := by rw [hv]; exact (div_le_one hs).2 s1
  have dv : ∀ y, y / s = y * v := fun y => by rw [hv]; ring
  have nc' : K.nearCost (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) t (c / s) (d₀ / s) ≤ H * v := by
    refine nc.trans ?_
    rw [dv, dv, hH]
    have := mul_le_mul_of_nonneg_right (le_abs_self (K.nearPath (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) c)) v0
    linarith
  rw [← hH, ← hT, dv]
  rw [← hT] at T0
  have big : ∀ φ₁ φ₂ i j, |countIn Q (b φ₁ φ₂ K.ρ₁ (rung₂ (i, j))) - ∫ κ in Q, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ| ≤
      Z * (2 + Z) * T ^ 2 + (Z * T * (2 * d₀ + H) + H * (2 * T + Z * T) + H * (2 * d₀ + H) + 8 * K.N * d₀ + |K.flightCost c c| / 32) * v := fun φ₁ φ₂ i j => by
    have k := abs_near_count_sub_le b₁ b₂ o h₁ h₂ z0 w0 i₁ i₂ ht hτ mQ hf off start (fly φ₁ φ₂) (h0 φ₁ φ₂) i j (x := Z * T + H * v) (by
      rw [← hT]
      exact add_le_add (mul_le_mul_of_nonneg_right hZ T0) nc')
    refine k.trans ((add_le_add_right cc _).trans ?_)
    rw [← hT, dv, dv]
    have q1 := mul_le_mul_of_nonneg_right (le_abs_self (K.flightCost c c)) v0
    have q2 : v * v ≤ v := mul_le_of_le_one_left v0 v1
    have q3 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ H * (2 * d₀ + H) by positivity)
    nlinarith
  have k := abs_countCHSH_sub_le_of_counts big (fun _ _ _ _ => countIn_nonneg _ _) hP (fun φ₁ φ₂ => sum_modelCount A₁ A₂ φ₁ φ₂ Q f) a₀ a₁ b₀ b₁'
  exact k

end Counts

/-! ## C. After a collision -/

/-- **A flight time that is long enough for a number of errors that fall like `1/√t`.** -/
lemma exists_time_constant {N P : ℝ} (hN : 0 < N) (hP : 0 < P) (a d Y : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {ε t : ℝ}, 0 < ε → (C * (1 + 1 / ε)) ^ 2 ≤ t → 1 ≤ √t ∧ √t ≤ t ∧ 3 * (d / √t) ≤ N ∧ a ≤ N * √t ∧ 32 * (Y / √t) / P ≤ ε := by
  obtain ⟨x, hx⟩ : ∃ x, x = 32 * |Y| / P := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  obtain ⟨u, hu⟩ : ∃ u, u = |a| / N + 3 * |d| / N := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  refine ⟨1 + x + u, by positivity, fun {ε t} hε ht => ?_⟩
  have ie : 0 < 1 / ε := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have big : (1 + x + u) * (1 + 1 / ε) ≤ s := by rw [hs]; exact Real.le_sqrt_of_sq_le ht
  have s1 : 1 + x + u + 1 / ε + x * (1 / ε) ≤ s := by nlinarith [mul_nonneg u0 ie.le]
  have q2 : 0 ≤ x * (1 / ε) := by positivity
  have s0 : 1 ≤ s := by linarith
  have sq : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt (le_trans (sq_nonneg _) ht)
  have hs0 : 0 < s := by linarith
  have us : u ≤ s := by linarith
  have xs : x * (1 / ε) ≤ s := by linarith
  rw [← hs]
  have h1 : |a| / N ≤ s := le_trans (by rw [hu]; exact le_add_of_nonneg_right (by positivity)) us
  have h2 : 3 * |d| / N ≤ s := le_trans (by rw [hu]; exact le_add_of_nonneg_left (by positivity)) us
  rw [div_le_iff₀ hN] at h1 h2
  refine ⟨s0, by nlinarith, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hs0]
    linarith [le_abs_self d]
  · linarith [le_abs_self a]
  · rw [mul_one_div, div_le_iff₀ hε, hx, div_le_iff₀ hP] at xs
    rw [← mul_div_assoc, div_div, div_le_iff₀ (by positivity)]
    linarith [le_abs_self Y]

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)

/-- The numbers of a flight, with those of a wave from a smooth beam. -/
lemma exists_numbers {κ₁ κ₂ A : ℝ} (hF : SmoothBeam κ₁ κ₂ A F) {K : FlightNumbers} (o : K.Ordered) (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ)
    (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i))
    {S : Set (Both Space3 Space3)} (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β) (aE : ∀ i, EdgeArea (bothIn (E i)) β) (aS : EdgeArea S β) :
    ∃ (K' : FlightNumbers) (c : ℝ), 0 < K'.N ∧ (K'.σ = K.σ ∧ K'.ρ₀ = K.ρ₀ ∧ K'.ρ₁ = K.ρ₁ ∧ K'.τ = K.τ) ∧ K'.Ordered ∧ K'.Bound (B.flying₁ M P₀ p p' T₁) ∧ K'.Bound (B.flying₂ M P₀ p p' T₂) ∧
      (∀ {A : FlyingAtom} {ρ : Type} [Fintype ρ] {B : ℝ} {k : AtomLasers A ρ Unit B}, K.Cover k () → K'.Cover k ()) ∧
      ∀ {t : ℝ}, 1 ≤ t → K'.Wave (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) S t (c / √t) (c / √t) fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _ := by
  obtain ⟨N, V, c, N0, c0, wave⟩ := exists_wave_of_beam hR hD M hF2 hG hF K B P₀ p p' T₁ T₂ mE mS hβ aE aS
  exact ⟨{ K with N := N, V := V }, c, N0, ⟨rfl, rfl, rfl, rfl⟩, ⟨o.w_pos, o.σ_le, o.ρ₀_nonneg, o.ρ_le, o.ρ₁_le⟩,
    ⟨b₁.mirror_le, b₁.split_le, b₁.mirror_waves, b₁.split_waves, b₁.c_le, b₁.kick_le, b₁.part, b₁.mirror_end, b₁.split_start, b₁.split_end⟩,
    ⟨b₂.mirror_le, b₂.split_le, b₂.mirror_waves, b₂.split_waves, b₂.c_le, b₂.kick_le, b₂.part, b₂.mirror_end, b₂.split_start, b₂.split_end⟩,
    fun h => ⟨h.kinetic, h.kick, h.mirror_row, h.mirror_col, h.mirror_waves, h.split_row, h.split_col, h.split_waves⟩, wave⟩

/-- **The flight time for lasers that are near ideal**, by `z₁` and `z₂` in the mirror pulse and by `w₁` and `w₂` in the splitting pulse. For every flight of at least the time `(C (1 + 1/ε))²` the `S` from the numbers of pairs is within `ε + 32 Z (2 + Z) ‖f‖²/P` of that of the model for the final momenta. -/
theorem exists_near_flight_time {κ₁ κ₂ A : ℝ} (hF : SmoothBeam κ₁ κ₂ A F) {K : FlightNumbers} (o : K.Ordered) (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ)
    (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i))
    {S : Set (Both Space3 Space3)} (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β) (aE : ∀ i, EdgeArea (bothIn (E i)) β) (aS : EdgeArea S β)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) (hP : 0 < pairsIn S f)
    {B₁ B₂ : ℝ} {k₁ : AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ Unit B₁} {k₂ : AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ Unit B₂} (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) {D₁ D₂ : Set Space3} {z₁ z₂ w₁ w₂ Z : ℝ} (z0 : 0 ≤ z₁ + z₂) (w0 : 0 ≤ w₁ + w₂)
    (hZ : 2 * (z₁ + z₂) + 4 * (w₁ + w₂) ≤ Z) (i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁) (i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂) (window : ∀ i, ∀ κ ∈ bothIn (E i), κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) :
    ∃ C, 0 ≤ C ∧ ∀ {ε t : ℝ}, 0 < ε → K.τ ≤ t → (C * (1 + 1 / ε)) ^ 2 ≤ t →
    ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ → ∀ {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
    (∀ i, ψ i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E i) Φ i κ) →
    ∀ {a b : ℝ → ℝ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, (∀ φ₁ φ₂, k₁.Flight k₂ () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)) → (∀ φ₁ φ₂, a φ₁ φ₂ 0 = extend ψ) →
    ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (b φ₁ φ₂ K.ρ₁ (rung₂ (i, j)))) a₀ a₁ b₀ b₁ -
      countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤ ε + 32 * (Z * (2 + Z) * sizeOf₂ f ^ 2) / pairsIn S f := by
  obtain ⟨K', c, N0, ⟨eσ, e₀, e₁, eτ⟩, o', b₁', b₂', cover, wave⟩ := exists_numbers hR hD M hF2 hG hF o B P₀ p p' T₁ T₂ b₁ b₂ mE mS hβ aE aS
  obtain ⟨C, C0, hC⟩ := exists_gap_rate hR hD M κ₁ κ₂
  rw [← eσ, ← e₀, ← e₁] at i₁ i₂
  have A0 := hF.nonneg
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = 4 * C * A := ⟨_, rfl⟩
  have d00 : 0 ≤ d₀ := by rw [hd₀]; positivity
  obtain ⟨C', C0', time⟩ := exists_time_constant N0 hP (K'.pathCost c) d₀ (K'.nearLoss (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) c d₀ Z (sizeOf₂ f))
  refine ⟨C', C0', fun {ε t} hε hτ ht {Φ} hΦ {ψ} start {a b} fly begins a₀ a₁ b₀ b₁'' => ?_⟩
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
  refine (abs_near_chsh_sub_le b₁' b₂' o' (cover h₁) (cover h₂) z0 w0 i₁ i₂ hZ d00 s1 st (by rwa [eτ]) mS w off st1 hd long hP fly begins a₀ a₁ b₀ b₁'').trans ?_
  rw [mul_add, add_div, add_comm]
  exact add_le_add_left err _

end LongTail

end PhyslibColdAtoms.Scattering
