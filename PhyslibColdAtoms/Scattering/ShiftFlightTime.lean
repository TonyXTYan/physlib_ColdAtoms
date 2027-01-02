/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ShiftCounts
import PhyslibColdAtoms.Scattering.PhotonDispersion

/-!
# One speed of light for every flight time

## Overview

In `FieldFlightTime` and `PhotonDispersion` the light must be faster for a longer flight, because the bound counts the whole shift of the energy by the quantum field. This file joins `ShiftPulses` and `ShiftCounts`. The shift drops out of `S` when the field acts on both flights, so one speed of light is enough for every flight.

## Key results

* `LongTail.exists_shift_flight_time` : the flight time for any couplings on the two flights that only shift the energies. The shift that is allowed doesn't depend on the flight time.
* `LongTail.exists_field_flight_all` : the same for the quantum field, with one frequency for every flight time.
* `exists_speed_all_flights` : **for any `ε > 0` there are pulses and a number `C`. For each `ε' > 0` there is one speed `c₀`, and for all light that is faster and every flight of at least the time `(C (1 + 1/ε'))²`, `S` is within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model.**

## Hypotheses

Those of `PhotonDispersion`, with one change. There the pair enters the mirror pulses without photons, and the field acts from then on. Here the field acts from the time `t₁` before the mirror pulses on, and the pair has no photons at that time. The field is off for the first part `t - t₁` of the first flight, which is at most `h`. `h` is any fixed number,
and `C` and `c₀` depend on it.

The wave at the time `t₁` before the mirror pulses is the one that a free flight takes to the wave of the collision at the mirror pulses. That wave is exact, with the force between the atoms. So the force and the field never act together here: what the tail of the force does after the time `h` is counted as if the field were off.

The speed `c₀` has no value here. Motions with these couplings exist for every start, by `exists_fieldPulses`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. `S` with small shifts -/

section Counts

variable {A₁ A₂ : FlyingAtom} {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {K : FlightNumbers}

namespace FlightNumbers

variable (K : FlightNumbers)

/-- What the pulses cost for a pair with `J` states, over `1/s + l`. -/
noncomputable def shiftPath (J : ℕ) (c d₀ : ℝ) : ℝ := 4 * d₀ + |K.nearPath J c| + 64 * K.a * (√J + 6) * (K.σ + 4 * (K.ρ₁ - K.ρ₀)) * K.m * K.N

/-- What the interference of the missed parts and the unequal flights cost, over `1/s + l`. -/
noncomputable def shiftPlaces (c h : ℝ) : ℝ := |K.overlap 1 c c| + 2048 * K.N ^ 2 * (1 + Real.pi / K.w) + 144 * h * K.N ^ 2

/-- What both cost together for the counts. `Z` is how far the lasers are off, and `T` the size of the wave. -/
noncomputable def shiftLoss (J : ℕ) (c d₀ h Z T : ℝ) : ℝ :=
  Z * T * (2 * d₀ + (12 * T + 2 * K.shiftPath J c d₀)) + (12 * T + 2 * K.shiftPath J c d₀) * (2 * T + Z * T) + 2 * (12 * T + 2 * K.shiftPath J c d₀) * (2 * d₀ + (12 * T + 2 * K.shiftPath J c d₀)) +
    2 * K.shiftPath J c d₀ * T + 2 * K.shiftPath J c d₀ * (2 * d₀ + K.shiftPath J c d₀) + K.shiftPlaces c h

variable {K}

/-- A long flight with a small shift costs little, and not more for a longer flight. -/
lemma shift_costs_le (b₁ : K.Bound A₁) (o : K.Ordered) (N0 : 0 ≤ K.N) (V0 : 0 ≤ K.V) (J : ℕ) {t s c d₀ l T : ℝ} (hs : 0 < s) (hst : s ≤ t) (d00 : 0 ≤ d₀) (l0 : 0 ≤ l) (hT : T ≤ 4 * t) :
    K.nearCost J t (K.withShift (c / s) l T t) (d₀ / s) ≤ K.shiftPath J c d₀ * (1 / s + l) ∧
    K.overlap t (K.withShift (c / s) l T t) (c / s) ≤ (|K.overlap 1 c c| + 2048 * K.N ^ 2 * (1 + Real.pi / K.w)) * (1 / s + l) := by
  obtain ⟨a0, m0, n0, r0, σ0, st, sl⟩ := FlightNumbers.Bound.signs b₁ o
  have ρ0 : 0 ≤ K.ρ₁ - K.ρ₀ := sub_nonneg.2 o.ρ_le
  have w0 := o.w_pos
  have pi0 := Real.pi_pos
  have ht : 0 < t := hs.trans_le hst
  have x1 : T * (2 * l) * K.N / t ≤ 8 * l * K.N := by
    rw [div_le_iff₀ ht]
    calc _ ≤ 4 * t * (2 * l) * K.N := by gcongr
      _ = _ := by ring
  have v0 : 0 ≤ 1 / s := by positivity
  constructor
  · have near := nearCost_le b₁ o N0 V0 J (Lam := c) (d := d₀ / s) hs hst
    have e : K.nearCost J t (K.withShift (c / s) l T t) (d₀ / s) = K.nearCost J t (c / s) (d₀ / s) + 8 * K.a * (√J + 6) * (K.σ + 4 * (K.ρ₁ - K.ρ₀)) * K.m * (T * (2 * l) * K.N / t) := by
      simp only [nearCost, withShift, placeRate]; ring
    have y := mul_le_mul_of_nonneg_left x1 (show 0 ≤ 8 * K.a * (√J + 6) * (K.σ + 4 * (K.ρ₁ - K.ρ₀)) * K.m by positivity)
    have y2 : K.nearPath J c / s ≤ |K.nearPath J c| * (1 / s) := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right (le_abs_self _) v0
    have y3 : 0 ≤ (4 * d₀ + |K.nearPath J c|) * l := by positivity
    have y4 : 0 ≤ 64 * K.a * (√J + 6) * (K.σ + 4 * (K.ρ₁ - K.ρ₀)) * K.m * K.N * (1 / s) := by positivity
    have e2 : 4 * (d₀ / s) = 4 * d₀ * (1 / s) := by ring
    rw [e, shiftPath]
    linarith
  · have e : K.overlap t (K.withShift (c / s) l T t) (c / s) = K.overlap t (c / s) (c / s) + 256 * K.N * (1 + Real.pi / K.w) * (T * (2 * l) * K.N / t) := by simp only [overlap, withShift]; ring
    have q3 : K.overlap t (c / s) (c / s) ≤ K.overlap 1 c c / s := by
      simp only [overlap, div_one]
      have h1 : K.slope * K.N / t ≤ K.slope * K.N / s := by gcongr
      calc _ ≤ (256 * (c / s + K.slope * K.N / s) * K.N + 162 * (c / s)) * (1 + Real.pi / K.w) := by gcongr
        _ = _ := by ring
    have y := mul_le_mul_of_nonneg_left x1 (show 0 ≤ 256 * K.N * (1 + Real.pi / K.w) by positivity)
    have y2 : K.overlap 1 c c / s ≤ |K.overlap 1 c c| * (1 / s) := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right (le_abs_self _) v0
    have y3 : 0 ≤ |K.overlap 1 c c| * l := by positivity
    have y4 : 0 ≤ 2048 * K.N ^ 2 * (1 + Real.pi / K.w) * (1 / s) := by positivity
    rw [e]
    linarith

end FlightNumbers

/-- The count in a state near `γ y`, for two sizes of error in turn. -/
lemma abs_countIn_near_le {Q : Set (Both Space3 Space3)} (mQ : MeasurableSet Q) {E y g : Packet (Both Space3 Space3)} {γ : ℂ} (g1 : ‖γ‖ = 1) {n x₁ x₂ : ℝ} (ny : ‖y‖ ≤ n) (h₁ : ‖E - γ • y‖ ≤ x₁) (h₂ : ‖y - g‖ ≤ x₂) :
    |countIn Q E - countIn Q g| ≤ x₁ * (2 * n + x₁) + x₂ * (2 * n + x₂) := by
  have n2 : ‖γ • y‖ = ‖y‖ := by rw [norm_smul, g1, one_mul]
  have x0 : 0 ≤ x₁ := (norm_nonneg _).trans h₁
  have x0' : 0 ≤ x₂ := (norm_nonneg _).trans h₂
  have a1 : ‖E‖ ≤ ‖y‖ + x₁ := by have := norm_sub_norm_le E (γ • y); linarith
  have a2 : ‖g‖ ≤ ‖y‖ + x₂ := by have := norm_sub_norm_le g y; rw [norm_sub_rev] at this; linarith
  have same : countIn Q (γ • y) = countIn Q y := by rw [countIn_eq mQ, countIn_eq mQ, map_smul, norm_smul, g1, one_mul]
  have s1 := (abs_countIn_sub_le mQ E (γ • y)).trans (mul_le_mul h₁ (show _ ≤ 2 * n + x₁ by linarith) (by positivity) x0)
  have s2 := (abs_countIn_sub_le mQ y g).trans (mul_le_mul h₂ (show _ ≤ 2 * n + x₂ by linarith) (by positivity) x0')
  rw [same] at s1
  exact (abs_sub_le _ _ _).trans (add_le_add s1 s2)

end Counts

/-! ## B. After a collision -/

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)

/-- **The flight time with couplings that act at all times and only shift the energies.** For each `ε` there is a number `l`, and shifts up to `l` change `S` by at most `ε`, for every flight that is long enough. `l` doesn't depend on the flight time. The couplings act from the time `t₁` before the mirror pulses on, which begins at most `h` after the
collision. -/
theorem exists_shift_flight_time (ρ₁ ρ₂ : Type) [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {κ₁ κ₂ A : ℝ} (hF : SmoothBeam κ₁ κ₂ A F) {K : FlightNumbers} (o : K.Ordered) (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ)
    (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i))
    {S : Set (Both Space3 Space3)} (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β) (aE : ∀ i, EdgeArea (bothIn (E i)) β) (aS : EdgeArea S β)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) (hP : 0 < pairsIn S f) {Z h : ℝ} (Z0 : 0 ≤ Z) (h0 : 0 ≤ h) :
    ∃ C, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ∃ l > (0 : ℝ), ∀ {t t₁ : ℝ}, K.τ ≤ t → (C * (1 + 1 / ε)) ^ 2 ≤ t → 0 ≤ t₁ → t₁ ≤ t → t - t₁ ≤ h →
    ∀ {B₁ B₂ : ℝ} {k₁ : AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ Unit B₁} {k₂ : AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ Unit B₂}, K.Cover k₁ () → K.Cover k₂ () → ∀ {D₁ D₂ : Set Space3} {z₁ z₂ w₁ w₂ : ℝ}, 0 ≤ z₁ + z₂ → 0 ≤ w₁ + w₂ →
      2 * (z₁ + z₂) + 4 * (w₁ + w₂) ≤ Z → k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁ → k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂ → (∀ i, ∀ κ ∈ bothIn (E i), κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) →
    ∀ {E₁ F₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {E₂ F₂ : Lasers (Fin 2 ⊕ ρ₂) Space3}, WayLasers E₁ → WayLasers E₂ → WayLasers F₁ → WayLasers F₂ → ∀ {s₁ s₂ : Fin 2 → Space3 → ℝ}, SmallShift s₁ l → SmallShift s₂ l →
      ShiftedWay E₁ D₁ (-t₁) 0 s₁ l → ShiftedWay E₂ D₂ (-t₁) 0 s₂ l → ShiftedWay F₁ D₁ K.σ (t + K.ρ₀) s₁ l → ShiftedWay F₂ D₂ K.σ (t + K.ρ₀) s₂ l →
    ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ → ∀ {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
    (∀ i, ψ i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E i) Φ i κ) →
    ∀ {x a c b : ℝ → ℝ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
      (∀ φ₁ φ₂, FieldPulses E₁ (k₁.mirror ()) F₁ (k₁.split () φ₁) E₂ (k₂.mirror ()) F₂ (k₂.split () φ₂) t (2 * t) t₁ K.σ K.ρ₀ K.ρ₁ (x φ₁ φ₂) (a φ₁ φ₂) (c φ₁ φ₂) (b φ₁ φ₂)) → (∀ φ₁ φ₂, x φ₁ φ₂ (-t₁) = extend ψ) →
    ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (b φ₁ φ₂ K.ρ₁ (rung₂ (i, j)))) a₀ a₁ b₀ b₁ -
      countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤ ε + 32 * (Z * (2 + Z) * sizeOf₂ f ^ 2) / pairsIn S f := by
  obtain ⟨K', c', N0, ⟨eσ, e₀, e₁, eτ⟩, o', b₁', b₂', cover, wave⟩ := exists_numbers hR hD M hF2 hG hF o B P₀ p p' T₁ T₂ b₁ b₂ mE mS hβ aE aS
  obtain ⟨C, C0, hC⟩ := exists_gap_rate hR hD M κ₁ κ₂
  have A0 := hF.nonneg
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = 4 * C * A := ⟨_, rfl⟩
  have d00 : 0 ≤ d₀ := by rw [hd₀]; positivity
  obtain ⟨J, hJ⟩ : ∃ J, J = Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h', h' = h + K'.σ + K'.ρ₀ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = sizeOf₂ f := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; exact sizeOf₂_nonneg f
  have σ0 : 0 ≤ K'.σ := (B.flying₁ M P₀ p p' T₁).mirror.duration_nonneg.trans b₁'.mirror_end
  have h0' : 0 ≤ h' := by rw [hh']; linarith [o'.ρ₀_nonneg]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = K'.shiftLoss J c' d₀ h' Z T := ⟨_, rfl⟩
  obtain ⟨C', C0', time⟩ := exists_time_constant N0 hP 0 d₀ |Y|
  refine ⟨2 * C', by positivity, fun {ε} hε => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, l = min 1 (ε * pairsIn S f / (64 * (|Y| + 1))) := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have l1 : l ≤ 1 := by rw [hl]; exact min_le_left _ _
  have lY : 32 * (|Y| * l) / pairsIn S f ≤ ε / 2 := by
    have k : l ≤ ε * pairsIn S f / (64 * (|Y| + 1)) := by rw [hl]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at k
    rw [div_le_iff₀ hP]
    linarith
  refine ⟨l, l0, fun {t t₁} hτ ht t0 t1 th {B₁ B₂ k₁ k₂} h₁ h₂ {D₁ D₂ z₁ z₂ w₁ w₂} z0 w0 hZ i₁ i₂ window {E₁ F₁ E₂ F₂} u₁ u₂ v₁ v₂ {s₁ s₂} q₁ q₂ r₁ r₂ r₁' r₂' {Φ} hΦ {ψ} start {x a c b} fly begins a₀ a₁ b₀ b₁'' => ?_⟩
  have e2 : 2 * C' * (1 + 1 / ε) = C' * (1 + 1 / (ε / 2)) + C' := by field_simp; ring
  obtain ⟨s1, st, -, -, err⟩ := time (half_pos hε) (t := t) (le_trans (pow_le_pow_left₀ (by positivity) (by rw [e2]; linarith) 2) ht)
  rw [← eσ, ← e₀, ← e₁] at i₁ i₂ fly
  rw [← eσ, ← e₀] at r₁' r₂'
  rw [← e₁]
  have hs0 : 0 < √t := by linarith
  have ht0 : 0 < t := by linarith
  have w := wave (s1.trans st)
  rw [← hf] at w
  have gap := hC hG hF.nearSmooth ht0 hΦ
  rw [mul_zero, add_zero] at gap
  have st0 : sizeOf₂ (ψ - fun i => mult (fun κ => ph (-(t * (pairMirror (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)).energy i κ))) (f i)) ≤ 2 * (2 * C * A / t) := by
    rw [hf]; exact start_le hR hD M hF2 hG B P₀ p p' T₁ T₂ mE (by positivity) hΦ gap start
  have st1 := st0.trans (show 2 * (2 * C * A / t) ≤ d₀ / √t by rw [hd₀, show 2 * (2 * C * A / t) = 4 * C * A / t by ring]; gcongr)
  have off : ∀ i, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → f i κ = 0 := fun i => by
    rw [hf]
    filter_upwards [(memLp_near_final hR hD M hF2 hG p p' (mE i) i).coeFn_toLp] with κ h1 h2
    rw [h1]; exact near_of_notMem G i fun h => h2 (window i κ h)
  have τ' : K'.τ ≤ t := by rwa [eτ]
  have V0 : 0 ≤ K'.V := (w.spread 0 0).nonneg
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = t + K'.ρ₀ - K'.σ := ⟨_, rfl⟩
  have Δ0 : 0 ≤ Δ := by rw [hΔ]; linarith [o'.σ_le, o'.ρ₀_nonneg]
  have near : |t₁ - t| + |Δ - t| ≤ h' := by
    have a1 : |t₁ - t| ≤ h := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact th
    have a2 : |Δ - t| ≤ K'.σ + K'.ρ₀ := by rw [hΔ, abs_le]; constructor <;> linarith [o'.ρ₀_nonneg]
    rw [hh']; linarith
  have long : t₁ + Δ ≤ 4 * t := by rw [hΔ]; linarith [o'.ρ_le, o'.ρ₁_le]
  obtain ⟨n1, n2⟩ := FlightNumbers.shift_costs_le b₁' o' N0.le V0 J (c := c') (d₀ := d₀) (l := l) (T := t₁ + Δ) hs0 st d00 l0.le long
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / √t + l := ⟨_, rfl⟩
  have iv : 1 / √t ≤ 1 := (div_le_one hs0).2 s1
  have iv0 : 0 < 1 / √t := by positivity
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have u2 : u ≤ 2 := by rw [hu]; linarith
  rw [← hu] at n1 n2
  obtain ⟨H, hH⟩ : ∃ H, H = K'.shiftPath J c' d₀ := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by
    obtain ⟨a0, m0, -, -, -, -, -⟩ := FlightNumbers.Bound.signs b₁' o'
    have := sub_nonneg.2 o'.ρ_le
    rw [hH, FlightNumbers.shiftPath]; positivity
  rw [← hH] at n1
  have big : ∀ φ₁ φ₂ i j, |countIn S (b φ₁ φ₂ K'.ρ₁ (rung₂ (i, j))) - ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ| ≤ Z * (2 + Z) * T ^ 2 + Y * u := fun φ₁ φ₂ i j => by
    obtain ⟨γ, y, g1, ys, near₁, near₂⟩ := field_flight_le b₁' b₂' o' (cover h₁) (cover h₂) z0 w0 i₁ i₂ u₁ u₂ v₁ v₂ ht0 τ' t0 q₁ q₂ r₁ r₂ r₁' r₂' mS w off st1 (fly φ₁ φ₂) (begins φ₁ φ₂)
    rw [← hJ, ← hΔ, ← hT] at near₁
    rw [← hJ, ← hΔ] at near₂
    rw [← hT] at ys
    have k1 := (norm_le_sizeOf₂ _ (rung₂ (i, j))).trans near₁
    have k2 := (norm_le_sizeOf₂ _ (i, j)).trans near₂
    have k3 := (norm_le_sizeOf₂ y (i, j)).trans ys
    have cnt := abs_countIn_near_le mS g1 k3 k1 k2
    have pl := abs_count_paths_le b₁' b₂' o' ht0 t0 Δ0 near q₁ q₂ mS w φ₁ φ₂ i j 0
    refine (abs_sub_le _ _ _).trans ((add_le_add cnt pl).trans ?_)
    have d1 : d₀ / √t ≤ d₀ * u := by rw [div_eq_mul_one_div, hu]; exact mul_le_mul_of_nonneg_left (by linarith) d00
    have d2 : 0 ≤ d₀ / √t := by positivity
    have lu : l ≤ u := by rw [hu]; linarith
    have x1 : (2 * (z₁ + z₂) + 4 * (w₁ + w₂) + 12 * l) * T + 2 * K'.nearCost J t (K'.withShift (c' / √t) l (t₁ + Δ) t) (d₀ / √t) ≤ Z * T + (12 * T + 2 * H) * u := by
      have := mul_le_mul_of_nonneg_right hZ T0
      have := mul_le_mul_of_nonneg_right lu T0
      linarith
    have x10 := (norm_nonneg _).trans k1
    have x20 := (norm_nonneg _).trans k2
    have y1 : ((2 * (z₁ + z₂) + 4 * (w₁ + w₂) + 12 * l) * T + 2 * K'.nearCost J t (K'.withShift (c' / √t) l (t₁ + Δ) t) (d₀ / √t)) * (2 * (T + d₀ / √t) + ((2 * (z₁ + z₂) + 4 * (w₁ + w₂) + 12 * l) * T + 2 * K'.nearCost J t (K'.withShift (c' / √t) l (t₁ + Δ) t) (d₀ / √t))) ≤
        (Z * T + (12 * T + 2 * H) * u) * (2 * (T + d₀ * u) + (Z * T + (12 * T + 2 * H) * u)) := by gcongr
    have y2 : K'.nearCost J t (K'.withShift (c' / √t) l (t₁ + Δ) t) (d₀ / √t) * (2 * (T + d₀ / √t) + K'.nearCost J t (K'.withShift (c' / √t) l (t₁ + Δ) t) (d₀ / √t)) ≤ H * u * (2 * (T + d₀ * u) + H * u) := by gcongr
    have y3 : 144 * l * h' * K'.N ^ 2 ≤ 144 * h' * K'.N ^ 2 * u := by
      have := mul_le_mul_of_nonneg_left lu (show 0 ≤ 144 * h' * K'.N ^ 2 by positivity); linarith
    have uu : u * u ≤ 2 * u := mul_le_mul_of_nonneg_right u2 u0
    have A1 : 0 ≤ 12 * T + 2 * H := by positivity
    have y4 := mul_le_mul_of_nonneg_left uu (show 0 ≤ (12 * T + 2 * H) * (2 * d₀ + (12 * T + 2 * H)) by positivity)
    have y5 := mul_le_mul_of_nonneg_left uu (show 0 ≤ H * (2 * d₀ + H) by positivity)
    have eY : Y = Z * T * (2 * d₀ + (12 * T + 2 * H)) + (12 * T + 2 * H) * (2 * T + Z * T) + 2 * (12 * T + 2 * H) * (2 * d₀ + (12 * T + 2 * H)) + 2 * H * T + 2 * H * (2 * d₀ + H) +
        (|K'.overlap 1 c' c'| + 2048 * K'.N ^ 2 * (1 + Real.pi / K'.w) + 144 * h' * K'.N ^ 2) := by rw [hY, hH]; rfl
    rw [eY]
    linarith
  refine (abs_countCHSH_sub_le_of_counts big (fun _ _ _ _ => countIn_nonneg _ _) hP (fun φ₁ φ₂ => sum_modelCount _ _ φ₁ φ₂ S f) a₀ a₁ b₀ b₁'').trans ?_
  rw [← hT, mul_add, add_div, add_comm]
  refine add_le_add_left ?_ _
  have y1 : Y * u ≤ |Y| / √t + |Y| * l := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self Y) u0).trans_eq ?_
    rw [hu]; ring
  have y2 : 32 * (Y * u) / pairsIn S f ≤ 32 * (|Y| / √t) / pairsIn S f + 32 * (|Y| * l) / pairsIn S f := by rw [← add_div, ← mul_add]; gcongr
  linarith

/-- **The flight time for two atoms that feel the quantum field at all times, with one frequency for every flight time.** The field acts from the time `t₁` before the mirror pulses on, which begins at most `h` after the collision. The light is within `q`, comes in the fields `F₁`, `F₁'`, `F₂` and `F₂'` and is off by at most `ε`. Neither `C` nor
the frequency `ω'` depends on the times `t` and `t₁`, on the momenta of the photons or on the modes. -/
theorem exists_field_flight_all {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ J₁ J₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype X₁] [Fintype X₂] [Fintype Γ₁] [Fintype Γ₂] [Fintype K₁] [Fintype K₂] [Fintype J₁] [Fintype J₂] [DecidableEq K₁] [DecidableEq K₂]
    {N₁ N₂ : ℕ} [DecidableEq (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))] [DecidableEq (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ}
    {κ₁ κ₂ A : ℝ} (hF : SmoothBeam κ₁ κ₂ A F) {K : FlightNumbers} (o : K.Ordered) (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ)
    (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i))
    {S : Set (Both Space3 Space3)} (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β) (aE : ∀ i, EdgeArea (bothIn (E i)) β) (aS : EdgeArea S β)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) (hP : 0 < pairsIn S f)
    {m₁ n₁ m₂ n₂ : ℝ} (l₁ : LightAtom.PlaneFields (B.flying₁ M P₀ p p' T₁) m₁ n₁) (l₂ : LightAtom.PlaneFields (B.flying₂ M P₀ p p' T₂) m₂ n₂) {level₁ : J₁ → Level K₁ N₁} {level₂ : J₂ → Level K₂ N₂} (out₁ : ∀ f, (level₁ f).block ≠ 0) (out₂ : ∀ f, (level₂ f).block ≠ 0)
    {D₁ D₂ : Set Space3} {R' : ℝ} (hD₁ : ∀ κ ∈ D₁, ‖κ‖ ≤ R') (hD₂ : ∀ κ ∈ D₂, ‖κ‖ ≤ R') (window : ∀ i, ∀ κ ∈ bothIn (E i), κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) (F₁ F₁' F₂ F₂' : LightFields) (q C₁ C₂ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ : ℝ) {ε h : ℝ} (hε : 0 < ε) (h0 : 0 ≤ h) :
    ∃ C, 0 ≤ C ∧ ∀ {ε' : ℝ}, 0 < ε' → ∃ ω' : ℝ, ∀ {t t₁ : ℝ}, K.τ ≤ t → (C * (1 + 1 / ε')) ^ 2 ≤ t → 0 ≤ t₁ → t₁ ≤ t → t - t₁ ≤ h → ∀ ω₁ ≥ ω', ∀ ω₂ ≥ ω', ∀ {M₁ : FieldModes K₁} {M₂ : FieldModes K₂} {photon₁ photon₂ : Space3}
    {ℓ₁ : LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁)} {ℓ₂ : LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂)}, ℓ₁.InField M₁ γ₁ photon₁ → ℓ₂.InField M₂ γ₂ photon₂ →
    ℓ₁.mirror = F₁ → ℓ₁.split = F₁' → ℓ₂.mirror = F₂ → ℓ₂.split = F₂' → M₁.Within photon₁ q → M₂.Within photon₂ q →
    ∀ (c₁ : (ℓ₁.whole level₁ M₁ ω₁).Beams D₁ C₁ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁) (c₂ : (ℓ₂.whole level₂ M₂ ω₂).Beams D₂ C₂ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂) {z₁ u₁ z₂ u₂ : ℝ}, ℓ₁.Good γ₁ M₁ out₁ ω₁ D₁ K.σ K.ρ₀ K.ρ₁ c₁ z₁ u₁ → ℓ₂.Good γ₂ M₂ out₂ ω₂ D₂ K.σ K.ρ₀ K.ρ₁ c₂ z₂ u₂ →
    2 * (z₁ + z₂) + 4 * (u₁ + u₂) ≤ ε →
    ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ → ∀ {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
    (∀ i, ψ i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E i) Φ i κ) →
    ∀ {x a c b : ℝ → ℝ → ℝ → (Fin 2 ⊕ (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))) × (Fin 2 ⊕ (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))) → Packet (Both Space3 Space3)},
      (∀ φ₁ φ₂, FieldPulses (ℓ₁.onTheWay γ₁ level₁ M₁ ω₁ (-t₁) 0) ((LightAtom.dipoleLasers γ₁ out₁ c₁ K.σ K.ρ₀ K.ρ₁).mirror ()) (ℓ₁.onTheWay γ₁ level₁ M₁ ω₁ K.σ (t + K.ρ₀)) ((LightAtom.dipoleLasers γ₁ out₁ c₁ K.σ K.ρ₀ K.ρ₁).split () φ₁)
        (ℓ₂.onTheWay γ₂ level₂ M₂ ω₂ (-t₁) 0) ((LightAtom.dipoleLasers γ₂ out₂ c₂ K.σ K.ρ₀ K.ρ₁).mirror ()) (ℓ₂.onTheWay γ₂ level₂ M₂ ω₂ K.σ (t + K.ρ₀)) ((LightAtom.dipoleLasers γ₂ out₂ c₂ K.σ K.ρ₀ K.ρ₁).split () φ₂) t (2 * t) t₁ K.σ K.ρ₀ K.ρ₁ (x φ₁ φ₂) (a φ₁ φ₂) (c φ₁ φ₂) (b φ₁ φ₂)) → (∀ φ₁ φ₂, x φ₁ φ₂ (-t₁) = extend ψ) →
    ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (b φ₁ φ₂ K.ρ₁ (rung₂ (i, j)))) a₀ a₁ b₀ b₁ -
      countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤ ε' + 32 * (ε * (2 + ε) * sizeOf₂ f ^ 2) / pairsIn S f := by
  let Ψ₁ := {i : FieldModes K₁ × Space3 × LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁) × ℝ // i.2.2.1.InField i.1 γ₁ i.2.1 ∧ i.2.2.1.mirror = F₁ ∧ i.2.2.1.split = F₁' ∧ i.1.Within i.2.1 q ∧ (i.2.2.1.whole level₁ i.1 i.2.2.2).Beams D₁ C₁ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ ∧
    ∃ a G, (i.2.2.1.wholeCounter γ₁ level₁ i.1 i.2.2.2 out₁).Fast D₁ a G}
  let Ψ₂ := {i : FieldModes K₂ × Space3 × LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂) × ℝ // i.2.2.1.InField i.1 γ₂ i.2.1 ∧ i.2.2.1.mirror = F₂ ∧ i.2.2.1.split = F₂' ∧ i.1.Within i.2.1 q ∧ (i.2.2.1.whole level₂ i.1 i.2.2.2).Beams D₂ C₂ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ ∧
    ∃ a G, (i.2.2.1.wholeCounter γ₂ level₂ i.1 i.2.2.2 out₂).Fast D₂ a G}
  obtain ⟨a₁, m₁', n₁', q₁, k₁⟩ := LightAtom.exists_cover_all l₁ out₁ (Ψ := Ψ₁) (M := fun i => i.1.1) (photon := fun i => i.1.2.1) (ℓ := fun i => i.1.2.2.1) (ω := fun i => i.1.2.2.2) (fun i => i.2.1) (fun i => i.2.2.1) (fun i => i.2.2.2.1) (fun i => i.2.2.2.2.1) (fun i => i.2.2.2.2.2.1) (fun i => i.2.2.2.2.2.2) K.σ K.ρ₀ K.ρ₁
  obtain ⟨a₂, m₂', n₂', q₂, k₂⟩ := LightAtom.exists_cover_all l₂ out₂ (Ψ := Ψ₂) (M := fun i => i.1.1) (photon := fun i => i.1.2.1) (ℓ := fun i => i.1.2.2.1) (ω := fun i => i.1.2.2.2) (fun i => i.2.1) (fun i => i.2.2.1) (fun i => i.2.2.2.1) (fun i => i.2.2.2.2.1) (fun i => i.2.2.2.2.2.1) (fun i => i.2.2.2.2.2.2) K.σ K.ρ₀ K.ρ₁
  obtain ⟨K', ⟨eσ, e₀, e₁', eτ⟩, o', b₁', b₂', ⟨y₁, y₂, y₃, y₄⟩, y₁', y₂', y₃', y₄'⟩ := exists_larger o b₁ b₂ a₁ m₁' n₁' q₁ a₂ m₂' n₂' q₂
  obtain ⟨C, C0, main⟩ := exists_shift_flight_time hR hD M hF2 hG (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁)) (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂)) hF o' B P₀ p p' T₁ T₂ b₁' b₂' mE mS hβ aE aS hf hP hε.le h0
  rw [eσ, e₀, e₁', eτ] at main
  refine ⟨C, C0, fun {ε'} hε' => ?_⟩
  obtain ⟨l, l0, main⟩ := main hε'
  obtain ⟨ω₁', f₁⟩ := LightAtom.exists_frequency_shift_all (A := B.flying₁ M P₀ p p' T₁) (r := r₁) (x := x₁) (γ := γ₁) F₁.D q hD₁ level₁ out₁ l0
  obtain ⟨ω₂', f₂⟩ := LightAtom.exists_frequency_shift_all (A := B.flying₂ M P₀ p p' T₂) (r := r₂) (x := x₂) (γ := γ₂) F₂.D q hD₂ level₂ out₂ l0
  refine ⟨max ω₁' ω₂', fun {t t₁} hτ ht t0 t1 th ω₁ h₁ ω₂ h₂ {M₁ M₂ photon₁ photon₂ ℓ₁ ℓ₂} e₁ e₂ i₁ i₁' i₂ i₂' v₁ v₂ c₁ c₂ {z₁ u₁ z₂ u₂} g₁ g₂ off => ?_⟩
  have long : K.σ ≤ t + K.ρ₀ := by linarith [o.σ_le, o.ρ₀_nonneg]
  obtain ⟨s₁, q₁', w₁'⟩ := f₁ e₁ (by rw [i₁]) v₁ ω₁ ((le_max_left _ _).trans h₁)
  obtain ⟨s₂, q₂', w₂'⟩ := f₂ e₂ (by rw [i₂]) v₂ ω₂ ((le_max_right _ _).trans h₂)
  intro Φ hΦ ψ start x a c b fly begins
  exact main hτ ht t0 t1 th (k₁ ⟨⟨M₁, photon₁, ℓ₁, ω₁⟩, e₁, i₁, i₁', v₁, c₁, g₁.fast⟩ K' y₁ y₂ y₃ y₄ b₁'.c_le) (k₂ ⟨⟨M₂, photon₂, ℓ₂, ω₂⟩, e₂, i₂, i₂', v₂, c₂, g₂.fast⟩ K' y₁' y₂' y₃' y₄' b₂'.c_le) (add_nonneg g₁.z_nonneg g₂.z_nonneg) (add_nonneg g₁.u_nonneg g₂.u_nonneg) off g₁.ideal g₂.ideal window
    (LightAtom.onTheWay_wayLasers out₁ _ _) (LightAtom.onTheWay_wayLasers out₂ _ _) (LightAtom.onTheWay_wayLasers out₁ _ _) (LightAtom.onTheWay_wayLasers out₂ _ _) q₁' q₂' (w₁' _ _ (neg_nonpos.2 t0)) (w₂' _ _ (neg_nonpos.2 t0)) (w₁' _ _ long) (w₂' _ _ long) hΦ start fly begins

end LongTail

/-! ## C. Photons with the frequency `ω = c k` -/

/-- **One speed of light for every flight time.** Two atoms collide, fly through their mirror pulses and their splitting pulses, and feel the quantum field all the time, on both flights and during the pulses. All photons have the frequency `ω = c k`. The first part is that of `exists_light_beams`. `k₁` and `k₂` are the momenta of a photon at the
resonance of the two atoms, and `D₁` and `D₂` the detunings of their first beams. `C` depends neither on the speed of light nor on the modes. **For each `ε'` there is one `c₀`, and for all light that is faster and for every flight of at least the time `(C (1 + 1/ε'))²`, `S` is within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model.** The field starts
to act at the time `t₁` before the mirror pulses, at most `h` after the collision, on a pair without photons. `h` is any number that is fixed before `C` and `c₀`. Such beams and modes exist for each `c` above `c₀`, with any couplings and any directions of the modes. -/
theorem exists_speed_all_flights {ε : ℝ} (hε : 0 < ε) : ∃ θ₀ > (0 : ℝ), ∀ (M : TwoMasses) (P₀ : Space3) {p p' : Space3} {w : ℝ}, p ≠ p' → 0 < w → w ≤ θ₀ * ‖p' - p‖ →
    ∃ E : PulseErrors, E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧ E.mismatch ^ 2 ≤ ε ∧
      ∀ {r₀ : ℝ}, 0 < r₀ → ∀ {η : ℝ}, 2 * (w + η) ≤ ‖p' - p‖ → ∀ {k₁ k₂ q : ℝ}, ‖p' - p‖ < 2 * k₁ → ‖p' - p‖ < 2 * k₂ → 0 ≤ q → ∀ (red₁ red₂ : Bool), ∃ B : BraggBeams, (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
        ∀ {T₁ T₂ σ ρ₀ ρ' : ℝ}, 0 ≤ ρ₀ → B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∃ D₁ D₂ w₁ V₁ Y w₂ V₂ : ℝ, (D₁ < 0 ↔ red₁ = true) ∧ (D₂ < 0 ↔ red₂ = true) ∧
        ∀ {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ J₁ J₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype X₁] [Fintype X₂] [Fintype Γ₁] [Fintype Γ₂] [Fintype K₁] [Fintype K₂] [Fintype J₁] [Fintype J₂] [DecidableEq K₁] [DecidableEq K₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} (N₁ N₂ : ℕ)
          [DecidableEq (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))] [DecidableEq (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))] (level₁ : J₁ → Level K₁ N₁) (level₂ : J₂ → Level K₂ N₂) (out₁ : ∀ f, (level₁ f).block ≠ 0) (out₂ : ∀ f, (level₂ f).block ≠ 0),
          Rungs r₁ (fun b => some (x₁ b)) → Rungs r₂ (fun b => some (x₂ b)) → Function.Injective γ₁ → Function.Injective γ₂ → Function.Injective level₁ → Function.Injective level₂ →
              ∀ {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : LongTail.IsFinal hR hD M F G) {κ₁ κ₂ A : ℝ}, SmoothBeam κ₁ κ₂ A F →
              ∀ {E' : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E' i)), (∀ i, bothIn (E' i) ⊆ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) → ∀ {S : Set (Both Space3 Space3)}, MeasurableSet S → ∀ {β : ℝ}, 0 ≤ β → (∀ i, EdgeArea (bothIn (E' i)) β) → EdgeArea S β →
              ∀ {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, f = (fun i => (LongTail.memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) → 0 < pairsIn S f → ∀ {h : ℝ}, 0 ≤ h →
              ∃ C, 0 ≤ C ∧ ∀ {ε' : ℝ}, 0 < ε' → ∃ c₀ > (0 : ℝ), ∀ c ≥ c₀,
              (∀ (g : K₁ → ℂ) (offset : K₁ → ℝ) (n : K₁ → Space3), (∀ k, |offset k| ≤ q) → (∀ k, ‖n k‖ = 1) → ∃ (M₁ : FieldModes K₁) (photon₁ : Space3), (B.flying₁ M P₀ p p' T₁).Dispersion M₁ photon₁ (c / M.ħ) k₁ D₁ ∧ M₁.g = g ∧ M₁.offset = offset ∧ ∀ k, ∃ r : ℝ, 0 ≤ r ∧ M₁.momentum k = r • n k) ∧
              (∀ (g : K₂ → ℂ) (offset : K₂ → ℝ) (n : K₂ → Space3), (∀ k, |offset k| ≤ q) → (∀ k, ‖n k‖ = 1) → ∃ (M₂ : FieldModes K₂) (photon₂ : Space3), (B.flying₂ M P₀ p p' T₂).Dispersion M₂ photon₂ (c / M.ħ) k₂ D₂ ∧ M₂.g = g ∧ M₂.offset = offset ∧ ∀ k, ∃ r : ℝ, 0 ≤ r ∧ M₂.momentum k = r • n k) ∧
              ∀ {M₁ : FieldModes K₁} {M₂ : FieldModes K₂} {photon₁ photon₂ : Space3},
              (B.flying₁ M P₀ p p' T₁).Dispersion M₁ photon₁ (c / M.ħ) k₁ D₁ → (B.flying₂ M P₀ p p' T₂).Dispersion M₂ photon₂ (c / M.ħ) k₂ D₂ → (∀ k, |M₁.offset k| ≤ q) → (∀ k, |M₂.offset k| ≤ q) → M₁.rate ≤ q → M₂.rate ≤ q →
              ∃ (ℓ₁ : LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁)) (ℓ₂ : LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂)), ℓ₁.InField M₁ γ₁ photon₁ ∧ ℓ₂.InField M₂ γ₂ photon₂ ∧ ℓ₁.mirror.D = D₁ ∧ ℓ₂.mirror.D = D₂ ∧
              ∃ (c₁ : (ℓ₁.whole level₁ M₁ (c / M.ħ * k₁ + D₁)).Beams ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₁ 0 V₁ q Y 1 1)
                (c₂ : (ℓ₂.whole level₂ M₂ (c / M.ħ * k₂ + D₂)).Beams ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₂ 0 V₂ q Y 1 1),
              ∀ {t t₁ : ℝ}, max σ ρ' ≤ t → (C * (1 + 1 / ε')) ^ 2 ≤ t → 0 ≤ t₁ → t₁ ≤ t → t - t₁ ≤ h →
              ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => LongTail.flight hR hD M.c_pos t (F P)) Φ → ∀ {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
              (∀ i, ψ i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E' i) Φ i κ) →
              ∀ {x a e b : ℝ → ℝ → ℝ → (Fin 2 ⊕ (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))) × (Fin 2 ⊕ (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))) → Packet (Both Space3 Space3)},
                (∀ φ₁ φ₂, FieldPulses (ℓ₁.onTheWay γ₁ level₁ M₁ (c / M.ħ * k₁ + D₁) (-t₁) 0) ((LightAtom.dipoleLasers γ₁ out₁ c₁ σ ρ₀ ρ').mirror ()) (ℓ₁.onTheWay γ₁ level₁ M₁ (c / M.ħ * k₁ + D₁) σ (t + ρ₀)) ((LightAtom.dipoleLasers γ₁ out₁ c₁ σ ρ₀ ρ').split () φ₁)
                  (ℓ₂.onTheWay γ₂ level₂ M₂ (c / M.ħ * k₂ + D₂) (-t₁) 0) ((LightAtom.dipoleLasers γ₂ out₂ c₂ σ ρ₀ ρ').mirror ()) (ℓ₂.onTheWay γ₂ level₂ M₂ (c / M.ħ * k₂ + D₂) σ (t + ρ₀)) ((LightAtom.dipoleLasers γ₂ out₂ c₂ σ ρ₀ ρ').split () φ₂) t (2 * t) t₁ σ ρ₀ ρ' (x φ₁ φ₂) (a φ₁ φ₂) (e φ₁ φ₂) (b φ₁ φ₂)) → (∀ φ₁ φ₂, x φ₁ φ₂ (-t₁) = extend ψ) →
              ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (b φ₁ φ₂ ρ' (rung₂ (i, j)))) a₀ a₁ b₀ b₁ -
                countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤ ε' + 32 * (ε * (2 + ε) * sizeOf₂ f ^ 2) / pairsIn S f := by
  classical
  obtain ⟨θ₀, hθ, h⟩ := exists_light_beams_all (ε := ε / 4) (by positivity)
  refine ⟨θ₀, hθ, fun M P₀ p p' w hp hw hwq => ?_⟩
  obtain ⟨E, cost, mis, h⟩ := h M P₀ hp hw hwq
  refine ⟨E, by linarith, by linarith, fun {r₀} hr₀ {η} hη {k₁ k₂ q} kick₁ kick₂ q0 red₁ red₂ => ?_⟩
  have k0₁ : 0 < k₁ := by linarith [norm_nonneg (p' - p)]
  have k0₂ : 0 < k₂ := by linarith [norm_nonneg (p' - p)]
  obtain ⟨B, gB, -, fits, h⟩ := h hr₀ η (q := max k₁ k₂ + 1) (β₁ := q) (β₂ := q) (by positivity) q0 q0 red₁ red₂
  refine ⟨B, fits, fun {T₁ T₂ σ ρ₀ ρ'} r0 g₁ g₂ j₁ j₂ g₃ g₄ => ?_⟩
  obtain ⟨F₁, F₂, w₁, V₁, Y, w₂, V₂, d₁, d₂, h⟩ := h T₁ T₂
  refine ⟨F₁.D, F₂.D, w₁, V₁, Y, w₂, V₂, d₁, d₂, ?_⟩
  intro ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ J₁ J₂ _ _ _ _ _ _ _ _ _ _ _ _ r₁ r₂ x₁ x₂ γ₁ γ₂ N₁ N₂ _ _ level₁ level₂ out₁ out₂ R₁ R₂ inj₁ inj₂ il₁ il₂ L D R hR hD F hF2 G hG κ₁ κ₂ A hF E' mE sub S mS β hβ aE aS f hf hP τ τ0
  obtain ⟨m, n, ⟨l₁, l₂⟩, -⟩ := gB.waves T₁ T₂
  obtain ⟨K, ⟨rfl, rfl, rfl, eτ⟩, o, n₁, n₂⟩ := gB.exists_flightNumbers hp r0 g₁ g₂ j₁ j₂ g₃ g₄
  rw [← eτ]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max k₁ k₂ + 1 + q := ⟨_, rfl⟩
  have ball₁ : ∀ κ ∈ (fun κ : Both Space3 Space3 => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)), ‖κ‖ ≤ ‖P₀‖ + w + |η| := by rintro _ ⟨κ, hκ, rfl⟩; exact (M.norm_selected_le hκ).1
  have ball₂ : ∀ κ ∈ (fun κ : Both Space3 Space3 => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)), ‖κ‖ ≤ ‖P₀‖ + w + |η| := by rintro _ ⟨κ, hκ, rfl⟩; exact (M.norm_selected_le hκ).2
  obtain ⟨C, C0, main⟩ := LongTail.exists_field_flight_all hR hD M hF2 hG (r₁ := r₁) (r₂ := r₂) (x₁ := x₁) (x₂ := x₂) (γ₁ := γ₁) (γ₂ := γ₂) hF o B P₀ p p' T₁ T₂ n₁ n₂ mE mS hβ aE aS hf hP l₁ l₂ out₁ out₂ ball₁ ball₂ (fun i κ hκ => ⟨⟨κ, sub i hκ, rfl⟩, κ, sub i hκ, rfl⟩) F₁ F₁ F₂ F₂ Q 1 1 w₁ 0 V₁ q Y 1 1 w₂ 0 V₂ q Y 1 1 hε τ0
  obtain ⟨o₁, a₁⟩ := LightAtom.exists_frequency_all (A := B.flying₁ M P₀ p p' T₁) (r := r₁) (x := x₁) (γ := γ₁) (level := level₁) (B := 1) (w := w₁) (w' := 0) (V := V₁) (β := q) (Y := Y) (gM := 1) (gS := 1) (z := ε / 16) F₁ F₁ Q ball₁ inj₁ il₁ out₁ (by positivity)
  obtain ⟨o₂, a₂⟩ := LightAtom.exists_frequency_all (A := B.flying₂ M P₀ p p' T₂) (r := r₂) (x := x₂) (γ := γ₂) (level := level₂) (B := 1) (w := w₂) (w' := 0) (V := V₂) (β := q) (Y := Y) (gM := 1) (gS := 1) (z := ε / 16) F₂ F₂ Q ball₂ inj₂ il₂ out₂ (by positivity)
  obtain ⟨u₁, b₁⟩ := LightAtom.exists_frequency_dipole_all (A := B.flying₁ M P₀ p p' T₁) (r := r₁) (x := x₁) (γ := γ₁) (B := 1) (w := w₁) (w' := 0) (V := V₁) (β := q) (Y := Y) (gM := 1) (gS := 1) (z := ε / 16) F₁ F₁ Q ball₁ level₁ out₁ (by positivity) K.σ K.ρ₀ K.ρ₁
  obtain ⟨u₂, b₂⟩ := LightAtom.exists_frequency_dipole_all (A := B.flying₂ M P₀ p p' T₂) (r := r₂) (x := x₂) (γ := γ₂) (B := 1) (w := w₂) (w' := 0) (V := V₂) (β := q) (Y := Y) (gM := 1) (gS := 1) (z := ε / 16) F₂ F₂ Q ball₂ level₂ out₂ (by positivity) K.σ K.ρ₀ K.ρ₁
  refine ⟨C, C0, fun {ε'} hε' => ?_⟩
  obtain ⟨ω', main⟩ := main hε'
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = max ω' (max (max o₁ o₂) (max u₁ u₂)) := ⟨_, rfl⟩
  have Ω0 : ω' ≤ Ω := by rw [hΩ]; exact le_max_left _ _
  have Ω1 : o₁ ≤ Ω := by rw [hΩ]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have Ω2 : o₂ ≤ Ω := by rw [hΩ]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have Ω3 : u₁ ≤ Ω := by rw [hΩ]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have Ω4 : u₂ ≤ Ω := by rw [hΩ]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨v₀, v0, vD₁, vD₂, vq, big₁, big₂⟩ := exists_fast Ω F₁.D F₂.D q k0₁ k0₂
  obtain ⟨v₁, v1, lit₁⟩ := (B.flying₁ M P₀ p p' T₁).exists_dispersion F₁.D q hp kick₁
  obtain ⟨v₂, v2, lit₂⟩ := (B.flying₂ M P₀ p p' T₂).exists_dispersion (k₀ := k₂) F₂.D q (fun h => hp (neg_injective h)) (by
    change ‖-p' - -p‖ < _; rwa [neg_sub_neg, norm_sub_rev])
  refine ⟨M.ħ * max v₀ (max v₁ v₂), mul_pos M.ħ_pos (lt_max_of_lt_left v0), fun c hc => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v = c / M.ħ := ⟨_, rfl⟩
  have big : max v₀ (max v₁ v₂) ≤ v := by rw [hv, le_div_iff₀ M.ħ_pos, mul_comm]; exact hc
  have vv := (le_max_left _ _).trans big
  rw [← hv]
  refine ⟨lit₁ v (((le_max_left _ _).trans (le_max_right _ _)).trans big), lit₂ v (((le_max_right _ _).trans (le_max_right _ _)).trans big), fun {M₁ M₂ photon₁ photon₂} s₁ s₂ of₁ of₂ hr₁ hr₂ => ?_⟩
  obtain ⟨m₁, i₁⟩ := s₁.within k0₁.le (v0.trans_le vv) (vD₁.trans vv) (vq.trans vv) q0 of₁ hr₁
  obtain ⟨m₂, i₂⟩ := s₂.within k0₂.le (v0.trans_le vv) (vD₂.trans vv) (vq.trans vv) q0 of₂ hr₂
  have i₁ : M₁.Within photon₁ Q := i₁.mono (by rw [hQ]; linarith [le_max_left k₁ k₂])
  have i₂ : M₂.Within photon₂ Q := i₂.mono (by rw [hQ]; linarith [le_max_right k₁ k₂])
  obtain ⟨ℓ₁, ℓ₂, e₁, e₂, f₁, f₂, c₁, c₂, off⟩ := h N₁ N₂ M₁ M₂ (m₁.trans (by linarith [le_max_left k₁ k₂])) (m₂.trans (by linarith [le_max_right k₁ k₂])) hr₁ hr₂ R₁ R₂ inj₁ inj₂
  refine ⟨ℓ₁, ℓ₂, e₁, e₂, by rw [f₁.1], by rw [f₂.1], c₁.whole level₁ _, c₂.whole level₂ _, ?_⟩
  have big₁ := big₁ v vv
  have big₂ := big₂ v vv
  obtain ⟨y₁, G₁, r₁, t₁⟩ := a₁ e₁ f₁.1 f₁.2 i₁ c₁ _ (Ω1.trans big₁)
  obtain ⟨y₂, G₂, r₂, t₂⟩ := a₂ e₂ f₂.1 f₂.2 i₂ c₂ _ (Ω2.trans big₂)
  obtain ⟨y₁', v₁, G₁', S₁, t₁'⟩ := b₁ e₁ f₁.1 f₁.2 i₁ c₁ _ (Ω3.trans big₁)
  obtain ⟨y₂', v₂, G₂', S₂, t₂'⟩ := b₂ e₂ f₂.1 f₂.2 i₂ c₂ _ (Ω4.trans big₂)
  obtain ⟨h₁, h₂⟩ := careful_of_beams hp hη (c₁.whole level₁ (v * k₁ + F₁.D)) (c₂.whole level₂ (v * k₂ + F₂.D))
  obtain ⟨z₁, z₁', q₁, good₁⟩ := LightAtom.exists_good h₁ r₁ S₁ n₁.mirror_end n₁.split_start n₁.split_end
  obtain ⟨z₂, z₂', q₂, good₂⟩ := LightAtom.exists_good h₂ r₂ S₂ n₂.mirror_end n₂.split_start n₂.split_end
  unfold LightAtom.Counter.wholeOff at q₁ q₂
  have total : 2 * (z₁ + z₂) + 4 * (z₁' + z₂') ≤ ε := by linarith
  intro t t₁ hτ ht t0 t1 th Φ hΦ ψ start x a e b fly begins
  exact main hτ ht t0 t1 th _ (Ω0.trans big₁) _ (Ω0.trans big₂) e₁ e₂ f₁.1 f₁.2 f₂.1 f₂.2 i₁ i₂ _ _ good₁ good₂ total hΦ start fly begins

end PhyslibColdAtoms.Scattering
