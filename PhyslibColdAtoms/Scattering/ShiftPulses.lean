/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ShiftFlight

/-!
# Both pulses for a pair that feels the field at all times

## Overview

The pair flies to the mirror pulses, through them, on to the splitting pulses and through those, and couples to the quantum field all the time. In `FieldFlight` the couplings on the way begin with the mirror pulses. Here they also act on the first flight, for the time `t₁` before the mirror pulses. So each path of the pair gets a phase on both flights.

## Key results

* `FieldPulses` : a pair with couplings on both flights. `exists_fieldPulses` : **every start has such a motion.**
* `field_first_le` : the first flight and the mirror pulses. `field_between_le` : the second flight.
* `field_flight_le` : **both pulses.** The pair ends near the sum over its paths, and each path `c` has the phase `t₁ P(c.1) + Δ P(c.2)` of the shifts `P`, for the times `t₁` and `Δ` of its two flights. The part of the error that doesn't fall with `t` is `(2z + 4w + 12l) ‖f‖`, where `z` and `w` are how far the pulses are off and `l` bounds the
shifts.

## Hypotheses

Those of `NearFlight` for the pulses and of `ShiftFlight` for the two flights. At the time `-t₁` the pair has no photons. There is no force between the atoms on either flight.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. Phases of a wave and of its parts -/

section Phases

variable {S ι β : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {T : ℝ} {P : ι → S → ℝ}

/-- The phases of the shifts and those of the free flight, in any order. -/
lemma withPhases_flight (mP : ∀ i, Measurable (P i)) {θ : ι → S → ℝ} (mθ : ∀ i, Measurable (θ i)) (x : ι → Packet S) :
    withPhases T P (fun i => mult (fun κ => ph (-θ i κ)) (x i)) = fun i => mult (fun κ => ph (-θ i κ)) (withPhases T P x i) := by
  funext i
  exact (mult_ph_comm (θ := fun κ => T * P i κ) ((mP i).const_mul T) (tame_ph_neg (mθ i)) (x i))

/-- The phases of a sum of parts that are each in one state. -/
lemma withPhases_branchSum [Fintype β] [DecidableEq ι] (mP : ∀ i, Measurable (P i)) {θ : β → S → ℝ} (mθ : ∀ b, Measurable (θ b)) (i : β → ι) (g : β → Packet S) :
    withPhases T P (branchSum θ fun b => Pi.single (i b) (g b)) = branchSum θ fun b => Pi.single (i b) (mult (fun κ => ph (-(T * P (i b) κ))) (g b)) := by
  funext j
  rw [withPhases, branchSum, map_sum, branchSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mult_ph_comm (θ := fun κ => T * P j κ) ((mP j).const_mul T) (tame_ph_neg (mθ b))]
  congr 1
  by_cases h : j = i b
  · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- Two phases on a path, one before each pulse, are one phase at its end. -/
lemma mult_phases {v w : S → ℂ} (hv : Tame v) (hw : Tame w) {α γ : S → ℝ} (mα : Measurable α) (mγ : Measurable γ) (f : Packet S) :
    mult v (mult (fun κ => ph (-γ κ)) (mult w (mult (fun κ => ph (-α κ)) f))) = mult (fun κ => ph (-(α κ + γ κ))) (mult v (mult w f)) := by
  have p1 := tame_ph_neg mα
  have p2 := tame_ph_neg mγ
  have p3 : Tame fun κ => ph (-(α κ + γ κ)) := tame_ph_neg (mα.add mγ)
  rw [mult_mult hw p1, mult_mult p2 (hw.mul p1), mult_mult hv (p2.mul (hw.mul p1)), mult_mult hv hw, mult_mult p3 (hv.mul hw)]
  congr 2
  funext κ
  rw [neg_add, ph_add]
  ring

end Phases

/-! ## B. A pair that feels the field at all times -/

section Pair

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]
  [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- **A pair with couplings on both of its flights**: on the first flight (`e`), for the time `t₁` before the mirror pulses, and then as in `WayPulses`. `E₁` and `E₂` are the couplings on the first flight, and `F₁` and `F₂` those on the second. -/
structure FieldPulses (E₁ M₁ F₁ N₁ : Lasers ι₁ S₁) (E₂ M₂ F₂ N₂ : Lasers ι₂ S₂) (t t' t₁ σ ρ₀ ρ₁ : ℝ) (e a c b : ℝ → ι₁ × ι₂ → Packet (Both S₁ S₂)) : Prop where
  first : (pairLasers E₁ E₂).Moves t (-t₁) 0 e
  arrive : a 0 = e 0
  pulses : WayPulses M₁ F₁ N₁ M₂ F₂ N₂ t t' σ ρ₀ ρ₁ a c b

/-- **Every start has such a flight.** -/
theorem exists_fieldPulses {E₁ M₁ F₁ N₁ : Lasers ι₁ S₁} {E₂ M₂ F₂ N₂ : Lasers ι₂ S₂} {A₀ B₀ A B A' B' A'' B'' : ℝ} (e : (pairLasers E₁ E₂).Sound A₀ B₀) (m : (pairLasers M₁ M₂).Sound A B) (f : (pairLasers F₁ F₂).Sound A' B') (n : (pairLasers N₁ N₂).Sound A'' B'')
    {t t' t₁ σ ρ₀ ρ' : ℝ} (h₁ : 0 ≤ t₁) (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (ht : σ ≤ t + ρ₀) (x : ι₁ × ι₂ → Packet (Both S₁ S₂)) : ∃ y a c b, FieldPulses E₁ M₁ F₁ N₁ E₂ M₂ F₂ N₂ t t' t₁ σ ρ₀ ρ' y a c b ∧ y (-t₁) = x := by
  obtain ⟨y, hy, y0⟩ := Lasers.solvable e.regular e.switched t (neg_nonpos.2 h₁) x
  obtain ⟨a, c, b, h, a0⟩ := exists_wayPulses (t' := t') m f n hσ hρ ht (y 0)
  exact ⟨y, a, c, b, ⟨hy, a0, h⟩, y0⟩

end Pair

section Whole

variable {A₁ A₂ : FlyingAtom} {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {B₁ B₂ : ℝ} {k₁ : AtomLasers A₁ ρ₁ Unit B₁} {k₂ : AtomLasers A₂ ρ₂ Unit B₂} {K : FlightNumbers}

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- The two states fly freely between the pulses, also among more states. -/
lemma extend_flies {M₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {M₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} {t : ℝ} (e₁ : ∀ a, M₁.energy (.inl a) = A₁.energy a) (e₂ : ∀ a, M₂.energy (.inl a) = A₂.energy a) {x y : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : ∀ i, y i = mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (x i)) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : extend y j = mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy j κ))) (extend x j) := by
  have en : ∀ c, (pairLasers M₁ M₂).energy (rung₂ c) = (pairMirror A₁ A₂).energy c := fun c => by
    funext κ; simp only [pairLasers, pairMirror, rung₂, e₁, e₂]; rfl
  rcases extend_cases y j with ⟨c, rfl, e⟩ | ⟨hj, e⟩
  · rw [e, h, en]; rfl
  · rw [e]
    rcases extend_cases x j with ⟨c, hc, -⟩ | ⟨-, e'⟩
    · exact absurd hc (hj c)
    · rw [e', map_zero]

/-- The free phase of the flight does the same to both states. -/
lemma after_flies {M₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {M₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} (cE : ∀ n, Measurable ((pairLasers M₁ M₂).energy n)) {t : ℝ} (u₁ : ∀ a, M₁.energy (.inl a) = A₁.energy a) (u₂ : ∀ a, M₂.energy (.inl a) = A₂.energy a)
    {x y : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : ∀ i, y i = mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (x i)) {c b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    (hb : ∀ n, b n = mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy n κ))) (c n)) (γ : ℂ) : sizeOf₂ (b - γ • extend y) = sizeOf₂ (c - γ • extend x) := by
  have e0 : b - γ • extend y = fun j => mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy j κ))) ((c - γ • extend x : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) j) := by
    funext j
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hb, extend_flies u₁ u₂ h, map_sub, map_smul]
  rw [e0]
  exact sizeOf₂_phase (θ := fun j κ => -(t * (pairLasers M₁ M₂).energy j κ)) (fun j => ((cE j).const_mul t).neg) _

/-- **A wave with the phases of a small shift** is as good as before, but for the slope of the phases. -/
lemma FlightNumbers.Wave.withPhases {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) {t T lam e l : ℝ} (ht : 0 < t) (T0 : 0 ≤ T) (l0 : 0 ≤ l) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : K.Wave A₁ A₂ D t lam e f)
    {P : Fin 2 × Fin 2 → Both Space3 Space3 → ℝ} (mP : ∀ i, Measurable (P i)) (slope : ∀ i κ κ', |P i κ - P i κ'| ≤ 2 * l * ‖κ - κ'‖) : K.Wave A₁ A₂ D t (lam + T * (2 * l) * K.N / t) e (withPhases T P f) where
  size i := by rw [norm_withPhases mP]; exact hf.size i
  steady i := by
    refine ((hf.steady i).phase (θ := fun κ => T * P i κ) (ℓ := T * (2 * l)) ht (by positivity) ((mP i).const_mul T) fun κ κ' => ?_).mono ?_
    · rw [← mul_sub, abs_mul, abs_of_nonneg T0, mul_assoc]; exact mul_le_mul_of_nonneg_left (slope i κ κ') T0
    · have := hf.size i; gcongr
  spread i k := (hf.spread i k).mult (tame_ph_neg ((mP i).const_mul T)).meas fun κ => (norm_ph _).le
  edge i := (hf.edge i).mono mD (by
    filter_upwards [coeFn_mult (tame_ph_neg ((mP i).const_mul T)) (f i)] with κ h
    rw [Scattering.withPhases, h, norm_mul, norm_ph, one_mul])

/-- The beams of an atom with finite numbers are bounded. -/
lemma FlightNumbers.Bound.beams (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (κ : Space3) : A₁.mirrorBeam.strength κ ≤ K.m ∧ A₁.splitBeam.strength κ ≤ K.m ∧ A₂.mirrorBeam.strength κ ≤ K.m ∧ A₂.splitBeam.strength κ ≤ K.m := by
  have one : ∀ {A : FlyingAtom} {g : Space3 → ℝ}, WaveSum (fun v => (g ((2 * A.c)⁻¹ • v) : ℂ)) K.m K.n → ∀ κ, g κ ≤ K.m := fun {A g} h κ => by
    have k := h.bounds.1 ((2 * A.c) • κ)
    rw [inv_smul_smul₀ (by have := A.c_pos; positivity), Complex.norm_real] at k
    exact (le_abs_self _).trans k
  exact ⟨one b₁.mirror_waves κ, one b₁.split_waves κ, one b₂.mirror_waves κ, one b₂.split_waves κ⟩

/-- What one pulse costs a pair with `J` states, apart from its strength and duration. -/
noncomputable def FlightNumbers.pulseRate (K : FlightNumbers) (ℓ T lam : ℝ) : ℝ := placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ ℓ T lam

/-- The first flight. The pair has no photons at its start. -/
lemma first_flight_le {t t₁ l : ℝ} (mE : ∀ i, Measurable fun κ => t * (pairMirror A₁ A₂).energy i κ) {E₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {E₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} (u₁ : WayLasers E₁) (u₂ : WayLasers E₂) (t0 : 0 ≤ t₁) {D₁ D₂ : Set Space3}
    {s₁ s₂ : Fin 2 → Space3 → ℝ} (q₁ : SmallShift s₁ l) (q₂ : SmallShift s₂ l) (r₁ : ShiftedWay E₁ D₁ (-t₁) 0 s₁ l) (r₂ : ShiftedWay E₂ D₂ (-t₁) 0 s₂ l)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (off : ∀ i, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → f i κ = 0) {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    {y a : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hy : (pairLasers E₁ E₂).Moves t (-t₁) 0 y) (ya : a 0 = y 0) (y0 : y (-t₁) = extend ψ) :
    sizeOf₂ (a 0 - extend (withPhases t₁ (pairShift s₁ s₂) ψ)) ≤ 2 * sizeOf₂ (ψ - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) + (l + l) * ∑ i, ‖f i‖ := by
  have l0 := q₁.nonneg
  obtain ⟨M, B, O₁⟩ := u₁.one
  obtain ⟨M', B', O₂⟩ := u₂.one
  have off' : ∀ i, ∀ᵐ κ : Both Space3 Space3, κ ∉ {κ : Both Space3 Space3 | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂} → mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i) κ = 0 := fun i => by
    filter_upwards [off i, coeFn_mult (tame_ph_neg (mE i)) (f i)] with κ k1 k2 hκ
    rw [k2, k1 hκ, mul_zero]
  have way := way_shift_le (sound_pair O₁ O₂) u₁.same u₂.same O₂.hermitian O₁.diag O₂.diag (neg_nonpos.2 t0) (q₁.pair_measurable q₂) (by linarith) r₁ r₂ hy ψ off' (γ₀ := 1) norm_one
  have n1 : ∀ i, ‖mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)‖ = ‖f i‖ := fun i => norm_mult_ph (θ := fun κ => -(t * (pairMirror A₁ A₂).energy i κ)) (mE i).neg _
  rw [y0, one_smul, one_smul, sub_self, show (0 : ℝ) - -t₁ = t₁ by ring, Finset.sum_congr rfl fun i _ => n1 i, ← ya] at way
  have z00 : sizeOf₂ (0 : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) = 0 := by simp [sizeOf₂]
  rw [z00, zero_add] at way
  exact way

/-- **The first flight and the mirror pulses.** The pair starts as `ψ`, which is within `d` of its final momenta `f`. -/
theorem field_first_le (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) {D₁ D₂ : Set Space3} {z₁ z₂ l : ℝ} (z0 : 0 ≤ z₁ + z₂) {γ₁ γ₂ : ℂ} (g₁ : ‖γ₁‖ = 1) (g₂ : ‖γ₂‖ = 1)
    (m₁ : ∀ a, NearIdeal (k₁.mirror ()) (A₁.mirrorTurn a) (A₁.velocity a) 0 K.σ D₁ a γ₁ z₁) (m₂ : ∀ a, NearIdeal (k₂.mirror ()) (A₂.mirrorTurn a) (A₂.velocity a) 0 K.σ D₂ a γ₂ z₂)
    {E₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {E₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} (u₁ : WayLasers E₁) (u₂ : WayLasers E₂) {t t₁ lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : K.τ ≤ t) (t0 : 0 ≤ t₁)
    {s₁ s₂ : Fin 2 → Space3 → ℝ} (q₁ : SmallShift s₁ l) (q₂ : SmallShift s₂ l) (r₁ : ShiftedWay E₁ D₁ (-t₁) 0 s₁ l) (r₂ : ShiftedWay E₂ D₂ (-t₁) 0 s₂ l)
    {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : K.Wave A₁ A₂ D t lam e f) (off : ∀ i, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → f i κ = 0)
    {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (start : sizeOf₂ (ψ - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d)
    {y a : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hy : (pairLasers E₁ E₂).Moves t (-t₁) 0 y) (ha : (pairLasers (k₁.mirror ()) (k₂.mirror ())).Moves t 0 K.σ a) (ya : a 0 = y 0) (y0 : y (-t₁) = extend ψ) :
    ∃ a₂ b₂' : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3), PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂' ∧ a₂ 0 = withPhases t₁ (pairShift s₁ s₂) ψ ∧ (∀ c, Sloped (pairMirrorTurn A₁ A₂ c) 0 K.σ K.mirrorAll) ∧
      sizeOf₂ (b₂' K.ρ₀ - branchSum (fun (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) κ => t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)) fun c => Pi.single c.2 (mult (fun κ => pairMirrorTurn A₁ A₂ c.1 K.σ κ c.2 c.1) (withPhases t₁ (pairShift s₁ s₂) f c.1))) ≤
        d + K.σ * (16 * K.a * K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t)) ∧
      sizeOf₂ (a K.σ - (γ₁ * γ₂) • extend (a₂ K.σ)) ≤ (z₁ + z₂ + 2 * l) * ∑ b, ‖f b‖ + (4 * d + K.σ * ((√(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) * (8 * K.a * K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t)))) := by
  obtain ⟨⟨a0, m0, n0, r0, σ0, st, sl⟩, ⟨P, hP⟩, ⟨M₁, p₁, -⟩, ⟨M₂, p₂, -⟩⟩ := And.intro (FlightNumbers.Bound.signs b₁ o) (And.intro (⟨_, rfl⟩ : ∃ P, P = pairShift s₁ s₂) (And.intro (k₁.one () φ₁) (k₂.one () φ₂)))
  have mP : ∀ i, Measurable (P i) := fun i => by rw [hP]; exact q₁.pair_measurable q₂ i
  have l0 := q₁.nonneg
  have mE : ∀ i, Measurable fun κ => t * (pairMirror A₁ A₂).energy i κ := fun i =>
    ((pairLasers_regular a0 (FlyingAtom.regular b₁ φ₁).1 (FlyingAtom.regular b₂ φ₂).1).energy i).measurable.const_mul t
  have S1 := sound_pair p₁ p₂
  have way := first_flight_le mE u₁ u₂ t0 q₁ q₂ r₁ r₂ off hy ya y0
  -- the mirror pulses
  obtain ⟨a₂, b₂', fly, first⟩ := exists_pairFlight A₁ A₂ (FlightNumbers.Bound.beams b₁ b₂) t σ0 o.ρ_le φ₁ φ₂ (withPhases t₁ P ψ)
  obtain ⟨a', ma', a0'⟩ := Lasers.solvable S1.regular S1.switched t σ0 (extend (a₂ 0))
  have W := hf.withPhases (T := t₁) mD ht t0 l0 mP (by rw [hP]; exact q₁.pair_slope q₂)
  have start' : sizeOf₂ (a₂ 0 - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (withPhases t₁ P f i)) ≤ d := by
    rw [first, ← withPhases_flight mP mE f, ← withPhases_sub, sizeOf₂_withPhases mP]; exact start
  obtain ⟨sm, near, near'⟩ := near_first_le b₁ b₂ o h₁ h₂ z0 g₁ g₂ m₁ m₂ ht hτ W (fun i => withPhases_off mP (D := {κ : Both Space3 Space3 | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂}) off i) fly start' ma' a0'
  have fin := second_pulse_le S1 σ0 ha ma' (γ := 1) (η := γ₁ * γ₂) norm_one (extend (a₂ K.σ))
  rw [one_mul, one_smul, a0', first] at fin
  rw [← hP] at way ⊢
  refine ⟨a₂, b₂', fly, first, sm, near, ?_⟩
  simp only [norm_withPhases mP] at near'
  unfold FlightNumbers.pulseRate
  linarith

/-- **The second flight.** `X` is a state in the window, near the pair after ideal mirror pulses and a free flight. -/
lemma field_between_le {M₁ N₁ F₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {M₂ N₂ F₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} (cE : ∀ n, Measurable ((pairLasers M₁ M₂).energy n)) (mE : ∀ i, Measurable ((pairMirror A₁ A₂).energy i)) (u₁ : ∀ a, M₁.energy (.inl a) = A₁.energy a) (u₂ : ∀ a, M₂.energy (.inl a) = A₂.energy a) (e₁ : WayLasers F₁) (e₂ : WayLasers F₂)
    {t σ ρ₀ ρ' l φ₁ φ₂ : ℝ} (hs : σ ≤ t + ρ₀) {D₁ D₂ : Set Space3} {s₁ s₂ : Fin 2 → Space3 → ℝ} (q₁ : SmallShift s₁ l) (q₂ : SmallShift s₂ l) (r₁ : ShiftedWay F₁ D₁ σ (t + ρ₀) s₁ l) (r₂ : ShiftedWay F₂ D₂ σ (t + ρ₀) s₂ l)
    {a₂ b₂' : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂') {a c b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hab : WayPulses M₁ F₁ N₁ M₂ F₂ N₂ t (2 * t) σ ρ₀ ρ' a c b)
    {X : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hX : ∀ i, ∀ᵐ κ : Both Space3 Space3, κ ∉ {κ : Both Space3 Space3 | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂} → X i κ = 0) {γ₀ : ℂ} (g₀ : ‖γ₀‖ = 1) :
    sizeOf₂ (b ρ₀ - γ₀ • extend (withPhases (t + ρ₀ - σ) (pairShift s₁ s₂) (b₂' ρ₀))) ≤ sizeOf₂ (a σ - γ₀ • extend (a₂ σ)) + 2 * sizeOf₂ (b₂' ρ₀ - X) + 2 * l * ∑ i, ‖X i‖ := by
  obtain ⟨M, B, O₁⟩ := e₁.one
  obtain ⟨M', B', O₂⟩ := e₂.one
  have mP := q₁.pair_measurable q₂
  have mθ : ∀ i, Measurable fun κ => t * (pairMirror A₁ A₂).energy i κ := fun i => (mE i).const_mul t
  obtain ⟨x', n0, n1, n2⟩ := before_flight (θ := fun i κ => t * (pairMirror A₁ A₂).energy i κ) mθ h.flight hX
  have l0 := q₁.nonneg
  have k := way_shift_le (sound_pair O₁ O₂) e₁.same e₂.same O₂.hermitian O₁.diag O₂.diag hs mP (by linarith) r₁ r₂ hab.way (a₂ σ) n2 g₀
  rw [n0, Finset.sum_congr rfl fun i _ => n1 i, hab.meet, ← two_mul] at k
  refine (after_flies cE u₁ u₂ (x := withPhases (t + ρ₀ - σ) (pairShift s₁ s₂) (a₂ σ)) (fun i => ?_) hab.flight _).trans_le k
  have e := congrFun (withPhases_flight (T := t + ρ₀ - σ) mP mθ (a₂ σ)) i
  rw [← e]
  congr 2
  funext j; exact h.flight j

omit [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- The sum over the paths of a pair, with the phases that the shifts give on each path. -/
lemma paths_with_phases {θ : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Both Space3 Space3 → ℝ} {P : Fin 2 × Fin 2 → Both Space3 Space3 → ℝ} (mP : ∀ i, Measurable (P i)) {W : Fin 2 × Fin 2 → Both Space3 Space3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    {V : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Both Space3 Space3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (tW : ∀ a i j, Tame fun κ => W a κ i j) (tV : ∀ c i j, Tame fun κ => V c κ i j) (t₁ Δ : ℝ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (i : Fin 2 × Fin 2) :
    branchSum θ (fun c => turned (V c) (Pi.single c.2 (mult (fun κ => ph (-(Δ * P c.2 κ))) (mult (fun κ => W c.1 κ c.2 c.1) (withPhases t₁ P f c.1))))) i =
      ∑ c, mult (fun κ => ph (-θ c κ)) (mult (fun κ => ph (-(t₁ * P c.1 κ + Δ * P c.2 κ))) (pathPart W V f i c)) := by
  rw [branchSum]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  rw [turned_single, pathPart, withPhases]
  exact mult_phases (tV _ _ _) (tW _ _ _) ((mP c.1).const_mul t₁) ((mP c.2).const_mul Δ) _

/-- **How much a pair can change over a small momentum**, when the shifts give it phases for the time `T`. -/
noncomputable def FlightNumbers.withShift (K : FlightNumbers) (lam l T t : ℝ) : ℝ := lam + T * (2 * l) * K.N / t

/-- The sum of all errors. -/
lemma field_total {A : FlyingAtom} (b₁ : K.Bound A) (o : K.Ordered) (N0 : 0 ≤ K.N) (V0 : 0 ≤ K.V) {t lam l t₁ Δ d : ℝ} (J : ℕ) (ht : 0 < t) (l0 : 0 ≤ l) (t0 : 0 ≤ t₁) (Δ0 : 0 ≤ Δ) (lam0 : 0 ≤ lam) (d0 : 0 ≤ d) (sA : 0 ≤ K.mirrorAll) (sB : 0 ≤ K.splitAll) :
    d + K.σ * (16 * K.a * K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t)) + (K.ρ₁ - K.ρ₀) * (64 * K.a * K.pulseRate K.splitAll (2 * t) (lam + t₁ * (2 * l) * K.N / t + (K.mirrorAll + Δ * (2 * l)) * K.N / (2 * t))) ≤ K.nearCost J t (K.withShift lam l (t₁ + Δ) t) d ∧
    (4 * d + K.σ * ((√J + 2) * (8 * K.a * K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t)))) + 2 * (d + K.σ * (16 * K.a * K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t))) +
      (2 * (d + K.σ * (16 * K.a * K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t))) + (K.ρ₁ - K.ρ₀) * ((√J + 2) * (32 * K.a * K.pulseRate K.splitAll (2 * t) (lam + t₁ * (2 * l) * K.N / t + (K.mirrorAll + Δ * (2 * l)) * K.N / (2 * t))))) ≤
      2 * K.nearCost J t (K.withShift lam l (t₁ + Δ) t) d := by
  obtain ⟨a0, m0, n0, r0, σ0, st, sl⟩ := FlightNumbers.Bound.signs b₁ o
  have q0 : 0 ≤ K.q := (norm_nonneg _).trans b₁.kick_le
  have τ0 : 0 ≤ K.τ := σ0.trans o.σ_le
  have R0 : 0 ≤ K.ρ₁ - K.ρ₀ := sub_nonneg.2 o.ρ_le
  have V0' : 0 ≤ K.V + 4 * K.r * K.q * K.N := by positivity
  have add : K.mirrorAll + K.splitAll = K.slopeAll := by unfold FlightNumbers.mirrorAll FlightNumbers.splitAll FlightNumbers.slopeAll; ring
  obtain ⟨L, hL⟩ : ∃ L, L = K.withShift lam l (t₁ + Δ) t := ⟨_, rfl⟩
  have eL : L = lam + t₁ * (2 * l) * K.N / t + Δ * (2 * l) * K.N / t := by rw [hL, FlightNumbers.withShift]; ring
  have x0 : 0 ≤ Δ * (2 * l) * K.N / t := by positivity
  have x1 : 0 ≤ t₁ * (2 * l) * K.N / t := by positivity
  have half : (K.mirrorAll + Δ * (2 * l)) * K.N / (2 * t) ≤ (K.mirrorAll + Δ * (2 * l)) * K.N / t := by gcongr; linarith
  have half' : (K.mirrorAll + Δ * (2 * l)) * K.N / t = K.mirrorAll * K.N / t + Δ * (2 * l) * K.N / t := by ring
  obtain ⟨P, hP⟩ : ∃ P, P = placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.slopeAll t L := ⟨_, rfl⟩
  have r1 : K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t) ≤ P := by
    rw [hP]; exact placeRate_mono (ℓ := 0) m0 n0 r0 N0 V0' τ0 sA ht le_rfl (by rw [eL]; simpa using x0) (by linarith)
  have r2 : K.pulseRate K.splitAll (2 * t) (lam + t₁ * (2 * l) * K.N / t + (K.mirrorAll + Δ * (2 * l)) * K.N / (2 * t)) ≤ P := by
    rw [hP]; exact placeRate_mono (ℓ := K.mirrorAll) m0 n0 r0 N0 V0' τ0 sB ht (by linarith) (by rw [eL]; linarith) add.le
  have L0 : 0 ≤ L := by rw [eL]; positivity
  have P0 : 0 ≤ P := by rw [hP, placeRate]; have : 0 ≤ K.slopeAll := by linarith
                        positivity
  rw [← hL, FlightNumbers.nearCost, ← hP]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = √(J : ℝ) := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; exact Real.sqrt_nonneg _
  rw [← hY]
  generalize K.pulseRate K.mirrorAll t _ = p at r1 ⊢
  generalize K.pulseRate K.splitAll (2 * t) _ = p' at r2 ⊢
  have y1 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ K.σ * K.a by positivity)
  have y2 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ (K.ρ₁ - K.ρ₀) * K.a by positivity)
  have y3 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ K.σ * K.a * Y by positivity)
  have y4 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ (K.ρ₁ - K.ρ₀) * K.a * Y by positivity)
  have y5 : 0 ≤ K.σ * K.a * P := by positivity
  have y6 : 0 ≤ (K.ρ₁ - K.ρ₀) * K.a * P := by positivity
  have y7 : 0 ≤ K.σ * K.a * Y * P := by positivity
  have y8 : 0 ≤ (K.ρ₁ - K.ρ₀) * K.a * Y * P := by positivity
  constructor
  · linear_combination 16 * y1 + 64 * y2 + 3 * d0 + 32 * y5 + 128 * y6 + 8 * y7 + 32 * y8
  · linear_combination 80 * y1 + 8 * y3 + 64 * y2 + 32 * y4 + 16 * y5 + 8 * y7 + 320 * y6 + 32 * y8

/-- A path after the mirror pulses and the second flight, seen from the splitting pulses. -/
lemma FlightNumbers.Wave.path_steady {D : Set (Both Space3 Space3)} {t lam e l Δ : ℝ} {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (W : K.Wave A₁ A₂ D t lam e f) (ht : 0 < t) (sm : ∀ j, Sloped (pairMirrorTurn A₁ A₂ j) 0 K.σ K.mirrorAll)
    (tm : ∀ j i i' : Fin 2 × Fin 2, Tame fun κ => pairMirrorTurn A₁ A₂ j K.σ κ i i') {P : Fin 2 × Fin 2 → Both Space3 Space3 → ℝ} (mP : ∀ i, Measurable (P i)) (sP : ∀ i κ κ', |P i κ - P i κ'| ≤ 2 * l * ‖κ - κ'‖) (l0 : 0 ≤ l) (Δ0 : 0 ≤ Δ) (σ0 : 0 ≤ K.σ) (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    Steady (2 * t) (lam + (K.mirrorAll + Δ * (2 * l)) * K.N / (2 * t)) (mult (fun κ => ph (-(Δ * P c.2 κ))) (mult (fun κ => pairMirrorTurn A₁ A₂ c.1 K.σ κ c.2 c.1) (f c.1))) := by
  have e1 : K.σ ∈ Icc 0 K.σ := right_mem_Icc.2 σ0
  have le1 := (sm c.1).le_one _ e1
  have n := W.size c.1
  have m0 := (sm c.1).nonneg
  have gN : ‖mult (fun κ => pairMirrorTurn A₁ A₂ c.1 K.σ κ c.2 c.1) (f c.1)‖ ≤ K.N := ((norm_mult_le (tm c.1 c.2 c.1).meas (fun κ => le1 κ c.2 c.1) _).trans_eq (one_mul _)).trans n
  have s0 : Steady (2 * t) lam (f c.1) := fun η => by
    have h := W.steady c.1 ((1 / 2 : ℝ) • η)
    have e : t⁻¹ • (1 / 2 : ℝ) • η = (2 * t)⁻¹ • η := by rw [smul_smul]; congr 1; field_simp
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg η]) (W.steady c.1).nonneg)
  have s1 := s0.mult (by positivity) m0 (tm c.1 c.2 c.1).meas (fun κ => le1 κ c.2 c.1) fun κ κ' => (sm c.1).slope _ e1 κ κ' _ _
  refine (s1.phase (θ := fun κ => Δ * P c.2 κ) (ℓ := Δ * (2 * l)) (by positivity) (by positivity) ((mP c.2).const_mul Δ) fun κ κ' => ?_).mono ?_
  · rw [← mul_sub, abs_mul, abs_of_nonneg Δ0, mul_assoc]; exact mul_le_mul_of_nonneg_left (sP c.2 κ κ') Δ0
  · have a1 : K.mirrorAll * ‖f c.1‖ / (2 * t) ≤ K.mirrorAll * K.N / (2 * t) := by gcongr
    have a2 : Δ * (2 * l) * ‖mult (fun κ => pairMirrorTurn A₁ A₂ c.1 K.σ κ c.2 c.1) (f c.1)‖ / (2 * t) ≤ Δ * (2 * l) * K.N / (2 * t) := by gcongr
    have e : (K.mirrorAll + Δ * (2 * l)) * K.N / (2 * t) = K.mirrorAll * K.N / (2 * t) + Δ * (2 * l) * K.N / (2 * t) := by ring
    linarith

/-- The ideal pair stays as large as it was. -/
lemma flight_size_le (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered) {t t₁ Δ d φ₁ φ₂ : ℝ} {a₂ b₂' : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (flight : PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂') {P : Fin 2 × Fin 2 → Both Space3 Space3 → ℝ} (mP : ∀ i, Measurable (P i))
    {f ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (a20 : a₂ 0 = withPhases t₁ P ψ) (start : sizeOf₂ (ψ - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d)
    {y : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (my : (pairSplit A₁ A₂ φ₁ φ₂).Moves (2 * t) K.ρ₀ K.ρ₁ y) (y0 : y K.ρ₀ = withPhases Δ P (b₂' K.ρ₀)) : sizeOf₂ (y K.ρ₁) ≤ sizeOf₂ f + d := by
  obtain ⟨a0, -, -, -, σ0, -, -⟩ := FlightNumbers.Bound.signs b₁ o
  have R1 := pairLasers_regular a0 (FlyingAtom.regular b₁ φ₁).1 (FlyingAtom.regular b₂ φ₂).1
  have R2 := pairLasers_regular a0 (FlyingAtom.regular b₁ φ₁).2 (FlyingAtom.regular b₂ φ₂).2
  have mE : ∀ i, Measurable ((pairMirror A₁ A₂).energy i) := fun i => (R1.energy i).measurable
  have H1 : (pairMirror A₁ A₂).Hermitian := pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _)
  have H2 : (pairSplit A₁ A₂ φ₁ φ₂).Hermitian := pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _)
  have k1 := my.sizeOf₂_le R2 H2 (right_mem_Icc.2 o.ρ_le)
  have k2 := flight.mirror.sizeOf₂_le R1 H1 (right_mem_Icc.2 σ0)
  have same : ∀ x : Fin 2 × Fin 2 → Packet (Both Space3 Space3), sizeOf₂ (fun n => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy n κ))) (x n)) = sizeOf₂ x := fun x => sizeOf₂_phase (θ := fun n κ => -(t * (pairMirror A₁ A₂).energy n κ)) (fun n => ((mE n).const_mul t).neg) _
  have k3 : sizeOf₂ (b₂' K.ρ₀) = sizeOf₂ (a₂ K.σ) := by
    rw [show b₂' K.ρ₀ = fun n => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy n κ))) (a₂ K.σ n) from funext flight.flight]
    exact same _
  have k5 := sizeOf₂_add_le (ψ - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) (fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i))
  rw [sub_add_cancel, same] at k5
  rw [y0, sizeOf₂_withPhases mP, k3] at k1
  rw [a20, sizeOf₂_withPhases mP] at k2
  linarith

/-- **The splitting pulses.** `x₂` is the ideal pair at their start, without the phases of the second flight, and `g` are its paths. -/
theorem field_last_le (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) {D₁ D₂ : Set Space3} {w₁ w₂ : ℝ} (w0 : 0 ≤ w₁ + w₂) {η₁ η₂ : ℂ} (e₁ : ‖η₁‖ = 1) (e₂ : ‖η₂‖ = 1) {t lam d φ₁ φ₂ : ℝ}
    (s₁ : ∀ c : Fin 2 × Fin 2, NearIdeal (k₁.split () φ₁) (A₁.splitTurn φ₁ c) (fun κ => (1 / 2 : ℝ) • (A₁.velocity c.1 κ + A₁.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₁ c.2 η₁ w₁)
    (s₂ : ∀ c : Fin 2 × Fin 2, NearIdeal (k₂.split () φ₂) (A₂.splitTurn φ₂ c) (fun κ => (1 / 2 : ℝ) • (A₂.velocity c.1 κ + A₂.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₂ c.2 η₂ w₂)
    (ht : 0 < t) (hτ : K.τ ≤ t) {P : Fin 2 × Fin 2 → Both Space3 Space3 → ℝ} (mP : ∀ i, Measurable (P i)) {Δ : ℝ} {g : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Packet (Both Space3 Space3)} (gN : ∀ c, ‖g c‖ ≤ K.N)
    (gD : ∀ c, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → g c κ = 0) (gS : ∀ c, Steady (2 * t) lam (mult (fun κ => ph (-(Δ * P c.2 κ))) (g c))) (gV : ∀ c k, Spread (pairVelocity A₁ A₂ k) K.V (g c)) {x₂ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (start : sizeOf₂ (x₂ - branchSum (fun (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) κ => t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)) fun c => Pi.single c.2 (g c)) ≤ d)
    {b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (mb : (pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Moves (2 * t) K.ρ₀ K.ρ₁ b) {γ : ℂ} (gg : ‖γ‖ = 1) :
    ∃ y, (pairSplit A₁ A₂ φ₁ φ₂).Moves (2 * t) K.ρ₀ K.ρ₁ y ∧ y K.ρ₀ = withPhases Δ P x₂ ∧ 0 ≤ K.splitAll ∧
      sizeOf₂ (y K.ρ₁ - branchSum (fun (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) κ => t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)) fun c => turned (pairSplitTurn A₁ A₂ φ₁ φ₂ c K.ρ₁) (Pi.single c.2 (mult (fun κ => ph (-(Δ * P c.2 κ))) (g c)))) ≤
        d + (K.ρ₁ - K.ρ₀) * (64 * K.a * K.pulseRate K.splitAll (2 * t) lam) ∧
      sizeOf₂ (b K.ρ₁ - (γ * (η₁ * η₂)) • extend (y K.ρ₁)) ≤ sizeOf₂ (b K.ρ₀ - γ • extend (withPhases Δ P x₂)) + ((w₁ + w₂) * ∑ c, ‖g c‖ + (2 * d + (K.ρ₁ - K.ρ₀) * ((√(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) * (32 * K.a * K.pulseRate K.splitAll (2 * t) lam)))) := by
  obtain ⟨⟨a0, -⟩, ⟨M₁, -, p₁⟩, ⟨M₂, -, p₂⟩⟩ := And.intro (FlightNumbers.Bound.signs b₁ o) (And.intro (k₁.one () φ₁) (k₂.one () φ₂))
  have S2 := sound_pair p₁ p₂
  have R1 := pairLasers_regular a0 (FlyingAtom.regular b₁ φ₁).1 (FlyingAtom.regular b₂ φ₂).1
  have R2 := pairLasers_regular a0 (FlyingAtom.regular b₁ φ₁).2 (FlyingAtom.regular b₂ φ₂).2
  have mE : ∀ i, Measurable ((pairMirror A₁ A₂).energy i) := fun i => (R1.energy i).measurable
  have mθ : ∀ c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), Measurable fun κ => t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ) := fun c => ((mE c.1).add (mE c.2)).const_mul _
  have pm := fun c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => tame_ph_neg ((mP c.2).const_mul Δ)
  have ng : ∀ c, ‖mult (fun κ => ph (-(Δ * P c.2 κ))) (g c)‖ = ‖g c‖ := fun c => norm_mult_ph (θ := fun κ => -(Δ * P c.2 κ)) ((mP c.2).const_mul Δ).neg _
  have SW : Lasers.Switched fun s i j => (pairSplit A₁ A₂ φ₁ φ₂).strength i j s := switched_pair (switched_beam _ _ _ _ _) (switched_beam _ _ _ _ _)
  obtain ⟨y, my, y0⟩ := Lasers.solvable R2 SW (2 * t) o.ρ_le (withPhases Δ P x₂)
  obtain ⟨b', mb', b0'⟩ := Lasers.solvable S2.regular S2.switched (2 * t) o.ρ_le (extend (y K.ρ₀))
  have second := start
  rw [← sizeOf₂_withPhases (T := Δ) mP, withPhases_sub, withPhases_branchSum mP mθ, ← y0] at second
  have near := near_split_le b₁ b₂ o h₁ h₂ w0 e₁ e₂ s₁ s₂ ht hτ (fun c => (ng c).trans_le (gN c)) (fun c => by
      filter_upwards [gD c, coeFn_mult (pm c) (g c)] with κ k1 k2 hκ
      rw [k2, k1 hκ, mul_zero]) gS (fun c k => (gV c k).mult (pm c).meas fun κ => (norm_ph _).le) my second mb' b0'
  refine ⟨y, my, y0, near.1, near.2.1, ?_⟩
  have near₂ := near.2.2
  simp only [ng] at near₂
  have fin := second_pulse_le S2 o.ρ_le mb mb' gg (η := η₁ * η₂) (extend (y K.ρ₁))
  rw [b0', y0] at fin
  exact fin.trans (add_le_add_right near₂ _)

/-- **Both pulses for a pair that feels the field at all times.** The pair ends within `Z ‖f‖` of a state `y` of the two ideal momenta, up to a phase `γ`. `y` is the sum over the paths of the pair, and each path has the phase that the shifts give it on both flights. The rest falls like `1/t`, as long as the shift `l` is small: `l` doesn't
come with the time `t`. -/
theorem field_flight_le (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) {D₁ D₂ : Set Space3} {z₁ z₂ w₁ w₂ l : ℝ} (z0 : 0 ≤ z₁ + z₂) (w0 : 0 ≤ w₁ + w₂)
    (i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁) (i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂) {E₁ F₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {E₂ F₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} (u₁ : WayLasers E₁) (u₂ : WayLasers E₂) (v₁ : WayLasers F₁) (v₂ : WayLasers F₂)
    {t t₁ lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : K.τ ≤ t) (t0 : 0 ≤ t₁) {s₁ s₂ : Fin 2 → Space3 → ℝ} (q₁ : SmallShift s₁ l) (q₂ : SmallShift s₂ l)
    (r₁ : ShiftedWay E₁ D₁ (-t₁) 0 s₁ l) (r₂ : ShiftedWay E₂ D₂ (-t₁) 0 s₂ l) (r₁' : ShiftedWay F₁ D₁ K.σ (t + K.ρ₀) s₁ l) (r₂' : ShiftedWay F₂ D₂ K.σ (t + K.ρ₀) s₂ l)
    {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : K.Wave A₁ A₂ D t lam e f) (off : ∀ i, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → f i κ = 0)
    {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (start : sizeOf₂ (ψ - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d)
    {x a c b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (fly : FieldPulses E₁ (k₁.mirror ()) F₁ (k₁.split () φ₁) E₂ (k₂.mirror ()) F₂ (k₂.split () φ₂) t (2 * t) t₁ K.σ K.ρ₀ K.ρ₁ x a c b) (begins : x (-t₁) = extend ψ) :
    ∃ (γ : ℂ) (y : Fin 2 × Fin 2 → Packet (Both Space3 Space3)), ‖γ‖ = 1 ∧ sizeOf₂ y ≤ sizeOf₂ f + d ∧
      sizeOf₂ (b K.ρ₁ - γ • extend y) ≤ (2 * (z₁ + z₂) + 4 * (w₁ + w₂) + 12 * l) * sizeOf₂ f + 2 * K.nearCost (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) t (K.withShift lam l (t₁ + (t + K.ρ₀ - K.σ)) t) d ∧
      sizeOf₂ (y - fun i => ∑ c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), mult (fun κ => ph (-(t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)))) (mult (fun κ => ph (-(t₁ * pairShift s₁ s₂ c.1 κ + (t + K.ρ₀ - K.σ) * pairShift s₁ s₂ c.2 κ)))
        (pathPart (fun j => pairMirrorTurn A₁ A₂ j K.σ) (fun c => pairSplitTurn A₁ A₂ φ₁ φ₂ c K.ρ₁) f i c))) ≤ K.nearCost (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) t (K.withShift lam l (t₁ + (t + K.ρ₀ - K.σ)) t) d := by
  obtain ⟨⟨γ₁, η₁, g₁, e₁, -, m₁, n₁⟩, ⟨γ₂, η₂, g₂, e₂, -, m₂, n₂⟩, ⟨a0, m0, n0, r0, σ0, st, sl⟩, ⟨M₁, p₁, -⟩, ⟨M₂, p₂, -⟩⟩ := And.intro i₁ (And.intro i₂ (And.intro (FlightNumbers.Bound.signs b₁ o) (And.intro (k₁.one () φ₁) (k₂.one () φ₂))))
  have N0 : 0 ≤ K.N := (norm_nonneg _).trans (hf.size 0)
  have V0 : 0 ≤ K.V := (hf.spread 0 0).nonneg
  have lam0 : 0 ≤ lam := (hf.steady 0).nonneg
  have l0 := q₁.nonneg
  have d0 : 0 ≤ d := (sizeOf₂_nonneg _).trans start
  have S1 := sound_pair p₁ p₂
  have gg : ‖γ₁ * γ₂‖ = 1 := by rw [norm_mul, g₁, g₂, one_mul]
  have Δ0 : 0 ≤ t + K.ρ₀ - K.σ := by linarith [o.σ_le, o.ρ₀_nonneg]
  have mP : ∀ i, Measurable (pairShift s₁ s₂ i) := q₁.pair_measurable q₂
  have sP : ∀ i κ κ', |pairShift s₁ s₂ i κ - pairShift s₁ s₂ i κ'| ≤ 2 * l * ‖κ - κ'‖ := q₁.pair_slope q₂
  have R1 := pairLasers_regular a0 (FlyingAtom.regular b₁ φ₁).1 (FlyingAtom.regular b₂ φ₂).1
  have mE : ∀ i, Measurable ((pairMirror A₁ A₂).energy i) := fun i => (R1.energy i).measurable
  have mθ : ∀ c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), Measurable fun κ => t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ) := fun c => ((mE c.1).add (mE c.2)).const_mul _
  have H1 : (pairMirror A₁ A₂).Hermitian := pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _)
  have e1 : K.σ ∈ Icc 0 K.σ := right_mem_Icc.2 σ0
  have tm := fun (j i i' : Fin 2 × Fin 2) => (pairMirror_turns (A₁ := A₁) (A₂ := A₂) j 0 K.σ).tame e1 i i'
  have ts := fun (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (i i' : Fin 2 × Fin 2) => (pairSplit_turns (A₁ := A₁) (A₂ := A₂) φ₁ φ₂ c K.ρ₀ K.ρ₁).tame (right_mem_Icc.2 o.ρ_le) i i'
  -- up to the start of the splitting pulses
  obtain ⟨a₂, b₂', flight, a20, sm, first, near₁⟩ := field_first_le (φ₁ := φ₁) (φ₂ := φ₂) b₁ b₂ o h₁ h₂ z0 g₁ g₂ m₁ m₂ u₁ u₂ ht hτ t0 q₁ q₂ r₁ r₂ mD hf off start fly.first fly.pulses.mirror fly.arrive begins
  have W := hf.withPhases (T := t₁) mD ht t0 l0 mP sP
  obtain ⟨g, hg⟩ : ∃ g : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Packet (Both Space3 Space3), g = fun c => mult (fun κ => pairMirrorTurn A₁ A₂ c.1 K.σ κ c.2 c.1) (withPhases t₁ (pairShift s₁ s₂) f c.1) := ⟨_, rfl⟩
  have first' : sizeOf₂ (b₂' K.ρ₀ - branchSum (fun (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) κ => t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)) fun c => Pi.single c.2 (g c)) ≤
      d + K.σ * (16 * K.a * K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t)) := by rw [hg]; exact first
  have le1 := fun (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) κ => (sm c.1).le_one _ e1 κ c.2 c.1
  have gD : ∀ c, ∀ᵐ κ : Both Space3 Space3, κ ∉ {κ : Both Space3 Space3 | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂} → g c κ = 0 := fun c => by
    rw [hg]
    filter_upwards [withPhases_off (T := t₁) mP (D := {κ : Both Space3 Space3 | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂}) off c.1, coeFn_mult (tm c.1 c.2 c.1) (withPhases t₁ (pairShift s₁ s₂) f c.1)] with κ k1 k2 hκ
    rw [k2, k1 hκ, mul_zero]
  have gN : ∀ c, ‖g c‖ ≤ K.N := fun c => by rw [hg]; exact ((norm_mult_le (tm c.1 c.2 c.1).meas (le1 c) _).trans_eq (one_mul _)).trans (W.size c.1)
  have x2 : ∑ c, ‖g c‖ ≤ 4 * sizeOf₂ f := by
    rw [hg, ← sizeOf₂_withPhases (T := t₁) mP f]; exact sum_parts_le H1 σ0 (fun a => pairMirror_turns (A₁ := A₁) (A₂ := A₂) a 0 K.σ) pairMirrorTurn_start (withPhases t₁ (pairShift s₁ s₂) f)
  have x1 : ∑ b, ‖f b‖ ≤ 2 * sizeOf₂ f := sum_norm_le_card f (by norm_num) (by simp; norm_num)
  -- the second flight
  have way := field_between_le (fun n => (S1.regular.energy n).measurable) mE (fun a => by rw [k₁.mirror_energy]; exact k₁.energy_two a) (fun a => by rw [k₂.mirror_energy]; exact k₂.energy_two a) v₁ v₂ (by linarith [o.σ_le, o.ρ₀_nonneg]) q₁ q₂ r₁' r₂' flight fly.pulses
    (branchSum_off mθ (fun c => c.2) gD) gg
  have x3 := (sum_branchSum_le mθ (fun c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => c.2) g).trans x2
  -- the splitting pulses
  obtain ⟨y, my, y0, sB, paths, fin⟩ := field_last_le b₁ b₂ o h₁ h₂ w0 e₁ e₂ (n₁ φ₁) (n₂ φ₂) ht hτ mP (Δ := t + K.ρ₀ - K.σ) gN gD (fun c => by rw [hg]; exact W.path_steady ht sm tm mP sP l0 Δ0 σ0 c)
      (fun c k => by rw [hg]; exact (W.spread c.1 k).mult (tm c.1 c.2 c.1).meas (le1 c)) first' fly.pulses.split gg
  have total := field_total b₁ o N0 V0 (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) ht l0 t0 Δ0 lam0 d0 (sm 0).nonneg sB
  refine ⟨γ₁ * γ₂ * (η₁ * η₂), y K.ρ₁, by rw [norm_mul, gg, norm_mul, e₁, e₂]; norm_num, flight_size_le b₁ b₂ o flight mP a20 start my y0, ?_, ?_⟩
  · refine fin.trans (le_trans ?_ (add_le_add_right total.2 _))
    have y1 := mul_le_mul_of_nonneg_left x1 (show 0 ≤ z₁ + z₂ + 2 * l by linarith)
    have y2 := mul_le_mul_of_nonneg_left x3 (show 0 ≤ 2 * l by linarith)
    have y3 := mul_le_mul_of_nonneg_left x2 w0
    linarith
  · refine le_trans (le_of_eq ?_) (paths.trans total.1)
    congr 2
    funext i
    rw [hg]
    exact (paths_with_phases mP tm ts t₁ (t + K.ρ₀ - K.σ) f i).symm

end Whole

end PhyslibColdAtoms.Scattering
