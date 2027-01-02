# Both pulses for a pair that feels the field at all times

Module `PhyslibColdAtoms.Scattering.ShiftPulses`, source [`PhyslibColdAtoms/Scattering/ShiftPulses.lean`](../../../PhyslibColdAtoms/Scattering/ShiftPulses.lean).

## Overview

The pair flies to the mirror pulses, through them, on to the splitting pulses and through those, and couples to the quantum field all the time. In `FieldFlight` the couplings on the way begin with the mirror pulses. Here they also act on the first flight, for the time `t₁` before the mirror pulses. So each path of the pair gets a phase on both flights.

## Key results

* `FieldPulses` : a pair with couplings on both flights. `exists_fieldPulses` : **every start has such a motion.**
* `field_first_le` : the first flight and the mirror pulses. `field_between_le` : the second flight.
* `field_flight_le` : **both pulses.** The pair ends near the sum over its paths, and each path `c` has the phase `t₁ P(c.1) + Δ P(c.2)` of the shifts `P`, for the times `t₁` and `Δ` of its two flights. The part of the error that doesn't fall with `t` is `(2z + 4w + 12l) ‖f‖`, where `z` and `w` are how far the pulses are off and `l` bounds the
shifts.

## Hypotheses

Those of `NearFlight` for the pulses and of `ShiftFlight` for the two flights. At the time `-t₁` the pair has no photons. There is no force between the atoms on either flight.

## A. Phases of a wave and of its parts

### `PhyslibColdAtoms.Scattering.withPhases_flight`

The phases of the shifts and those of the free flight, in any order.

```lean
theorem PhyslibColdAtoms.Scattering.withPhases_flight.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {T : ℝ} {P : ι → S → ℝ} (mP : ∀ (i : ι), Measurable (P i)) {θ : ι → S → ℝ}
  (mθ : ∀ (i : ι), Measurable (θ i)) (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.withPhases T P fun i =>
      (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ i κ)) (x i)) =
    fun i =>
    (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ i κ))
      (PhyslibColdAtoms.Scattering.withPhases T P x i)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mP : ∀ (i : ι), Measurable (P i)`
- `mθ : ∀ (i : ι), Measurable (θ i)`

### `PhyslibColdAtoms.Scattering.withPhases_branchSum`

The phases of a sum of parts that are each in one state.

```lean
theorem PhyslibColdAtoms.Scattering.withPhases_branchSum.{u_1, u_2, u_3} {S : Type u_1} {ι : Type u_2}
  {β : Type u_3} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] {T : ℝ} {P : ι → S → ℝ} [Fintype β] [DecidableEq ι]
  (mP : ∀ (i : ι), Measurable (P i)) {θ : β → S → ℝ} (mθ : ∀ (b : β), Measurable (θ b)) (i : β → ι)
  (g : β → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.withPhases T P
      (PhyslibColdAtoms.Scattering.branchSum θ fun b => Pi.single (i b) (g b)) =
    PhyslibColdAtoms.Scattering.branchSum θ fun b =>
      Pi.single (i b)
        ((PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph (-(T * P (i b) κ)))
          (g b))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mP : ∀ (i : ι), Measurable (P i)`
- `mθ : ∀ (b : β), Measurable (θ b)`

### `PhyslibColdAtoms.Scattering.mult_phases`

Two phases on a path, one before each pulse, are one phase at its end.

```lean
theorem PhyslibColdAtoms.Scattering.mult_phases.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {v w : S → ℂ}
  (hv : PhyslibColdAtoms.Scattering.Tame v) (hw : PhyslibColdAtoms.Scattering.Tame w) {α γ : S → ℝ}
  (mα : Measurable α) (mγ : Measurable γ) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.mult v)
      ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-γ κ))
        ((PhyslibColdAtoms.Scattering.mult w)
          ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-α κ))
            f))) =
    (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(α κ + γ κ)))
      ((PhyslibColdAtoms.Scattering.mult v) ((PhyslibColdAtoms.Scattering.mult w) f))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hv : PhyslibColdAtoms.Scattering.Tame v`
- `hw : PhyslibColdAtoms.Scattering.Tame w`
- `mα : Measurable α`
- `mγ : Measurable γ`

## B. A pair that feels the field at all times

### `PhyslibColdAtoms.Scattering.FieldPulses`

**A pair with couplings on both of its flights**: on the first flight (`e`), for the time `t₁` before the mirror pulses, and then as in `WayPulses`. `E₁` and `E₂` are the couplings on the first flight, and `F₁` and `F₂` those on the second.

```lean
structure PhyslibColdAtoms.Scattering.FieldPulses.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] (E₁ M₁ F₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁)
  (E₂ M₂ F₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂) (t t' t₁ σ ρ₀ ρ₁ : ℝ)
  (e a c b :
    ℝ → ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) :
  Prop
```

Definition:

```lean
structure FieldPulses (E₁ M₁ F₁ N₁ : Lasers ι₁ S₁) (E₂ M₂ F₂ N₂ : Lasers ι₂ S₂) (t t' t₁ σ ρ₀ ρ₁ : ℝ) (e a c b : ℝ → ι₁ × ι₂ → Packet (Both S₁ S₂)) : Prop where
  first : (pairLasers E₁ E₂).Moves t (-t₁) 0 e
  arrive : a 0 = e 0
  pulses : WayPulses M₁ F₁ N₁ M₂ F₂ N₂ t t' σ ρ₀ ρ₁ a c b
```

### `PhyslibColdAtoms.Scattering.exists_fieldPulses`

**Every start has such a flight.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_fieldPulses.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {E₁ M₁ F₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {E₂ M₂ F₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {A₀ B₀ A B A' B' A'' B'' : ℝ}
  (e : (PhyslibColdAtoms.Scattering.pairLasers E₁ E₂).Sound A₀ B₀)
  (m : (PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).Sound A B)
  (f : (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Sound A' B')
  (n : (PhyslibColdAtoms.Scattering.pairLasers N₁ N₂).Sound A'' B'') {t t' t₁ σ ρ₀ ρ' : ℝ}
  (h₁ : 0 ≤ t₁) (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (ht : σ ≤ t + ρ₀)
  (x : ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) :
  ∃ y a c b,
    PhyslibColdAtoms.Scattering.FieldPulses E₁ M₁ F₁ N₁ E₂ M₂ F₂ N₂ t t' t₁ σ ρ₀ ρ' y a c b ∧
      y (-t₁) = x
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `e : (PhyslibColdAtoms.Scattering.pairLasers E₁ E₂).Sound A₀ B₀`
- `m : (PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).Sound A B`
- `f : (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Sound A' B'`
- `n : (PhyslibColdAtoms.Scattering.pairLasers N₁ N₂).Sound A'' B''`
- `h₁ : 0 ≤ t₁`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `ht : σ ≤ t + ρ₀`

### `PhyslibColdAtoms.Scattering.extend_flies`

The two states fly freely between the pulses, also among more states.

```lean
theorem PhyslibColdAtoms.Scattering.extend_flies {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ : Type} [DecidableEq ρ₁] [DecidableEq ρ₂]
  {M₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {M₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3} {t : ℝ}
  (e₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a)
  (e₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a)
  {x y :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (h :
    ∀ (i : Fin 2 × Fin 2),
      y i =
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph
              (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
          (x i))
  (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  PhyslibColdAtoms.Scattering.extend y j =
    (PhyslibColdAtoms.Scattering.mult fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
          (-(t * (PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy j κ)))
      (PhyslibColdAtoms.Scattering.extend x j)
```

Hypotheses:

- `e₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a`
- `e₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a`
- `h : ∀ (i : Fin 2 × Fin 2), y i = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (x i)`

### `PhyslibColdAtoms.Scattering.after_flies`

The free phase of the flight does the same to both states.

```lean
theorem PhyslibColdAtoms.Scattering.after_flies {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {M₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {M₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  (cE :
    ∀ (n : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      Measurable ((PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy n))
  {t : ℝ} (u₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a)
  (u₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a)
  {x y :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (h :
    ∀ (i : Fin 2 × Fin 2),
      y i =
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph
              (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
          (x i))
  {c b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hb :
    ∀ (n : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      b n =
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph
              (-(t * (PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy n κ)))
          (c n))
  (γ : ℂ) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (b - γ • PhyslibColdAtoms.Scattering.extend y) =
    PhyslibColdAtoms.Scattering.sizeOf₂ (c - γ • PhyslibColdAtoms.Scattering.extend x)
```

Hypotheses:

- `cE : ∀ (n : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable ((PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy n)`
- `u₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a`
- `u₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a`
- `h : ∀ (i : Fin 2 × Fin 2), y i = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (x i)`
- `hb : ∀ (n : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), b n = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy n κ))) (c n)`

### `PhyslibColdAtoms.Scattering.FlightNumbers.Wave.withPhases`

**A wave with the phases of a small shift** is as good as before, but for the slope of the phases.

```lean
theorem PhyslibColdAtoms.Scattering.FlightNumbers.Wave.withPhases
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {K : PhyslibColdAtoms.Scattering.FlightNumbers}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D) {t T lam e l : ℝ} (ht : 0 < t) (T0 : 0 ≤ T) (l0 : 0 ≤ l)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf : K.Wave A₁ A₂ D t lam e f)
  {P :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  (mP : ∀ (i : Fin 2 × Fin 2), Measurable (P i))
  (slope :
    ∀ (i : Fin 2 × Fin 2)
      (κ κ' :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      |P i κ - P i κ'| ≤ 2 * l * ‖κ - κ'‖) :
  K.Wave A₁ A₂ D t (lam + T * (2 * l) * K.N / t) e (PhyslibColdAtoms.Scattering.withPhases T P f)
```

Hypotheses:

- `mD : MeasurableSet D`
- `ht : 0 < t`
- `T0 : 0 ≤ T`
- `l0 : 0 ≤ l`
- `hf : K.Wave A₁ A₂ D t lam e f`
- `mP : ∀ (i : Fin 2 × Fin 2), Measurable (P i)`
- `slope : ∀ (i : Fin 2 × Fin 2) (κ κ' : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), |P i κ - P i κ'| ≤ 2 * l * ‖κ - κ'‖`

### `PhyslibColdAtoms.Scattering.FlightNumbers.Bound.beams`

The beams of an atom with finite numbers are bounded.

```lean
theorem PhyslibColdAtoms.Scattering.FlightNumbers.Bound.beams
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {K : PhyslibColdAtoms.Scattering.FlightNumbers}
  (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (κ : PhyslibColdAtoms.Scattering.Space3) :
  A₁.mirrorBeam.strength κ ≤ K.m ∧
    A₁.splitBeam.strength κ ≤ K.m ∧ A₂.mirrorBeam.strength κ ≤ K.m ∧ A₂.splitBeam.strength κ ≤ K.m
```

Hypotheses:

- `b₁ : K.Bound A₁`
- `b₂ : K.Bound A₂`

### `PhyslibColdAtoms.Scattering.FlightNumbers.pulseRate`

What one pulse costs a pair with `J` states, apart from its strength and duration.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.pulseRate (K : PhyslibColdAtoms.Scattering.FlightNumbers)
  (ℓ T lam : ℝ) : ℝ
```

Definition:

```lean
noncomputable def FlightNumbers.pulseRate (K : FlightNumbers) (ℓ T lam : ℝ) : ℝ := placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ ℓ T lam
```

### `PhyslibColdAtoms.Scattering.first_flight_le`

The first flight. The pair has no photons at its start.

```lean
theorem PhyslibColdAtoms.Scattering.first_flight_le {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {t t₁ l : ℝ}
  (mE :
    ∀ (i : Fin 2 × Fin 2),
      Measurable fun κ => t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)
  {E₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {E₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  (u₁ : PhyslibColdAtoms.Scattering.WayLasers E₁) (u₂ : PhyslibColdAtoms.Scattering.WayLasers E₂)
  (t0 : 0 ≤ t₁) {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  {s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (q₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l)
  (q₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l)
  (r₁ : PhyslibColdAtoms.Scattering.ShiftedWay E₁ D₁ (-t₁) 0 s₁ l)
  (r₂ : PhyslibColdAtoms.Scattering.ShiftedWay E₂ D₂ (-t₁) 0 s₂ l)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (off :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0)
  {ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {y a :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hy : (PhyslibColdAtoms.Scattering.pairLasers E₁ E₂).Moves t (-t₁) 0 y) (ya : a 0 = y 0)
  (y0 : y (-t₁) = PhyslibColdAtoms.Scattering.extend ψ) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (a 0 -
        PhyslibColdAtoms.Scattering.extend
          (PhyslibColdAtoms.Scattering.withPhases t₁ (PhyslibColdAtoms.Scattering.pairShift s₁ s₂)
            ψ)) ≤
    2 *
        PhyslibColdAtoms.Scattering.sizeOf₂
          (ψ - fun i =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
              (f i)) +
      (l + l) * ∑ i, ‖f i‖
```

Hypotheses:

- `mE : ∀ (i : Fin 2 × Fin 2), Measurable fun κ => t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ`
- `u₁ : PhyslibColdAtoms.Scattering.WayLasers E₁`
- `u₂ : PhyslibColdAtoms.Scattering.WayLasers E₂`
- `t0 : 0 ≤ t₁`
- `q₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l`
- `q₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l`
- `r₁ : PhyslibColdAtoms.Scattering.ShiftedWay E₁ D₁ (-t₁) 0 s₁ l`
- `r₂ : PhyslibColdAtoms.Scattering.ShiftedWay E₂ D₂ (-t₁) 0 s₂ l`
- `off : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0`
- `hy : (PhyslibColdAtoms.Scattering.pairLasers E₁ E₂).Moves t (-t₁) 0 y`
- `ya : a 0 = y 0`
- `y0 : y (-t₁) = PhyslibColdAtoms.Scattering.extend ψ`

### `PhyslibColdAtoms.Scattering.field_first_le`

**The first flight and the mirror pulses.** The pair starts as `ψ`, which is within `d` of its final momenta `f`.

```lean
theorem PhyslibColdAtoms.Scattering.field_first_le {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B₂}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : K.Bound A₁) (b₂ : K.Bound A₂)
  (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ())
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {z₁ z₂ l : ℝ} (z0 : 0 ≤ z₁ + z₂) {γ₁ γ₂ : ℂ}
  (g₁ : ‖γ₁‖ = 1) (g₂ : ‖γ₂‖ = 1)
  (m₁ :
    ∀ (a : Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal (k₁.mirror ()) (A₁.mirrorTurn a) (A₁.velocity a) 0 K.σ
        D₁ a γ₁ z₁)
  (m₂ :
    ∀ (a : Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal (k₂.mirror ()) (A₂.mirrorTurn a) (A₂.velocity a) 0 K.σ
        D₂ a γ₂ z₂)
  {E₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {E₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  (u₁ : PhyslibColdAtoms.Scattering.WayLasers E₁) (u₂ : PhyslibColdAtoms.Scattering.WayLasers E₂)
  {t t₁ lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : K.τ ≤ t) (t0 : 0 ≤ t₁)
  {s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (q₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l)
  (q₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l)
  (r₁ : PhyslibColdAtoms.Scattering.ShiftedWay E₁ D₁ (-t₁) 0 s₁ l)
  (r₂ : PhyslibColdAtoms.Scattering.ShiftedWay E₂ D₂ (-t₁) 0 s₂ l)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf : K.Wave A₁ A₂ D t lam e f)
  (off :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0)
  {ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (ψ - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)) ≤
      d)
  {y a :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hy : (PhyslibColdAtoms.Scattering.pairLasers E₁ E₂).Moves t (-t₁) 0 y)
  (ha : (PhyslibColdAtoms.Scattering.pairLasers (k₁.mirror ()) (k₂.mirror ())).Moves t 0 K.σ a)
  (ya : a 0 = y 0) (y0 : y (-t₁) = PhyslibColdAtoms.Scattering.extend ψ) :
  ∃ a₂ b₂',
    PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂' ∧
      a₂ 0 =
          PhyslibColdAtoms.Scattering.withPhases t₁ (PhyslibColdAtoms.Scattering.pairShift s₁ s₂)
            ψ ∧
        (∀ (c : Fin 2 × Fin 2),
            PhyslibColdAtoms.Scattering.Sloped (PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ c)
              0 K.σ K.mirrorAll) ∧
          PhyslibColdAtoms.Scattering.sizeOf₂
                (b₂' K.ρ₀ -
                  PhyslibColdAtoms.Scattering.branchSum
                    (fun c κ =>
                      t *
                        ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ +
                          (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ))
                    fun c =>
                    Pi.single c.2
                      ((PhyslibColdAtoms.Scattering.mult fun κ =>
                          PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ c.1 K.σ κ c.2 c.1)
                        (PhyslibColdAtoms.Scattering.withPhases t₁
                          (PhyslibColdAtoms.Scattering.pairShift s₁ s₂) f c.1))) ≤
              d + K.σ * (16 * K.a * K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t)) ∧
            PhyslibColdAtoms.Scattering.sizeOf₂
                (a K.σ - (γ₁ * γ₂) • PhyslibColdAtoms.Scattering.extend (a₂ K.σ)) ≤
              (z₁ + z₂ + 2 * l) * ∑ b, ‖f b‖ +
                (4 * d +
                  K.σ *
                    ((√↑(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) *
                      (8 * K.a * K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t))))
```

Hypotheses:

- `b₁ : K.Bound A₁`
- `b₂ : K.Bound A₂`
- `o : K.Ordered`
- `h₁ : K.Cover k₁ ()`
- `h₂ : K.Cover k₂ ()`
- `z0 : 0 ≤ z₁ + z₂`
- `g₁ : ‖γ₁‖ = 1`
- `g₂ : ‖γ₂‖ = 1`
- `m₁ : ∀ (a : Fin 2), PhyslibColdAtoms.Scattering.NearIdeal (k₁.mirror ()) (A₁.mirrorTurn a) (A₁.velocity a) 0 K.σ D₁ a γ₁ z₁`
- `m₂ : ∀ (a : Fin 2), PhyslibColdAtoms.Scattering.NearIdeal (k₂.mirror ()) (A₂.mirrorTurn a) (A₂.velocity a) 0 K.σ D₂ a γ₂ z₂`
- `u₁ : PhyslibColdAtoms.Scattering.WayLasers E₁`
- `u₂ : PhyslibColdAtoms.Scattering.WayLasers E₂`
- `ht : 0 < t`
- `hτ : K.τ ≤ t`
- `t0 : 0 ≤ t₁`
- `q₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l`
- `q₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l`
- `r₁ : PhyslibColdAtoms.Scattering.ShiftedWay E₁ D₁ (-t₁) 0 s₁ l`
- `r₂ : PhyslibColdAtoms.Scattering.ShiftedWay E₂ D₂ (-t₁) 0 s₂ l`
- `mD : MeasurableSet D`
- `hf : K.Wave A₁ A₂ D t lam e f`
- `off : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (ψ - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`
- `hy : (PhyslibColdAtoms.Scattering.pairLasers E₁ E₂).Moves t (-t₁) 0 y`
- `ha : (PhyslibColdAtoms.Scattering.pairLasers (k₁.mirror ()) (k₂.mirror ())).Moves t 0 K.σ a`
- `ya : a 0 = y 0`
- `y0 : y (-t₁) = PhyslibColdAtoms.Scattering.extend ψ`

### `PhyslibColdAtoms.Scattering.field_between_le`

**The second flight.** `X` is a state in the window, near the pair after ideal mirror pulses and a free flight.

```lean
theorem PhyslibColdAtoms.Scattering.field_between_le {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {M₁ N₁ F₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {M₂ N₂ F₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  (cE :
    ∀ (n : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      Measurable ((PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy n))
  (mE : ∀ (i : Fin 2 × Fin 2), Measurable ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i))
  (u₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a)
  (u₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a)
  (e₁ : PhyslibColdAtoms.Scattering.WayLasers F₁) (e₂ : PhyslibColdAtoms.Scattering.WayLasers F₂)
  {t σ ρ₀ ρ' l φ₁ φ₂ : ℝ} (hs : σ ≤ t + ρ₀) {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  {s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (q₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l)
  (q₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l)
  (r₁ : PhyslibColdAtoms.Scattering.ShiftedWay F₁ D₁ σ (t + ρ₀) s₁ l)
  (r₂ : PhyslibColdAtoms.Scattering.ShiftedWay F₂ D₂ σ (t + ρ₀) s₂ l)
  {a₂ b₂' :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂')
  {a c b :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hab : PhyslibColdAtoms.Scattering.WayPulses M₁ F₁ N₁ M₂ F₂ N₂ t (2 * t) σ ρ₀ ρ' a c b)
  {X :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hX :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ {κ | WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂} → ↑↑(X i) κ = 0)
  {γ₀ : ℂ} (g₀ : ‖γ₀‖ = 1) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (b ρ₀ -
        γ₀ •
          PhyslibColdAtoms.Scattering.extend
            (PhyslibColdAtoms.Scattering.withPhases (t + ρ₀ - σ)
              (PhyslibColdAtoms.Scattering.pairShift s₁ s₂) (b₂' ρ₀))) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (a σ - γ₀ • PhyslibColdAtoms.Scattering.extend (a₂ σ)) +
        2 * PhyslibColdAtoms.Scattering.sizeOf₂ (b₂' ρ₀ - X) +
      2 * l * ∑ i, ‖X i‖
```

Hypotheses:

- `cE : ∀ (n : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable ((PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy n)`
- `mE : ∀ (i : Fin 2 × Fin 2), Measurable ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i)`
- `u₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a`
- `u₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a`
- `e₁ : PhyslibColdAtoms.Scattering.WayLasers F₁`
- `e₂ : PhyslibColdAtoms.Scattering.WayLasers F₂`
- `hs : σ ≤ t + ρ₀`
- `q₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l`
- `q₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l`
- `r₁ : PhyslibColdAtoms.Scattering.ShiftedWay F₁ D₁ σ (t + ρ₀) s₁ l`
- `r₂ : PhyslibColdAtoms.Scattering.ShiftedWay F₂ D₂ σ (t + ρ₀) s₂ l`
- `h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂'`
- `hab : PhyslibColdAtoms.Scattering.WayPulses M₁ F₁ N₁ M₂ F₂ N₂ t (2 * t) σ ρ₀ ρ' a c b`
- `hX : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ {κ | WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂} → ↑↑(X i) κ = 0`
- `g₀ : ‖γ₀‖ = 1`

### `PhyslibColdAtoms.Scattering.paths_with_phases`

The sum over the paths of a pair, with the phases that the shifts give on each path.

```lean
theorem PhyslibColdAtoms.Scattering.paths_with_phases
  {θ :
    (Fin 2 × Fin 2) × Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  {P :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  (mP : ∀ (i : Fin 2 × Fin 2), Measurable (P i))
  {W :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
  {V :
    (Fin 2 × Fin 2) × Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
  (tW : ∀ (a i j : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Tame fun κ => W a κ i j)
  (tV :
    ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2) (i j : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.Tame fun κ => V c κ i j)
  (t₁ Δ : ℝ)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i : Fin 2 × Fin 2) :
  PhyslibColdAtoms.Scattering.branchSum θ
      (fun c =>
        PhyslibColdAtoms.Scattering.turned (V c)
          (Pi.single c.2
            ((PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph (-(Δ * P c.2 κ)))
              ((PhyslibColdAtoms.Scattering.mult fun κ => W c.1 κ c.2 c.1)
                (PhyslibColdAtoms.Scattering.withPhases t₁ P f c.1)))))
      i =
    ∑ c,
      (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ c κ))
        ((PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph (-(t₁ * P c.1 κ + Δ * P c.2 κ)))
          (PhyslibColdAtoms.Scattering.pathPart W V f i c))
```

Hypotheses:

- `mP : ∀ (i : Fin 2 × Fin 2), Measurable (P i)`
- `tW : ∀ (a i j : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Tame fun κ => W a κ i j`
- `tV : ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2) (i j : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Tame fun κ => V c κ i j`

### `PhyslibColdAtoms.Scattering.FlightNumbers.withShift`

**How much a pair can change over a small momentum**, when the shifts give it phases for the time `T`.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.withShift (K : PhyslibColdAtoms.Scattering.FlightNumbers)
  (lam l T t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def FlightNumbers.withShift (K : FlightNumbers) (lam l T t : ℝ) : ℝ := lam + T * (2 * l) * K.N / t
```

### `PhyslibColdAtoms.Scattering.field_total`

The sum of all errors.

```lean
theorem PhyslibColdAtoms.Scattering.field_total {K : PhyslibColdAtoms.Scattering.FlightNumbers}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (b₁ : K.Bound A) (o : K.Ordered) (N0 : 0 ≤ K.N)
  (V0 : 0 ≤ K.V) {t lam l t₁ Δ d : ℝ} (J : ℕ) (ht : 0 < t) (l0 : 0 ≤ l) (t0 : 0 ≤ t₁) (Δ0 : 0 ≤ Δ)
  (lam0 : 0 ≤ lam) (d0 : 0 ≤ d) (sA : 0 ≤ K.mirrorAll) (sB : 0 ≤ K.splitAll) :
  d + K.σ * (16 * K.a * K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t)) +
        (K.ρ₁ - K.ρ₀) *
          (64 * K.a *
            K.pulseRate K.splitAll (2 * t)
              (lam + t₁ * (2 * l) * K.N / t + (K.mirrorAll + Δ * (2 * l)) * K.N / (2 * t))) ≤
      K.nearCost J t (K.withShift lam l (t₁ + Δ) t) d ∧
    4 * d +
            K.σ *
              ((√↑J + 2) * (8 * K.a * K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t))) +
          2 * (d + K.σ * (16 * K.a * K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t))) +
        (2 * (d + K.σ * (16 * K.a * K.pulseRate K.mirrorAll t (lam + t₁ * (2 * l) * K.N / t))) +
          (K.ρ₁ - K.ρ₀) *
            ((√↑J + 2) *
              (32 * K.a *
                K.pulseRate K.splitAll (2 * t)
                  (lam + t₁ * (2 * l) * K.N / t + (K.mirrorAll + Δ * (2 * l)) * K.N / (2 * t))))) ≤
      2 * K.nearCost J t (K.withShift lam l (t₁ + Δ) t) d
```

Hypotheses:

- `b₁ : K.Bound A`
- `o : K.Ordered`
- `N0 : 0 ≤ K.N`
- `V0 : 0 ≤ K.V`
- `ht : 0 < t`
- `l0 : 0 ≤ l`
- `t0 : 0 ≤ t₁`
- `Δ0 : 0 ≤ Δ`
- `lam0 : 0 ≤ lam`
- `d0 : 0 ≤ d`
- `sA : 0 ≤ K.mirrorAll`
- `sB : 0 ≤ K.splitAll`

### `PhyslibColdAtoms.Scattering.FlightNumbers.Wave.path_steady`

A path after the mirror pulses and the second flight, seen from the splitting pulses.

```lean
theorem PhyslibColdAtoms.Scattering.FlightNumbers.Wave.path_steady
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {K : PhyslibColdAtoms.Scattering.FlightNumbers}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {t lam e l Δ : ℝ}
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (W : K.Wave A₁ A₂ D t lam e f) (ht : 0 < t)
  (sm :
    ∀ (j : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.Sloped (PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ j) 0 K.σ
        K.mirrorAll)
  (tm :
    ∀ (j i i' : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.Tame fun κ =>
        PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ j K.σ κ i i')
  {P :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  (mP : ∀ (i : Fin 2 × Fin 2), Measurable (P i))
  (sP :
    ∀ (i : Fin 2 × Fin 2)
      (κ κ' :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      |P i κ - P i κ'| ≤ 2 * l * ‖κ - κ'‖)
  (l0 : 0 ≤ l) (Δ0 : 0 ≤ Δ) (σ0 : 0 ≤ K.σ) (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2) :
  PhyslibColdAtoms.Scattering.Steady (2 * t) (lam + (K.mirrorAll + Δ * (2 * l)) * K.N / (2 * t))
    ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(Δ * P c.2 κ)))
      ((PhyslibColdAtoms.Scattering.mult fun κ =>
          PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ c.1 K.σ κ c.2 c.1)
        (f c.1)))
```

Hypotheses:

- `W : K.Wave A₁ A₂ D t lam e f`
- `ht : 0 < t`
- `sm : ∀ (j : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Sloped (PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ j) 0 K.σ K.mirrorAll`
- `tm : ∀ (j i i' : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Tame fun κ => PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ j K.σ κ i i'`
- `mP : ∀ (i : Fin 2 × Fin 2), Measurable (P i)`
- `sP : ∀ (i : Fin 2 × Fin 2) (κ κ' : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), |P i κ - P i κ'| ≤ 2 * l * ‖κ - κ'‖`
- `l0 : 0 ≤ l`
- `Δ0 : 0 ≤ Δ`
- `σ0 : 0 ≤ K.σ`

### `PhyslibColdAtoms.Scattering.flight_size_le`

The ideal pair stays as large as it was.

```lean
theorem PhyslibColdAtoms.Scattering.flight_size_le {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : K.Bound A₁) (b₂ : K.Bound A₂)
  (o : K.Ordered) {t t₁ Δ d φ₁ φ₂ : ℝ}
  {a₂ b₂' :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (flight : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂')
  {P :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  (mP : ∀ (i : Fin 2 × Fin 2), Measurable (P i))
  {f ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (a20 : a₂ 0 = PhyslibColdAtoms.Scattering.withPhases t₁ P ψ)
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (ψ - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)) ≤
      d)
  {y :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (my : (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).Moves (2 * t) K.ρ₀ K.ρ₁ y)
  (y0 : y K.ρ₀ = PhyslibColdAtoms.Scattering.withPhases Δ P (b₂' K.ρ₀)) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (y K.ρ₁) ≤ PhyslibColdAtoms.Scattering.sizeOf₂ f + d
```

Hypotheses:

- `b₁ : K.Bound A₁`
- `b₂ : K.Bound A₂`
- `o : K.Ordered`
- `flight : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂'`
- `mP : ∀ (i : Fin 2 × Fin 2), Measurable (P i)`
- `a20 : a₂ 0 = PhyslibColdAtoms.Scattering.withPhases t₁ P ψ`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (ψ - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`
- `my : (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).Moves (2 * t) K.ρ₀ K.ρ₁ y`
- `y0 : y K.ρ₀ = PhyslibColdAtoms.Scattering.withPhases Δ P (b₂' K.ρ₀)`

### `PhyslibColdAtoms.Scattering.field_last_le`

**The splitting pulses.** `x₂` is the ideal pair at their start, without the phases of the second flight, and `g` are its paths.

```lean
theorem PhyslibColdAtoms.Scattering.field_last_le {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B₂}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : K.Bound A₁) (b₂ : K.Bound A₂)
  (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ())
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {w₁ w₂ : ℝ} (w0 : 0 ≤ w₁ + w₂) {η₁ η₂ : ℂ}
  (e₁ : ‖η₁‖ = 1) (e₂ : ‖η₂‖ = 1) {t lam d φ₁ φ₂ : ℝ}
  (s₁ :
    ∀ (c : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal (k₁.split () φ₁) (A₁.splitTurn φ₁ c)
        (fun κ => (1 / 2) • (A₁.velocity c.1 κ + A₁.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₁ c.2 η₁ w₁)
  (s₂ :
    ∀ (c : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal (k₂.split () φ₂) (A₂.splitTurn φ₂ c)
        (fun κ => (1 / 2) • (A₂.velocity c.1 κ + A₂.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₂ c.2 η₂ w₂)
  (ht : 0 < t) (hτ : K.τ ≤ t)
  {P :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  (mP : ∀ (i : Fin 2 × Fin 2), Measurable (P i)) {Δ : ℝ}
  {g :
    (Fin 2 × Fin 2) × Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (gN : ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2), ‖g c‖ ≤ K.N)
  (gD :
    ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(g c) κ = 0)
  (gS :
    ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.Steady (2 * t) lam
        ((PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph (-(Δ * P c.2 κ)))
          (g c)))
  (gV :
    ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2) (k : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.Spread (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ k) K.V
        (g c))
  {x₂ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (x₂ -
          PhyslibColdAtoms.Scattering.branchSum
            (fun c κ =>
              t *
                ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ +
                  (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ))
            fun c => Pi.single c.2 (g c)) ≤
      d)
  {b :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (mb :
    (PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Moves (2 * t) K.ρ₀
      K.ρ₁ b)
  {γ : ℂ} (gg : ‖γ‖ = 1) :
  ∃ y,
    (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).Moves (2 * t) K.ρ₀ K.ρ₁ y ∧
      y K.ρ₀ = PhyslibColdAtoms.Scattering.withPhases Δ P x₂ ∧
        0 ≤ K.splitAll ∧
          PhyslibColdAtoms.Scattering.sizeOf₂
                (y K.ρ₁ -
                  PhyslibColdAtoms.Scattering.branchSum
                    (fun c κ =>
                      t *
                        ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ +
                          (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ))
                    fun c =>
                    PhyslibColdAtoms.Scattering.turned
                      (PhyslibColdAtoms.Scattering.pairSplitTurn A₁ A₂ φ₁ φ₂ c K.ρ₁)
                      (Pi.single c.2
                        ((PhyslibColdAtoms.Scattering.mult fun κ =>
                            PhyslibQuantumMechanics.Bragg.ph (-(Δ * P c.2 κ)))
                          (g c)))) ≤
              d + (K.ρ₁ - K.ρ₀) * (64 * K.a * K.pulseRate K.splitAll (2 * t) lam) ∧
            PhyslibColdAtoms.Scattering.sizeOf₂
                (b K.ρ₁ - (γ * (η₁ * η₂)) • PhyslibColdAtoms.Scattering.extend (y K.ρ₁)) ≤
              PhyslibColdAtoms.Scattering.sizeOf₂
                  (b K.ρ₀ -
                    γ •
                      PhyslibColdAtoms.Scattering.extend
                        (PhyslibColdAtoms.Scattering.withPhases Δ P x₂)) +
                ((w₁ + w₂) * ∑ c, ‖g c‖ +
                  (2 * d +
                    (K.ρ₁ - K.ρ₀) *
                      ((√↑(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) *
                        (32 * K.a * K.pulseRate K.splitAll (2 * t) lam))))
```

Hypotheses:

- `b₁ : K.Bound A₁`
- `b₂ : K.Bound A₂`
- `o : K.Ordered`
- `h₁ : K.Cover k₁ ()`
- `h₂ : K.Cover k₂ ()`
- `w0 : 0 ≤ w₁ + w₂`
- `e₁ : ‖η₁‖ = 1`
- `e₂ : ‖η₂‖ = 1`
- `s₁ : ∀ (c : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.NearIdeal (k₁.split () φ₁) (A₁.splitTurn φ₁ c) (fun κ => (1 / 2) • (A₁.velocity c.1 κ + A₁.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₁ c.2 η₁ w₁`
- `s₂ : ∀ (c : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.NearIdeal (k₂.split () φ₂) (A₂.splitTurn φ₂ c) (fun κ => (1 / 2) • (A₂.velocity c.1 κ + A₂.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₂ c.2 η₂ w₂`
- `ht : 0 < t`
- `hτ : K.τ ≤ t`
- `mP : ∀ (i : Fin 2 × Fin 2), Measurable (P i)`
- `gN : ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2), ‖g c‖ ≤ K.N`
- `gD : ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(g c) κ = 0`
- `gS : ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Steady (2 * t) lam ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(Δ * P c.2 κ))) (g c))`
- `gV : ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2) (k : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Spread (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ k) K.V (g c)`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (x₂ - PhyslibColdAtoms.Scattering.branchSum (fun c κ => t * ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ + (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ)) fun c => Pi.single c.2 (g c)) ≤ d`
- `mb : (PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Moves (2 * t) K.ρ₀ K.ρ₁ b`
- `gg : ‖γ‖ = 1`

### `PhyslibColdAtoms.Scattering.field_flight_le`

**Both pulses for a pair that feels the field at all times.** The pair ends within `Z ‖f‖` of a state `y` of the two ideal momenta, up to a phase `γ`. `y` is the sum over the paths of the pair, and each path has the phase that the shifts give it on both flights. The rest falls like `1/t`, as long as the shift `l` is small: `l` doesn't
come with the time `t`.

```lean
theorem PhyslibColdAtoms.Scattering.field_flight_le {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B₂}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : K.Bound A₁) (b₂ : K.Bound A₂)
  (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ())
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {z₁ z₂ w₁ w₂ l : ℝ} (z0 : 0 ≤ z₁ + z₂)
  (w0 : 0 ≤ w₁ + w₂) (i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁) (i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂)
  {E₁ F₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {E₂ F₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  (u₁ : PhyslibColdAtoms.Scattering.WayLasers E₁) (u₂ : PhyslibColdAtoms.Scattering.WayLasers E₂)
  (v₁ : PhyslibColdAtoms.Scattering.WayLasers F₁) (v₂ : PhyslibColdAtoms.Scattering.WayLasers F₂)
  {t t₁ lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : K.τ ≤ t) (t0 : 0 ≤ t₁)
  {s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (q₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l)
  (q₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l)
  (r₁ : PhyslibColdAtoms.Scattering.ShiftedWay E₁ D₁ (-t₁) 0 s₁ l)
  (r₂ : PhyslibColdAtoms.Scattering.ShiftedWay E₂ D₂ (-t₁) 0 s₂ l)
  (r₁' : PhyslibColdAtoms.Scattering.ShiftedWay F₁ D₁ K.σ (t + K.ρ₀) s₁ l)
  (r₂' : PhyslibColdAtoms.Scattering.ShiftedWay F₂ D₂ K.σ (t + K.ρ₀) s₂ l)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf : K.Wave A₁ A₂ D t lam e f)
  (off :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0)
  {ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (ψ - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)) ≤
      d)
  {x a c b :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (fly :
    PhyslibColdAtoms.Scattering.FieldPulses E₁ (k₁.mirror ()) F₁ (k₁.split () φ₁) E₂ (k₂.mirror ())
      F₂ (k₂.split () φ₂) t (2 * t) t₁ K.σ K.ρ₀ K.ρ₁ x a c b)
  (begins : x (-t₁) = PhyslibColdAtoms.Scattering.extend ψ) :
  ∃ γ y,
    ‖γ‖ = 1 ∧
      PhyslibColdAtoms.Scattering.sizeOf₂ y ≤ PhyslibColdAtoms.Scattering.sizeOf₂ f + d ∧
        PhyslibColdAtoms.Scattering.sizeOf₂ (b K.ρ₁ - γ • PhyslibColdAtoms.Scattering.extend y) ≤
            (2 * (z₁ + z₂) + 4 * (w₁ + w₂) + 12 * l) * PhyslibColdAtoms.Scattering.sizeOf₂ f +
              2 *
                K.nearCost (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) t
                  (K.withShift lam l (t₁ + (t + K.ρ₀ - K.σ)) t) d ∧
          PhyslibColdAtoms.Scattering.sizeOf₂
              (y - fun i =>
                ∑ c,
                  (PhyslibColdAtoms.Scattering.mult fun κ =>
                      PhyslibQuantumMechanics.Bragg.ph
                        (-(t *
                            ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ +
                              (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ))))
                    ((PhyslibColdAtoms.Scattering.mult fun κ =>
                        PhyslibQuantumMechanics.Bragg.ph
                          (-(t₁ * PhyslibColdAtoms.Scattering.pairShift s₁ s₂ c.1 κ +
                              (t + K.ρ₀ - K.σ) *
                                PhyslibColdAtoms.Scattering.pairShift s₁ s₂ c.2 κ)))
                      (PhyslibColdAtoms.Scattering.pathPart
                        (fun j => PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ j K.σ)
                        (fun c => PhyslibColdAtoms.Scattering.pairSplitTurn A₁ A₂ φ₁ φ₂ c K.ρ₁) f i
                        c))) ≤
            K.nearCost (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) t
              (K.withShift lam l (t₁ + (t + K.ρ₀ - K.σ)) t) d
```

Hypotheses:

- `b₁ : K.Bound A₁`
- `b₂ : K.Bound A₂`
- `o : K.Ordered`
- `h₁ : K.Cover k₁ ()`
- `h₂ : K.Cover k₂ ()`
- `z0 : 0 ≤ z₁ + z₂`
- `w0 : 0 ≤ w₁ + w₂`
- `i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁`
- `i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂`
- `u₁ : PhyslibColdAtoms.Scattering.WayLasers E₁`
- `u₂ : PhyslibColdAtoms.Scattering.WayLasers E₂`
- `v₁ : PhyslibColdAtoms.Scattering.WayLasers F₁`
- `v₂ : PhyslibColdAtoms.Scattering.WayLasers F₂`
- `ht : 0 < t`
- `hτ : K.τ ≤ t`
- `t0 : 0 ≤ t₁`
- `q₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l`
- `q₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l`
- `r₁ : PhyslibColdAtoms.Scattering.ShiftedWay E₁ D₁ (-t₁) 0 s₁ l`
- `r₂ : PhyslibColdAtoms.Scattering.ShiftedWay E₂ D₂ (-t₁) 0 s₂ l`
- `r₁' : PhyslibColdAtoms.Scattering.ShiftedWay F₁ D₁ K.σ (t + K.ρ₀) s₁ l`
- `r₂' : PhyslibColdAtoms.Scattering.ShiftedWay F₂ D₂ K.σ (t + K.ρ₀) s₂ l`
- `mD : MeasurableSet D`
- `hf : K.Wave A₁ A₂ D t lam e f`
- `off : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (ψ - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`
- `fly : PhyslibColdAtoms.Scattering.FieldPulses E₁ (k₁.mirror ()) F₁ (k₁.split () φ₁) E₂ (k₂.mirror ()) F₂ (k₂.split () φ₂) t (2 * t) t₁ K.σ K.ρ₀ K.ρ₁ x a c b`
- `begins : x (-t₁) = PhyslibColdAtoms.Scattering.extend ψ`
