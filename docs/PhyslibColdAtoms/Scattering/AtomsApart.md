# What is done to one atom of a pair commutes with what is done to the other

Module `PhyslibColdAtoms.Scattering.AtomsApart`, source [`PhyslibColdAtoms/Scattering/AtomsApart.lean`](../../../PhyslibColdAtoms/Scattering/AtomsApart.lean).

## Overview

The place of the first atom commutes with the momentum of the second one. For the operators `atPlace` this needs a proof: the spread of the places of one atom doesn't change when the packet gets a phase that
depends on the momentum of the other atom alone.

## Key results

* `atPlace_mult_comm` : **the place of one atom commutes with the momentum of the other.**

## Hypotheses

Bounded functions of the place, and phases that are measurable functions of the momentum.

### `PhyslibColdAtoms.Scattering.placeSpread`

How the places `p x` of a packet are spread.

```lean
def PhyslibColdAtoms.Scattering.placeSpread.{u_1, u_2} {S : Type u_1} {S₁ : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [MeasurableSpace S₁] (p : S → S₁) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  MeasureTheory.Measure S₁
```

Definition:

```lean
noncomputable def placeSpread (p : S → S₁) (f : Packet S) : Measure S₁ := (volume.withDensity fun x => ENNReal.ofReal (‖inSpace f x‖ ^ 2)).map p
```

### `PhyslibColdAtoms.Scattering.isFinite_spread`

```lean
theorem PhyslibColdAtoms.Scattering.isFinite_spread.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  MeasureTheory.IsFiniteMeasure
    (MeasureTheory.volume.withDensity fun x =>
      ENNReal.ofReal (‖↑↑(PhyslibColdAtoms.Scattering.inSpace f) x‖ ^ 2))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.integral_placeSpread`

```lean
theorem PhyslibColdAtoms.Scattering.integral_placeSpread.{u_1, u_2} {S : Type u_1} {S₁ : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [MeasurableSpace S₁] {p : S → S₁} (mp : Measurable p)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) {g : S₁ → ℂ}
  (hg : PhyslibColdAtoms.Scattering.Tame g) :
  ∫ (y : S₁), g y ∂PhyslibColdAtoms.Scattering.placeSpread p f =
    ∫ (x : S),
      g (p x) *
        ((starRingEnd ℂ) (↑↑(PhyslibColdAtoms.Scattering.inSpace f) x) *
          ↑↑(PhyslibColdAtoms.Scattering.inSpace f) x)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mp : Measurable p`
- `hg : PhyslibColdAtoms.Scattering.Tame g`

### `PhyslibColdAtoms.Scattering.placeSpread_phase`

**A phase that the shifts don't see leaves the spread of the places alone.** `q` is the transpose of `p`, so a shift of the momentum by `q η` belongs to the places `p x`.

```lean
theorem PhyslibColdAtoms.Scattering.placeSpread_phase.{u_1, u_2} {S : Type u_1} {S₁ : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [MeasurableSpace S₁] [BorelSpace S₁] {p : S → S₁} (mp : Measurable p) {q : S₁ → S}
  (hpq : ∀ (η : S₁) (x : S), inner ℝ (q η) x = inner ℝ η (p x)) {Θ : S → ℝ} (mΘ : Measurable Θ)
  (hΘ : ∀ (η : S₁) (κ : S), Θ (κ - (2 * Real.pi)⁻¹ • q η) = Θ κ)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.placeSpread p
      ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (Θ κ)) f) =
    PhyslibColdAtoms.Scattering.placeSpread p f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `mp : Measurable p`
- `hpq : ∀ (η : S₁) (x : S), inner ℝ (q η) x = inner ℝ η (p x)`
- `mΘ : Measurable Θ`
- `hΘ : ∀ (η : S₁) (κ : S), Θ (κ - (2 * Real.pi)⁻¹ • q η) = Θ κ`

### `PhyslibColdAtoms.Scattering.atPlace_mult_comm`

**The place of one atom commutes with the momentum of the other**, for phases of the momentum.

```lean
theorem PhyslibColdAtoms.Scattering.atPlace_mult_comm.{u_1, u_2} {S : Type u_1} {S₁ : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [MeasurableSpace S₁] [BorelSpace S₁] {p : S → S₁} (cp : Continuous p)
  (hp : ∀ (a : ℝ) (x : S), p (a • x) = a • p x) {q : S₁ → S}
  (hpq : ∀ (η : S₁) (x : S), inner ℝ (q η) x = inner ℝ η (p x)) {Θ : S → ℝ} (mΘ : Measurable Θ)
  (hΘ : ∀ (η : S₁) (κ : S), Θ (κ - (2 * Real.pi)⁻¹ • q η) = Θ κ) {g : S₁ → ℂ}
  (hg : PhyslibColdAtoms.Scattering.Tame g) (T : ℝ) :
  Commute (PhyslibColdAtoms.Scattering.atPlace (fun x => g (p x)) T)
    (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (Θ κ))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `cp : Continuous p`
- `hp : ∀ (a : ℝ) (x : S), p (a • x) = a • p x`
- `hpq : ∀ (η : S₁) (x : S), inner ℝ (q η) x = inner ℝ η (p x)`
- `mΘ : Measurable Θ`
- `hΘ : ∀ (η : S₁) (κ : S), Θ (κ - (2 * Real.pi)⁻¹ • q η) = Θ κ`
- `hg : PhyslibColdAtoms.Scattering.Tame g`
