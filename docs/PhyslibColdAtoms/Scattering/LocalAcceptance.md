# Local momentum windows and uncertainty in total momentum

Module `PhyslibColdAtoms.Scattering.LocalAcceptance`, source [`PhyslibColdAtoms/Scattering/LocalAcceptance.lean`](../../../PhyslibColdAtoms/Scattering/LocalAcceptance.lean).

## Overview

Both stations use the same two windows and a reference total momentum `P₀` chosen in
advance. Each station infers the relative momentum from its own atom. When the actual
total momentum is `P`, the two inferred momenta differ by exactly `P - P₀`, whatever
the mass ratio. Only a crossing of a window boundary can cause the flags to disagree.

## Key results

* `TwoMasses.acceptA_split` and `TwoMasses.acceptB_split` recover the same union
  of windows when the total momentum is known.
* `TwoMasses.oneSided_mass_le` bounds the mass of pairs admitted on just one side
  by `B (π / 48) ‖P - P₀‖` for a relative momentum density bounded above by `B`.
* `TwoMasses.mean_oneSided_mass_le` replaces the error in total momentum by its
  mean norm. No independence of total and relative momenta is needed.

## Hypotheses

The windows are open balls of radius `1/32` about the two transverse momenta.
The mass bound applies at each fixed total momentum, with a probability
interpretation for a normalised nonnegative conditional density. The mean bound
needs jointly measurable densities, a uniform bound and finite mean drift. A flag only
distinguishes the union from its complement. The bound concerns neither detector
losses nor the coherence of modes admitted on both sides.

### `PhyslibColdAtoms.Scattering.transverseWindows`

One flag for the union, without resolving which ball contains the momentum.

```lean
def PhyslibColdAtoms.Scattering.transverseWindows : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def transverseWindows : Set Space3 :=
  transverseRegion ∪ swapTransverse '' transverseRegion
```

### `PhyslibColdAtoms.Scattering.measurableSet_transverseWindows`

The union is measurable, so its full weight can be counted before detection.

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_transverseWindows :
  MeasurableSet PhyslibColdAtoms.Scattering.transverseWindows
```

### `PhyslibColdAtoms.Scattering.edgeArea_ball`

Removing the boundary of a ball leaves the volume of every crossing set unchanged.

```lean
theorem PhyslibColdAtoms.Scattering.edgeArea_ball (c : PhyslibColdAtoms.Scattering.Space3) {r : ℝ}
  (hr : 0 ≤ r) :
  PhyslibColdAtoms.Scattering.EdgeArea (Metric.ball c r)
    (8 * r ^ 2 * PhyslibColdAtoms.Scattering.unitBall)
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.Scattering.EdgeArea.union`

Crossing the union requires crossing at least one of the two edges.

```lean
theorem PhyslibColdAtoms.Scattering.EdgeArea.union {D E : Set PhyslibColdAtoms.Scattering.Space3} {β γ : ℝ}
  (hD : PhyslibColdAtoms.Scattering.EdgeArea D β) (hE : PhyslibColdAtoms.Scattering.EdgeArea E γ)
  (hβ : 0 ≤ β) (hγ : 0 ≤ γ) : PhyslibColdAtoms.Scattering.EdgeArea (D ∪ E) (β + γ)
```

Hypotheses:

- `hD : PhyslibColdAtoms.Scattering.EdgeArea D β`
- `hE : PhyslibColdAtoms.Scattering.EdgeArea E γ`
- `hβ : 0 ≤ β`
- `hγ : 0 ≤ γ`

### `PhyslibColdAtoms.Scattering.edgeArea_transverseWindows`

The sum of the two open-ball bounds is `π/48` in the shell beam's units.

```lean
theorem PhyslibColdAtoms.Scattering.edgeArea_transverseWindows :
  PhyslibColdAtoms.Scattering.EdgeArea PhyslibColdAtoms.Scattering.transverseWindows (Real.pi / 48)
```

### `PhyslibColdAtoms.Scattering.TwoMasses.acceptA`

Alice uses her own momentum and the agreed total momentum.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.acceptA (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ p₁ : PhyslibColdAtoms.Scattering.Space3) : Prop
```

Definition:

```lean
def acceptA (P₀ p₁ : Space3) : Prop := p₁ - M.μ₁ • P₀ ∈ transverseWindows
```

### `PhyslibColdAtoms.Scattering.TwoMasses.acceptB`

Bob uses his own momentum and the same agreed total momentum.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.acceptB (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ p₂ : PhyslibColdAtoms.Scattering.Space3) : Prop
```

Definition:

```lean
def acceptB (P₀ p₂ : Space3) : Prop := M.μ₂ • P₀ - p₂ ∈ transverseWindows
```

### `PhyslibColdAtoms.Scattering.TwoMasses.acceptA_split`

At the agreed total momentum Alice's test is exactly the relative momentum test.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.acceptA_split (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P k : PhyslibColdAtoms.Scattering.Space3) :
  M.acceptA P (M.split (P, k)).1 ↔ k ∈ PhyslibColdAtoms.Scattering.transverseWindows
```

### `PhyslibColdAtoms.Scattering.TwoMasses.acceptB_split`

At the agreed total momentum Bob's test is exactly the relative momentum test.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.acceptB_split (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P k : PhyslibColdAtoms.Scattering.Space3) :
  M.acceptB P (M.split (P, k)).2 ↔ k ∈ PhyslibColdAtoms.Scattering.transverseWindows
```

### `PhyslibColdAtoms.Scattering.TwoMasses.oneSided`

Relative momenta for which precisely one station admits its atom.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.oneSided (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ P : PhyslibColdAtoms.Scattering.Space3) : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def oneSided (P₀ P : Space3) : Set Space3 :=
  {k | ¬(M.acceptA P₀ (M.split (P, k)).1 ↔ M.acceptB P₀ (M.split (P, k)).2)}
```

### `PhyslibColdAtoms.Scattering.TwoMasses.oneSided_self`

At a known total momentum there are no one-sided admissions.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.oneSided_self (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P : PhyslibColdAtoms.Scattering.Space3) : M.oneSided P P = ∅
```

### `PhyslibColdAtoms.Scattering.TwoMasses.oneSided_eq`

In Bob's inferred coordinates Alice's window test is shifted by `P - P₀`.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.oneSided_eq (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ P : PhyslibColdAtoms.Scattering.Space3) :
  M.oneSided P₀ P =
    (fun k => k + M.μ₂ • (P₀ - P)) ⁻¹'
      {x |
        ¬(x + (P - P₀) ∈ PhyslibColdAtoms.Scattering.transverseWindows ↔
            x ∈ PhyslibColdAtoms.Scattering.transverseWindows)}
```

### `PhyslibColdAtoms.Scattering.TwoMasses.measurableSet_oneSided`

The disagreement event is measurable for each actual momentum.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.measurableSet_oneSided
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ P : PhyslibColdAtoms.Scattering.Space3) :
  MeasurableSet (M.oneSided P₀ P)
```

### `PhyslibColdAtoms.Scattering.TwoMasses.oneSided_volume_le`

The set of disagreements grows at most linearly with the total momentum error.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.oneSided_volume_le (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ P : PhyslibColdAtoms.Scattering.Space3) :
  MeasureTheory.volume (M.oneSided P₀ P) ≤ ENNReal.ofReal (Real.pi / 48 * ‖P - P₀‖)
```

### `PhyslibColdAtoms.Scattering.TwoMasses.oneSided_mass_le`

At fixed total momentum a bound on the relative momentum density controls the
mass admitted by just one station.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.oneSided_mass_le (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ P : PhyslibColdAtoms.Scattering.Space3) {ρ : PhyslibColdAtoms.Scattering.Space3 → ℝ} {B : ℝ}
  (hρ : MeasureTheory.Integrable ρ MeasureTheory.volume)
  (hb : ∀ᵐ (k : PhyslibColdAtoms.Scattering.Space3), ρ k ≤ B) (hB : 0 ≤ B) :
  ∫ (k : PhyslibColdAtoms.Scattering.Space3) in M.oneSided P₀ P, ρ k ≤ B * (Real.pi / 48) * ‖P - P₀‖
```

Hypotheses:

- `hρ : MeasureTheory.Integrable ρ MeasureTheory.volume`
- `hb : ∀ᵐ (k : PhyslibColdAtoms.Scattering.Space3), ρ k ≤ B`
- `hB : 0 ≤ B`

### `PhyslibColdAtoms.Scattering.TwoMasses.stronglyMeasurable_oneSided_mass`

The mass admitted on just one side depends measurably on the total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.stronglyMeasurable_oneSided_mass
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ : PhyslibColdAtoms.Scattering.Space3)
  {ρ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hm : Measurable (Function.uncurry ρ)) :
  MeasureTheory.StronglyMeasurable fun P =>
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in M.oneSided P₀ P, ρ P k
```

Hypotheses:

- `hm : Measurable (Function.uncurry ρ)`

### `PhyslibColdAtoms.Scattering.TwoMasses.integrable_oneSided_mass`

Finite mean drift and a uniform bound on the conditional densities suffice for
integrability of the mass admitted by just one station.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.integrable_oneSided_mass
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3}
  {ρ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℝ} {B : ℝ}
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (hm : Measurable (Function.uncurry ρ))
  (hi :
    ∀ᵐ (P : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      MeasureTheory.Integrable (ρ P) MeasureTheory.volume)
  (hb :
    ∀ᵐ (P : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      ∀ᵐ (k : PhyslibColdAtoms.Scattering.Space3), 0 ≤ ρ P k ∧ ρ P k ≤ B)
  (hB : 0 ≤ B) (hd : MeasureTheory.Integrable (fun P => ‖P - P₀‖) ν) :
  MeasureTheory.Integrable
    (fun P => ∫ (k : PhyslibColdAtoms.Scattering.Space3) in M.oneSided P₀ P, ρ P k) ν
```

Hypotheses:

- `hm : Measurable (Function.uncurry ρ)`
- `hi : ∀ᵐ (P : PhyslibColdAtoms.Scattering.Space3) ∂ν, MeasureTheory.Integrable (ρ P) MeasureTheory.volume`
- `hb : ∀ᵐ (P : PhyslibColdAtoms.Scattering.Space3) ∂ν, ∀ᵐ (k : PhyslibColdAtoms.Scattering.Space3), 0 ≤ ρ P k ∧ ρ P k ≤ B`
- `hB : 0 ≤ B`
- `hd : MeasureTheory.Integrable (fun P => ‖P - P₀‖) ν`

### `PhyslibColdAtoms.Scattering.TwoMasses.mean_oneSided_mass_le`

For a distribution of total momentum, the mean disagreement mass is at most
`B π/48` times the mean distance from the agreed total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.mean_oneSided_mass_le
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3}
  {ρ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℝ} {B : ℝ}
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (hm : Measurable (Function.uncurry ρ))
  (hi :
    ∀ᵐ (P : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      MeasureTheory.Integrable (ρ P) MeasureTheory.volume)
  (hb :
    ∀ᵐ (P : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      ∀ᵐ (k : PhyslibColdAtoms.Scattering.Space3), 0 ≤ ρ P k ∧ ρ P k ≤ B)
  (hB : 0 ≤ B) (hd : MeasureTheory.Integrable (fun P => ‖P - P₀‖) ν) :
  ∫ (P : PhyslibColdAtoms.Scattering.Space3),
      ∫ (k : PhyslibColdAtoms.Scattering.Space3) in M.oneSided P₀ P, ρ P k ∂ν ≤
    B * (Real.pi / 48) * ∫ (P : PhyslibColdAtoms.Scattering.Space3), ‖P - P₀‖ ∂ν
```

Hypotheses:

- `hm : Measurable (Function.uncurry ρ)`
- `hi : ∀ᵐ (P : PhyslibColdAtoms.Scattering.Space3) ∂ν, MeasureTheory.Integrable (ρ P) MeasureTheory.volume`
- `hb : ∀ᵐ (P : PhyslibColdAtoms.Scattering.Space3) ∂ν, ∀ᵐ (k : PhyslibColdAtoms.Scattering.Space3), 0 ≤ ρ P k ∧ ρ P k ≤ B`
- `hB : 0 ≤ B`
- `hd : MeasureTheory.Integrable (fun P => ‖P - P₀‖) ν`
