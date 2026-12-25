# The momenta of both atoms after the pulses

Module `PhyslibColdAtoms.Scattering.PulsedLaw`, source [`PhyslibColdAtoms/Scattering/PulsedLaw.lean`](../../../PhyslibColdAtoms/Scattering/PulsedLaw.lean).

## Overview

The pulses act on each atom by itself. They mix its momenta `p + κ` and `p' + κ` for `κ` in some region, and leave every other momentum as
it is. The missed parts of an atom end up in two other places (`Branches`), and the counts of the three places add up. So the wave of the pair after the pulses is
known at all momenta and places, and with it where each atom is found, also when its partner is not among the selected ones.

## Key results

* `afterPulses`, `lintegral_afterPulses` : the pulses of one atom at all its momenta; **they keep the number of atoms**.
* `pairAfter`, `afterDensity`, `lintegral_pairAfter`, `momentumLaw` : the pair after the pulses, and the distribution of its two momenta.
* `law_outcome` : the four outcomes in the selected momenta.
* `trueShare_eq`, `accidentalShare_pairAfter` : **neither the number of selected pairs nor the one of accidental coincidences depends on
  the pulses**.
* `exists_joint_version` : a family of waves that is continuous in the mean square has a version that can be measured in both variables.

## Hypotheses

A laser couples each momentum of an atom to one other momentum, and the two selected regions of an atom don't overlap (`Apart`). Parts of an atom in different places
don't interfere.

## A. The pulses on all momenta of one atom

### `PhyslibColdAtoms.Scattering.afterPulses`

**What the pulses do to the wave of one atom at all its momenta**, for each place `m` of the atom at the end. An atom in `p + κ` or `p' + κ` with `κ` in the set
`A` meets the pulses `U κ`, and every other momentum stays as it is, in the place `0`.

```lean
def PhyslibColdAtoms.Scattering.afterPulses
  (U : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (A : Set PhyslibColdAtoms.Scattering.Space3)
  (f : PhyslibColdAtoms.Scattering.Space3 → ℂ) (m : Fin 3)
  (k : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def afterPulses (U : Space3 → Branches) (p p' : Space3) (A : Set Space3) (f : Space3 → ℂ) (m : Fin 3) (k : Space3) : ℂ :=
  open Classical in
  if k - p ∈ A then U (k - p) m 0 0 * f k + U (k - p) m 0 1 * f (p' + (k - p))
  else if k - p' ∈ A then U (k - p') m 1 0 * f (p + (k - p')) + U (k - p') m 1 1 * f k else if m = 0 then f k else 0
```

### `PhyslibColdAtoms.Scattering.afterPulses_first`

```lean
theorem PhyslibColdAtoms.Scattering.afterPulses_first
  {U : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A : Set PhyslibColdAtoms.Scattering.Space3}
  (f : PhyslibColdAtoms.Scattering.Space3 → ℂ) (m : Fin 3) {κ : PhyslibColdAtoms.Scattering.Space3}
  (hκ : κ ∈ A) :
  PhyslibColdAtoms.Scattering.afterPulses U p p' A f m (p + κ) =
    U κ m 0 0 * f (p + κ) + U κ m 0 1 * f (p' + κ)
```

Hypotheses:

- `hκ : κ ∈ A`

### `PhyslibColdAtoms.Scattering.Apart`

The two selected regions of momenta don't overlap.

```lean
def PhyslibColdAtoms.Scattering.Apart (p p' : PhyslibColdAtoms.Scattering.Space3)
  (A : Set PhyslibColdAtoms.Scattering.Space3) : Prop
```

Definition:

```lean
def Apart (p p' : Space3) (A : Set Space3) : Prop := ∀ κ ∈ A, p' + κ - p ∉ A
```

### `PhyslibColdAtoms.Scattering.afterPulses_second`

```lean
theorem PhyslibColdAtoms.Scattering.afterPulses_second
  {U : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A : Set PhyslibColdAtoms.Scattering.Space3}
  (hA : PhyslibColdAtoms.Scattering.Apart p p' A) (f : PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (m : Fin 3) {κ : PhyslibColdAtoms.Scattering.Space3} (hκ : κ ∈ A) :
  PhyslibColdAtoms.Scattering.afterPulses U p p' A f m (p' + κ) =
    U κ m 1 0 * f (p + κ) + U κ m 1 1 * f (p' + κ)
```

Hypotheses:

- `hA : PhyslibColdAtoms.Scattering.Apart p p' A`
- `hκ : κ ∈ A`

### `PhyslibColdAtoms.Scattering.enorm_sq_eq`

```lean
theorem PhyslibColdAtoms.Scattering.enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2)
```

### `PhyslibColdAtoms.Scattering.enorm_sq_complete`

The pulses keep the number of atoms of the two momenta together, all places counted.

```lean
theorem PhyslibColdAtoms.Scattering.enorm_sq_complete {V : PhyslibColdAtoms.Scattering.Branches}
  (hV : V.Complete) (a b : ℂ) :
  ∑ m, ‖V m 0 0 * a + V m 0 1 * b‖ₑ ^ 2 + ∑ m, ‖V m 1 0 * a + V m 1 1 * b‖ₑ ^ 2 =
    ‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2
```

Hypotheses:

- `hV : V.Complete`

### `PhyslibColdAtoms.Scattering.measurable_afterPulses`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_afterPulses.{u_1}
  {U : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A : Set PhyslibColdAtoms.Scattering.Space3}
  {Λ : Type u_1} [MeasurableSpace Λ]
  (mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j) (mA : MeasurableSet A)
  {f : Λ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (hf : Measurable (Function.uncurry f))
  (m : Fin 3) :
  Measurable (Function.uncurry fun a => PhyslibColdAtoms.Scattering.afterPulses U p p' A (f a) m)
```

Hypotheses:

- `mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j`
- `mA : MeasurableSet A`
- `hf : Measurable (Function.uncurry f)`

### `PhyslibColdAtoms.Scattering.lintegral_afterPulses`

**The pulses keep the number of atoms**, all momenta and places together.

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_afterPulses
  {U : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A : Set PhyslibColdAtoms.Scattering.Space3}
  (hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete)
  (mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j) (mA : MeasurableSet A)
  (hA : PhyslibColdAtoms.Scattering.Apart p p' A) {f : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : Measurable f) :
  ∫⁻ (k : PhyslibColdAtoms.Scattering.Space3),
      ∑ m, ‖PhyslibColdAtoms.Scattering.afterPulses U p p' A f m k‖ₑ ^ 2 =
    ∫⁻ (k : PhyslibColdAtoms.Scattering.Space3), ‖f k‖ₑ ^ 2
```

Hypotheses:

- `hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete`
- `mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j`
- `mA : MeasurableSet A`
- `hA : PhyslibColdAtoms.Scattering.Apart p p' A`
- `hf : Measurable f`

## B. A family of waves as one function

### `PhyslibColdAtoms.Scattering.exists_joint_version`

**A family of waves that is continuous in the mean square has a version that can be measured in both variables together.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_joint_version
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) :
  ∃ G,
    Measurable (Function.uncurry G) ∧
      ∀ (P : PhyslibColdAtoms.Scattering.Space3), G P =ᵐ[MeasureTheory.volume] ↑↑(F P)
```

Hypotheses:

- `hF : Continuous F`

## C. The pair after the pulses of both atoms

### `PhyslibColdAtoms.Scattering.pairAfter`

The wave of a pair after the pulses `U` of the first and `V` of the second atom, in the momenta of both, with the first atom in the place `m` and the second
in the place `l`. The first atom is near `p` or `p'`, the second near `-p` or `-p'`.

```lean
def PhyslibColdAtoms.Scattering.pairAfter
  (U V : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (A B : Set PhyslibColdAtoms.Scattering.Space3)
  (Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ) (m l : Fin 3)
  (k₁ k₂ : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def pairAfter (U V : Space3 → Branches) (p p' : Space3) (A B : Set Space3) (Φ : Space3 → Space3 → ℂ) (m l : Fin 3)
    (k₁ k₂ : Space3) : ℂ := afterPulses U p p' A (fun a => afterPulses V (-p) (-p') B (Φ a) l k₂) m k₁
```

### `PhyslibColdAtoms.Scattering.density`

The density of the momenta of both atoms for the wave `Φ`.

```lean
def PhyslibColdAtoms.Scattering.density
  (Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (k₁ k₂ : PhyslibColdAtoms.Scattering.Space3) : ENNReal
```

Definition:

```lean
noncomputable def density (Φ : Space3 → Space3 → ℂ) (k₁ k₂ : Space3) : ℝ≥0∞ := ‖Φ k₁ k₂‖ₑ ^ 2
```

### `PhyslibColdAtoms.Scattering.afterDensity`

**The density of the momenta after the pulses**, wherever the atoms are.

```lean
def PhyslibColdAtoms.Scattering.afterDensity
  (U V : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (A B : Set PhyslibColdAtoms.Scattering.Space3)
  (Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (k₁ k₂ : PhyslibColdAtoms.Scattering.Space3) : ENNReal
```

Definition:

```lean
noncomputable def afterDensity (U V : Space3 → Branches) (p p' : Space3) (A B : Set Space3) (Φ : Space3 → Space3 → ℂ) (k₁ k₂ : Space3) : ℝ≥0∞ :=
  ∑ m, ∑ l, ‖pairAfter U V p p' A B Φ m l k₁ k₂‖ₑ ^ 2
```

### `PhyslibColdAtoms.Scattering.momentumLaw`

**Where the two atoms of a pair are found**, if the density of their two momenta is `d`.

```lean
def PhyslibColdAtoms.Scattering.momentumLaw
  (d : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ENNReal) :
  MeasureTheory.Measure (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)
```

Definition:

```lean
noncomputable def momentumLaw (d : Space3 → Space3 → ℝ≥0∞) : Measure (Space3 × Space3) :=
  (∫⁻ y : Space3 × Space3, d y.1 y.2)⁻¹ • (volume : Measure (Space3 × Space3)).withDensity fun y => d y.1 y.2
```

### `PhyslibColdAtoms.Scattering.site`

The two momenta `p`, `p'`.

```lean
def PhyslibColdAtoms.Scattering.site (p p' : PhyslibColdAtoms.Scattering.Space3) :
  Fin 2 → PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def site (p p' : Space3) : Fin 2 → Space3 := ![p, p']
```

### `PhyslibColdAtoms.Scattering.outcomeSet`

The first atom comes out near `p` (`i = 0`) or `p'` (`i = 1`), the second near `-p` or `-p'`, with offsets in `D`.

```lean
def PhyslibColdAtoms.Scattering.outcomeSet (p p' : PhyslibColdAtoms.Scattering.Space3)
  (D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3))
  (i j : Fin 2) : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)
```

Definition:

```lean
def outcomeSet (p p' : Space3) (D : Set (Space3 × Space3)) (i j : Fin 2) : Set (Space3 × Space3) :=
  {y | (y.1 - site p p' i, y.2 + site p p' j) ∈ D}
```

### `PhyslibColdAtoms.Scattering.measurableSet_outcome`

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_outcome (p p' : PhyslibColdAtoms.Scattering.Space3)
  {D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (hD : MeasurableSet D) (i j : Fin 2) :
  MeasurableSet (PhyslibColdAtoms.Scattering.outcomeSet p p' D i j)
```

Hypotheses:

- `hD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.setLIntegral_outcome`

```lean
theorem PhyslibColdAtoms.Scattering.setLIntegral_outcome (p p' : PhyslibColdAtoms.Scattering.Space3)
  (D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)) (i j : Fin 2)
  (g : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3 → ENNReal) :
  ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) in
      PhyslibColdAtoms.Scattering.outcomeSet p p' D i j, g y =
    ∫⁻ (κ : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) in D,
      g
        (PhyslibColdAtoms.Scattering.site p p' i + κ.1,
          -PhyslibColdAtoms.Scattering.site p p' j + κ.2)
```

### `PhyslibColdAtoms.Scattering.law_set`

The chance of one outcome.

```lean
theorem PhyslibColdAtoms.Scattering.law_set (p p' : PhyslibColdAtoms.Scattering.Space3)
  {D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  (d : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ENNReal)
  (i j : Fin 2) :
  (PhyslibColdAtoms.Scattering.momentumLaw d) (PhyslibColdAtoms.Scattering.outcomeSet p p' D i j) =
    (∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
          d y.1 y.2)⁻¹ *
      ∫⁻ (κ : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) in D,
        d (PhyslibColdAtoms.Scattering.site p p' i + κ.1)
          (-PhyslibColdAtoms.Scattering.site p p' j + κ.2)
```

Hypotheses:

- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.isProbabilityMeasure_law`

```lean
theorem PhyslibColdAtoms.Scattering.isProbabilityMeasure_law
  {d : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ENNReal}
  (h0 :
    ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3), d y.1 y.2 ≠ 0)
  (h1 :
    ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3), d y.1 y.2 ≠
      ⊤) :
  MeasureTheory.IsProbabilityMeasure (PhyslibColdAtoms.Scattering.momentumLaw d)
```

Hypotheses:

- `h0 : ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3), d y.1 y.2 ≠ 0`
- `h1 : ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3), d y.1 y.2 ≠ ⊤`

### `PhyslibColdAtoms.Scattering.measurable_density`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_density
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (mΦ : Measurable (Function.uncurry Φ)) :
  Measurable (Function.uncurry (PhyslibColdAtoms.Scattering.density Φ))
```

Hypotheses:

- `mΦ : Measurable (Function.uncurry Φ)`

### `PhyslibColdAtoms.Scattering.measurable_second`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_second
  {V : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {B : Set PhyslibColdAtoms.Scattering.Space3}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j) (mB : MeasurableSet B)
  (mΦ : Measurable (Function.uncurry Φ)) (l : Fin 3) :
  Measurable
    (Function.uncurry fun k₂ a => PhyslibColdAtoms.Scattering.afterPulses V (-p) (-p') B (Φ a) l k₂)
```

Hypotheses:

- `mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j`
- `mB : MeasurableSet B`
- `mΦ : Measurable (Function.uncurry Φ)`

### `PhyslibColdAtoms.Scattering.measurable_pairAfter`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_pairAfter
  {U V : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A B : Set PhyslibColdAtoms.Scattering.Space3}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j)
  (mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j) (mA : MeasurableSet A)
  (mB : MeasurableSet B) (mΦ : Measurable (Function.uncurry Φ)) (m l : Fin 3) :
  Measurable (Function.uncurry (PhyslibColdAtoms.Scattering.pairAfter U V p p' A B Φ m l))
```

Hypotheses:

- `mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j`
- `mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j`
- `mA : MeasurableSet A`
- `mB : MeasurableSet B`
- `mΦ : Measurable (Function.uncurry Φ)`

### `PhyslibColdAtoms.Scattering.measurable_afterDensity`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_afterDensity
  {U V : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A B : Set PhyslibColdAtoms.Scattering.Space3}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j)
  (mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j) (mA : MeasurableSet A)
  (mB : MeasurableSet B) (mΦ : Measurable (Function.uncurry Φ)) :
  Measurable (Function.uncurry (PhyslibColdAtoms.Scattering.afterDensity U V p p' A B Φ))
```

Hypotheses:

- `mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j`
- `mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j`
- `mA : MeasurableSet A`
- `mB : MeasurableSet B`
- `mΦ : Measurable (Function.uncurry Φ)`

### `PhyslibColdAtoms.Scattering.lintegral_first`

The second atom alone: the pulses of the first one don't show.

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_first
  {U V : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A B : Set PhyslibColdAtoms.Scattering.Space3}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete)
  (mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j)
  (mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j) (mA : MeasurableSet A)
  (mB : MeasurableSet B) (hA : PhyslibColdAtoms.Scattering.Apart p p' A)
  (mΦ : Measurable (Function.uncurry Φ)) (k₂ : PhyslibColdAtoms.Scattering.Space3) :
  ∫⁻ (k₁ : PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.afterDensity U V p p' A B Φ k₁ k₂ =
    ∫⁻ (k₁ : PhyslibColdAtoms.Scattering.Space3),
      ∑ l, ‖PhyslibColdAtoms.Scattering.afterPulses V (-p) (-p') B (Φ k₁) l k₂‖ₑ ^ 2
```

Hypotheses:

- `hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete`
- `mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j`
- `mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j`
- `mA : MeasurableSet A`
- `mB : MeasurableSet B`
- `hA : PhyslibColdAtoms.Scattering.Apart p p' A`
- `mΦ : Measurable (Function.uncurry Φ)`

### `PhyslibColdAtoms.Scattering.lintegral_pairAfter`

The pulses keep the number of pairs.

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_pairAfter
  {U V : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A B : Set PhyslibColdAtoms.Scattering.Space3}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete)
  (hV : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (V κ).Complete)
  (mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j)
  (mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j) (mA : MeasurableSet A)
  (mB : MeasurableSet B) (hA : PhyslibColdAtoms.Scattering.Apart p p' A)
  (hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B) (mΦ : Measurable (Function.uncurry Φ)) :
  ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.afterDensity U V p p' A B Φ y.1 y.2 =
    ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.density Φ y.1 y.2
```

Hypotheses:

- `hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete`
- `hV : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (V κ).Complete`
- `mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j`
- `mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j`
- `mA : MeasurableSet A`
- `mB : MeasurableSet B`
- `hA : PhyslibColdAtoms.Scattering.Apart p p' A`
- `hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B`
- `mΦ : Measurable (Function.uncurry Φ)`

### `PhyslibColdAtoms.Scattering.afterDensity_site`

The density near one of the four combinations of momenta, in terms of the four amplitudes before the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.afterDensity_site
  {U V : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A B : Set PhyslibColdAtoms.Scattering.Space3}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hA : PhyslibColdAtoms.Scattering.Apart p p' A)
  (hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B) {κ₁ κ₂ : PhyslibColdAtoms.Scattering.Space3}
  (h₁ : κ₁ ∈ A) (h₂ : κ₂ ∈ B) (i j : Fin 2) :
  PhyslibColdAtoms.Scattering.afterDensity U V p p' A B Φ
      (PhyslibColdAtoms.Scattering.site p p' i + κ₁)
      (-PhyslibColdAtoms.Scattering.site p p' j + κ₂) =
    ENNReal.ofReal
      (PhyslibColdAtoms.Scattering.branchProb (U κ₁) (V κ₂)
        (PhyslibColdAtoms.Scattering.fourPair (Φ (p + κ₁) (-p + κ₂)) (Φ (p + κ₁) (-p' + κ₂))
          (Φ (p' + κ₁) (-p + κ₂)) (Φ (p' + κ₁) (-p' + κ₂)))
        i j)
```

Hypotheses:

- `hA : PhyslibColdAtoms.Scattering.Apart p p' A`
- `hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B`
- `h₁ : κ₁ ∈ A`
- `h₂ : κ₂ ∈ B`

## D. The accidental coincidences don't know the laser phases

### `PhyslibColdAtoms.Scattering.aloneFirst`

The first atom alone: how often it is found at each momentum.

```lean
def PhyslibColdAtoms.Scattering.aloneFirst
  (d : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ENNReal)
  (k₁ : PhyslibColdAtoms.Scattering.Space3) : ENNReal
```

Definition:

```lean
noncomputable def aloneFirst (d : Space3 → Space3 → ℝ≥0∞) (k₁ : Space3) : ℝ≥0∞ := ∫⁻ k₂, d k₁ k₂
```

### `PhyslibColdAtoms.Scattering.aloneSecond`

The second atom alone.

```lean
def PhyslibColdAtoms.Scattering.aloneSecond
  (d : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ENNReal)
  (k₂ : PhyslibColdAtoms.Scattering.Space3) : ENNReal
```

Definition:

```lean
noncomputable def aloneSecond (d : Space3 → Space3 → ℝ≥0∞) (k₂ : Space3) : ℝ≥0∞ := ∫⁻ k₁, d k₁ k₂
```

### `PhyslibColdAtoms.Scattering.trueShare`

The chance that the two atoms of one pair are found in one of the four combinations.

```lean
def PhyslibColdAtoms.Scattering.trueShare
  (d : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ENNReal)
  (p p' : PhyslibColdAtoms.Scattering.Space3)
  (D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)) : ENNReal
```

Definition:

```lean
noncomputable def trueShare (d : Space3 → Space3 → ℝ≥0∞) (p p' : Space3) (D : Set (Space3 × Space3)) : ℝ≥0∞ :=
  ∑ i, ∑ j, momentumLaw d (outcomeSet p p' D i j)
```

### `PhyslibColdAtoms.Scattering.accidentalShare`

The same chance for two atoms of different pairs.

```lean
def PhyslibColdAtoms.Scattering.accidentalShare
  (d : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ENNReal)
  (p p' : PhyslibColdAtoms.Scattering.Space3)
  (D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)) : ENNReal
```

Definition:

```lean
noncomputable def accidentalShare (d : Space3 → Space3 → ℝ≥0∞) (p p' : Space3) (D : Set (Space3 × Space3)) : ℝ≥0∞ :=
  ∑ i, ∑ j, ((momentumLaw d).fst.prod (momentumLaw d).snd) (outcomeSet p p' D i j)
```

### `PhyslibColdAtoms.Scattering.measurable_alone`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_alone
  {d : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ENNReal}
  (md : Measurable (Function.uncurry d)) :
  Measurable (PhyslibColdAtoms.Scattering.aloneFirst d) ∧
    Measurable (PhyslibColdAtoms.Scattering.aloneSecond d)
```

Hypotheses:

- `md : Measurable (Function.uncurry d)`

### `PhyslibColdAtoms.Scattering.fst_law`

```lean
theorem PhyslibColdAtoms.Scattering.fst_law
  {d : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ENNReal}
  (md : Measurable (Function.uncurry d)) :
  (PhyslibColdAtoms.Scattering.momentumLaw d).fst =
    (∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
          d y.1 y.2)⁻¹ •
      MeasureTheory.volume.withDensity (PhyslibColdAtoms.Scattering.aloneFirst d)
```

Hypotheses:

- `md : Measurable (Function.uncurry d)`

### `PhyslibColdAtoms.Scattering.snd_law`

```lean
theorem PhyslibColdAtoms.Scattering.snd_law
  {d : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ENNReal}
  (md : Measurable (Function.uncurry d)) :
  (PhyslibColdAtoms.Scattering.momentumLaw d).snd =
    (∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
          d y.1 y.2)⁻¹ •
      MeasureTheory.volume.withDensity (PhyslibColdAtoms.Scattering.aloneSecond d)
```

Hypotheses:

- `md : Measurable (Function.uncurry d)`

### `PhyslibColdAtoms.Scattering.accidentalShare_eq`

```lean
theorem PhyslibColdAtoms.Scattering.accidentalShare_eq
  {d : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ENNReal}
  (md : Measurable (Function.uncurry d)) (p p' : PhyslibColdAtoms.Scattering.Space3)
  {D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D) :
  PhyslibColdAtoms.Scattering.accidentalShare d p p' D =
    (∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
          d y.1 y.2)⁻¹ *
      ((∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
            d y.1 y.2)⁻¹ *
        ∫⁻ (κ : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) in D,
          (∑ i,
              PhyslibColdAtoms.Scattering.aloneFirst d
                (PhyslibColdAtoms.Scattering.site p p' i + κ.1)) *
            ∑ j,
              PhyslibColdAtoms.Scattering.aloneSecond d
                (-PhyslibColdAtoms.Scattering.site p p' j + κ.2))
```

Hypotheses:

- `md : Measurable (Function.uncurry d)`
- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.lintegral_mix`

The pulses keep the number of atoms of two waves together.

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_mix {V : PhyslibColdAtoms.Scattering.Branches}
  (hV : V.Complete) {f g : PhyslibColdAtoms.Scattering.Space3 → ℂ} (hf : Measurable f)
  (hg : Measurable g) :
  (∫⁻ (k : PhyslibColdAtoms.Scattering.Space3), ∑ m, ‖V m 0 0 * f k + V m 0 1 * g k‖ₑ ^ 2) +
      ∫⁻ (k : PhyslibColdAtoms.Scattering.Space3), ∑ m, ‖V m 1 0 * f k + V m 1 1 * g k‖ₑ ^ 2 =
    (∫⁻ (k : PhyslibColdAtoms.Scattering.Space3), ‖f k‖ₑ ^ 2) +
      ∫⁻ (k : PhyslibColdAtoms.Scattering.Space3), ‖g k‖ₑ ^ 2
```

Hypotheses:

- `hV : V.Complete`
- `hf : Measurable f`
- `hg : Measurable g`

### `PhyslibColdAtoms.Scattering.sum_aloneFirst`

```lean
theorem PhyslibColdAtoms.Scattering.sum_aloneFirst
  {U V : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A B : Set PhyslibColdAtoms.Scattering.Space3}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete)
  (hV : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (V κ).Complete)
  (mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j) (mB : MeasurableSet B)
  (hA : PhyslibColdAtoms.Scattering.Apart p p' A) (mΦ : Measurable (Function.uncurry Φ))
  (hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B) {κ : PhyslibColdAtoms.Scattering.Space3}
  (hκ : κ ∈ A) :
  ∑ i,
      PhyslibColdAtoms.Scattering.aloneFirst
        (PhyslibColdAtoms.Scattering.afterDensity U V p p' A B Φ)
        (PhyslibColdAtoms.Scattering.site p p' i + κ) =
    ∑ i,
      PhyslibColdAtoms.Scattering.aloneFirst (PhyslibColdAtoms.Scattering.density Φ)
        (PhyslibColdAtoms.Scattering.site p p' i + κ)
```

Hypotheses:

- `hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete`
- `hV : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (V κ).Complete`
- `mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j`
- `mB : MeasurableSet B`
- `hA : PhyslibColdAtoms.Scattering.Apart p p' A`
- `mΦ : Measurable (Function.uncurry Φ)`
- `hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B`
- `hκ : κ ∈ A`

### `PhyslibColdAtoms.Scattering.sum_aloneSecond`

```lean
theorem PhyslibColdAtoms.Scattering.sum_aloneSecond
  {U V : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A B : Set PhyslibColdAtoms.Scattering.Space3}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete)
  (hV : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (V κ).Complete)
  (mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j)
  (mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j) (mA : MeasurableSet A)
  (mB : MeasurableSet B) (hA : PhyslibColdAtoms.Scattering.Apart p p' A)
  (hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B) (mΦ : Measurable (Function.uncurry Φ))
  {κ : PhyslibColdAtoms.Scattering.Space3} (hκ : κ ∈ B) :
  ∑ j,
      PhyslibColdAtoms.Scattering.aloneSecond
        (PhyslibColdAtoms.Scattering.afterDensity U V p p' A B Φ)
        (-PhyslibColdAtoms.Scattering.site p p' j + κ) =
    ∑ j,
      PhyslibColdAtoms.Scattering.aloneSecond (PhyslibColdAtoms.Scattering.density Φ)
        (-PhyslibColdAtoms.Scattering.site p p' j + κ)
```

Hypotheses:

- `hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete`
- `hV : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (V κ).Complete`
- `mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j`
- `mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j`
- `mA : MeasurableSet A`
- `mB : MeasurableSet B`
- `hA : PhyslibColdAtoms.Scattering.Apart p p' A`
- `hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B`
- `mΦ : Measurable (Function.uncurry Φ)`
- `hκ : κ ∈ B`

### `PhyslibColdAtoms.Scattering.accidentalShare_pairAfter`

**The accidental coincidences don't depend on the pulses.**

```lean
theorem PhyslibColdAtoms.Scattering.accidentalShare_pairAfter
  {U V : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A B : Set PhyslibColdAtoms.Scattering.Space3}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete)
  (hV : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (V κ).Complete)
  (mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j)
  (mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j) (mA : MeasurableSet A)
  (mB : MeasurableSet B) (hA : PhyslibColdAtoms.Scattering.Apart p p' A)
  (hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B) (mΦ : Measurable (Function.uncurry Φ))
  {D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D) (hD : D ⊆ A ×ˢ B) :
  PhyslibColdAtoms.Scattering.accidentalShare
      (PhyslibColdAtoms.Scattering.afterDensity U V p p' A B Φ) p p' D =
    PhyslibColdAtoms.Scattering.accidentalShare (PhyslibColdAtoms.Scattering.density Φ) p p' D
```

Hypotheses:

- `hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete`
- `hV : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (V κ).Complete`
- `mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j`
- `mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j`
- `mA : MeasurableSet A`
- `mB : MeasurableSet B`
- `hA : PhyslibColdAtoms.Scattering.Apart p p' A`
- `hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B`
- `mΦ : Measurable (Function.uncurry Φ)`
- `mD : MeasurableSet D`
- `hD : D ⊆ A ×ˢ B`

### `PhyslibColdAtoms.Scattering.law_outcome`

The probability of one outcome.

```lean
theorem PhyslibColdAtoms.Scattering.law_outcome
  {U V : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A B : Set PhyslibColdAtoms.Scattering.Space3}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete)
  (hV : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (V κ).Complete)
  (mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j)
  (mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j) (mA : MeasurableSet A)
  (mB : MeasurableSet B) (hA : PhyslibColdAtoms.Scattering.Apart p p' A)
  (hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B) (mΦ : Measurable (Function.uncurry Φ))
  {D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D) (hD : D ⊆ A ×ˢ B) (i j : Fin 2) :
  (PhyslibColdAtoms.Scattering.momentumLaw
        (PhyslibColdAtoms.Scattering.afterDensity U V p p' A B Φ))
      (PhyslibColdAtoms.Scattering.outcomeSet p p' D i j) =
    (∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
          PhyslibColdAtoms.Scattering.density Φ y.1 y.2)⁻¹ *
      ∫⁻ (κ : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) in D,
        ENNReal.ofReal
          (PhyslibColdAtoms.Scattering.branchProb (U κ.1) (V κ.2)
            (PhyslibColdAtoms.Scattering.fourPair (Φ (p + κ.1) (-p + κ.2)) (Φ (p + κ.1) (-p' + κ.2))
              (Φ (p' + κ.1) (-p + κ.2)) (Φ (p' + κ.1) (-p' + κ.2)))
            i j)
```

Hypotheses:

- `hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete`
- `hV : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (V κ).Complete`
- `mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j`
- `mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j`
- `mA : MeasurableSet A`
- `mB : MeasurableSet B`
- `hA : PhyslibColdAtoms.Scattering.Apart p p' A`
- `hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B`
- `mΦ : Measurable (Function.uncurry Φ)`
- `mD : MeasurableSet D`
- `hD : D ⊆ A ×ˢ B`

### `PhyslibColdAtoms.Scattering.trueShare_eq`

The four outcomes together: their number doesn't depend on the pulses either.

```lean
theorem PhyslibColdAtoms.Scattering.trueShare_eq
  {U V : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {A B : Set PhyslibColdAtoms.Scattering.Space3}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete)
  (hV : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (V κ).Complete)
  (mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j)
  (mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j) (mA : MeasurableSet A)
  (mB : MeasurableSet B) (hA : PhyslibColdAtoms.Scattering.Apart p p' A)
  (hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B) (mΦ : Measurable (Function.uncurry Φ))
  {D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D) (hD : D ⊆ A ×ˢ B) :
  PhyslibColdAtoms.Scattering.trueShare (PhyslibColdAtoms.Scattering.afterDensity U V p p' A B Φ) p
      p' D =
    (∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
          PhyslibColdAtoms.Scattering.density Φ y.1 y.2)⁻¹ *
      ∫⁻ (κ : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) in D,
        ENNReal.ofReal
          (‖Φ (p + κ.1) (-p + κ.2)‖ ^ 2 + ‖Φ (p' + κ.1) (-p' + κ.2)‖ ^ 2 +
            (‖Φ (p + κ.1) (-p' + κ.2)‖ ^ 2 + ‖Φ (p' + κ.1) (-p + κ.2)‖ ^ 2))
```

Hypotheses:

- `hU : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (U κ).Complete`
- `hV : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (V κ).Complete`
- `mU : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => U κ m i j`
- `mV : ∀ (m : Fin 3) (i j : Fin 2), Measurable fun κ => V κ m i j`
- `mA : MeasurableSet A`
- `mB : MeasurableSet B`
- `hA : PhyslibColdAtoms.Scattering.Apart p p' A`
- `hB : PhyslibColdAtoms.Scattering.Apart (-p) (-p') B`
- `mΦ : Measurable (Function.uncurry Φ)`
- `mD : MeasurableSet D`
- `hD : D ⊆ A ×ˢ B`

### `PhyslibColdAtoms.Scattering.afterDensity_one`

Without pulses nothing changes.

```lean
theorem PhyslibColdAtoms.Scattering.afterDensity_one (p p' : PhyslibColdAtoms.Scattering.Space3)
  (A B : Set PhyslibColdAtoms.Scattering.Space3)
  (Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ) :
  PhyslibColdAtoms.Scattering.afterDensity (fun x => PhyslibColdAtoms.Scattering.Branches.single 1)
      (fun x => PhyslibColdAtoms.Scattering.Branches.single 1) p p' A B Φ =
    PhyslibColdAtoms.Scattering.density Φ
```
