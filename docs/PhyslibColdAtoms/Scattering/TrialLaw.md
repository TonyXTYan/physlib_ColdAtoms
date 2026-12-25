# Whole trials with pairs that obey the equation of motion

Module `PhyslibColdAtoms.Scattering.TrialLaw`, source [`PhyslibColdAtoms/Scattering/TrialLaw.lean`](../../../PhyslibColdAtoms/Scattering/TrialLaw.lean).

## Overview

A pair that has flown through real pulses has an amplitude on each pair of rungs. Its square says where the two atoms are found. A trial holds several independent pairs with this law, and all of them see the same lasers. The
lasers may wander from trial to trial. This file has the mean numbers of coincidences in such trials.

## Key results

* `pairLaw` : where the two atoms of a pair are found: the rung and the offset of each atom.
* `pairLaw_outcome` : the chance of an outcome is the count of the pair over its size.
* `trialCount`, `trialCount_eq` : **the mean number of coincidences**, true and accidental, over all numbers of pairs and all wanders of the lasers.
* `countCorr_trial_near` : what the accidental coincidences change in a correlation.

## Hypotheses

The pairs of a trial are independent of each other and have the same amplitudes. Each detector registers an atom with a fixed probability.

## A. Where the two atoms are found

### `PhyslibColdAtoms.Scattering.place₂`

The rung and the offset of each atom.

```lean
def PhyslibColdAtoms.Scattering.place₂ {ρ₁ ρ₂ : Type} (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ)
  (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  (ℤ × PhyslibColdAtoms.Scattering.Space3) × ℤ × PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def place₂ (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (κ : Both Space3 Space3) : (ℤ × Space3) × (ℤ × Space3) := ((rungs r₁ j.1, κ.fst), (rungs r₂ j.2, κ.snd))
```

### `PhyslibColdAtoms.Scattering.measurable_place₂`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_place₂ {ρ₁ ρ₂ : Type} (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ)
  (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : Measurable (PhyslibColdAtoms.Scattering.place₂ r₁ r₂ j)
```

### `PhyslibColdAtoms.Scattering.pairLaw`

**Where the two atoms of a pair are found** when it has the amplitudes `b`.

```lean
def PhyslibColdAtoms.Scattering.pairLaw {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (r₁ : ρ₁ → ℤ)
  (r₂ : ρ₂ → ℤ)
  (b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  MeasureTheory.Measure
    ((ℤ × PhyslibColdAtoms.Scattering.Space3) × ℤ × PhyslibColdAtoms.Scattering.Space3)
```

Definition:

```lean
noncomputable def pairLaw (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : Measure ((ℤ × Space3) × (ℤ × Space3)) :=
  (ENNReal.ofReal (sizeOf₂ b ^ 2))⁻¹ • ∑ j, ((volume : Measure (Both Space3 Space3)).withDensity fun κ => ENNReal.ofReal (‖b j κ‖ ^ 2)).map (place₂ r₁ r₂ j)
```

### `PhyslibColdAtoms.Scattering.rungSet`

The first atom comes out on the rung `i`, the second on the rung `j`, with offsets in `D`.

```lean
def PhyslibColdAtoms.Scattering.rungSet
  (D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3))
  (i j : Fin 2) :
  Set ((ℤ × PhyslibColdAtoms.Scattering.Space3) × ℤ × PhyslibColdAtoms.Scattering.Space3)
```

Definition:

```lean
def rungSet (D : Set (Space3 × Space3)) (i j : Fin 2) : Set ((ℤ × Space3) × (ℤ × Space3)) := {y | y.1.1 = (i : ℤ) ∧ y.2.1 = (j : ℤ) ∧ (y.1.2, y.2.2) ∈ D}
```

### `PhyslibColdAtoms.Scattering.measurableSet_rungSet`

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_rungSet
  {D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D) (i j : Fin 2) : MeasurableSet (PhyslibColdAtoms.Scattering.rungSet D i j)
```

Hypotheses:

- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.lintegral_packet`

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_packet
  (f :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3)))
  (D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)) :
  ∫⁻ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3) in
      D, ENNReal.ofReal (‖↑↑f κ‖ ^ 2) =
    ENNReal.ofReal (PhyslibColdAtoms.Scattering.countIn D f)
```

### `PhyslibColdAtoms.Scattering.isProbabilityMeasure_pairLaw`

A pair is somewhere.

```lean
theorem PhyslibColdAtoms.Scattering.isProbabilityMeasure_pairLaw {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
  {b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b) :
  MeasureTheory.IsProbabilityMeasure (PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ b)
```

Hypotheses:

- `hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b`

### `PhyslibColdAtoms.Scattering.pairLaw_outcome`

**The chance of an outcome** is the count of the pair in this outcome over its size.

```lean
theorem PhyslibColdAtoms.Scattering.pairLaw_outcome {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ}
  {b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (h₁ : Function.Injective (PhyslibColdAtoms.Scattering.rungs r₁))
  (h₂ : Function.Injective (PhyslibColdAtoms.Scattering.rungs r₂))
  (hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b)
  {D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D) (i j : Fin 2) :
  (PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ b) (PhyslibColdAtoms.Scattering.rungSet D i j) =
    ENNReal.ofReal
      (PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn D)
          (b (PhyslibColdAtoms.Scattering.rung₂ (i, j))) /
        PhyslibColdAtoms.Scattering.sizeOf₂ b ^ 2)
```

Hypotheses:

- `h₁ : Function.Injective (PhyslibColdAtoms.Scattering.rungs r₁)`
- `h₂ : Function.Injective (PhyslibColdAtoms.Scattering.rungs r₂)`
- `hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b`
- `mD : MeasurableSet D`

## B. The coincidences of whole trials

### `PhyslibColdAtoms.Scattering.trialCount`

**The mean number of coincidences in the outcome `O`**, over all wanders `ω` of the lasers. A trial holds a number of pairs with the distribution `ρ`, each with the law `μ ω`. The detectors register an atom of the first kind
with the probability `e₁` and one of the second with `e₂`.

```lean
def PhyslibColdAtoms.Scattering.trialCount.{u_1, u_2, u_3} {X : Type u_1} {Y : Type u_2} {Ω : Type u_3}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
  (ρ : MeasureTheory.Measure ℕ) (e₁ e₂ : ENNReal) (μ : Ω → MeasureTheory.Measure (X × Y))
  (O : Set (X × Y)) : ENNReal
```

Definition:

```lean
noncomputable def trialCount (ν : Measure Ω) (ρ : Measure ℕ) (e₁ e₂ : ℝ≥0∞) (μ : Ω → Measure (X × Y)) (O : Set (X × Y)) : ℝ≥0∞ := ∫⁻ ω, meanCount ρ (μ ω) (O.indicator fun _ => e₁ * e₂) ∂ν
```

### `PhyslibColdAtoms.Scattering.trialCount_eq`

True and accidental coincidences.

```lean
theorem PhyslibColdAtoms.Scattering.trialCount_eq.{u_1, u_2, u_3} {X : Type u_1} {Y : Type u_2}
  {Ω : Type u_3} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
  {ν : MeasureTheory.Measure Ω} {ρ : MeasureTheory.Measure ℕ}
  (hm : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ ⊤)
  (ho : PhyslibColdAtoms.Scattering.meanOthers ρ ≠ ⊤) {e₁ e₂ : ENNReal} (h₁ : e₁ ≠ ⊤) (h₂ : e₂ ≠ ⊤)
  {μ : Ω → MeasureTheory.Measure (X × Y)} (pμ : ∀ (ω : Ω), MeasureTheory.IsProbabilityMeasure (μ ω))
  {O : Set (X × Y)} (mO : MeasurableSet O) (meas : AEMeasurable (fun ω => (μ ω) O) ν) :
  PhyslibColdAtoms.Scattering.trialCount ν ρ e₁ e₂ μ O =
    PhyslibColdAtoms.Scattering.meanPairs ρ * (e₁ * e₂) * ∫⁻ (ω : Ω), (μ ω) O ∂ν +
      PhyslibColdAtoms.Scattering.meanOthers ρ * (e₁ * e₂) *
        ∫⁻ (ω : Ω), ((μ ω).fst.prod (μ ω).snd) O ∂ν
```

Hypotheses:

- `hm : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ ⊤`
- `ho : PhyslibColdAtoms.Scattering.meanOthers ρ ≠ ⊤`
- `h₁ : e₁ ≠ ⊤`
- `h₂ : e₂ ≠ ⊤`
- `pμ : ∀ (ω : Ω), MeasureTheory.IsProbabilityMeasure (μ ω)`
- `mO : MeasurableSet O`
- `meas : AEMeasurable (fun ω => (μ ω) O) ν`

## C. What the accidental coincidences change

### `PhyslibColdAtoms.Scattering.corr_near`

Counts that are close in all have a close correlation.

```lean
theorem PhyslibColdAtoms.Scattering.corr_near {N N' : Fin 2 → Fin 2 → ℝ} {T r : ℝ} (hT : 0 < T)
  (h : T ≤ N 0 0 + N 0 1 + N 1 0 + N 1 1) (n0 : ∀ (i j : Fin 2), 0 ≤ N' i j)
  (hr : |N' 0 0 - N 0 0| + |N' 0 1 - N 0 1| + |N' 1 0 - N 1 0| + |N' 1 1 - N 1 1| ≤ r * T) :
  |PhyslibQuantumMechanics.Bell.corr N' / (N' 0 0 + N' 0 1 + N' 1 0 + N' 1 1) -
        PhyslibQuantumMechanics.Bell.corr N / (N 0 0 + N 0 1 + N 1 0 + N 1 1)| ≤
    2 * r
```

Hypotheses:

- `hT : 0 < T`
- `h : T ≤ N 0 0 + N 0 1 + N 1 0 + N 1 1`
- `n0 : ∀ (i j : Fin 2), 0 ≤ N' i j`
- `hr : |N' 0 0 - N 0 0| + |N' 0 1 - N 0 1| + |N' 1 0 - N 1 0| + |N' 1 1 - N 1 1| ≤ r * T`

### `PhyslibColdAtoms.Scattering.countCorr_trial_near`

**What the accidental coincidences and small errors of the counts change in a correlation.** `P` are the counts that the correlation is compared with, `q/Z` is the mean chance of a true coincidence, at most `g` pairs of other pairs
come for each pair, and two atoms of different pairs are counted with at most the chance `α`.

```lean
theorem PhyslibColdAtoms.Scattering.countCorr_trial_near.{u_1, u_2, u_3} {X : Type u_1} {Y : Type u_2}
  {Ω : Type u_3} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
  {ν : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ν] {ρ : MeasureTheory.Measure ℕ}
  (hm0 : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ 0)
  (hm : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ ⊤) {g : ℝ} (g0 : 0 ≤ g)
  (ho :
    PhyslibColdAtoms.Scattering.meanOthers ρ ≤
      ENNReal.ofReal g * PhyslibColdAtoms.Scattering.meanPairs ρ)
  {e₁ e₂ : ENNReal} (h₁ : e₁ ≠ 0) (h₁' : e₁ ≠ ⊤) (h₂ : e₂ ≠ 0) (h₂' : e₂ ≠ ⊤)
  {μ : Ω → MeasureTheory.Measure (X × Y)} (pμ : ∀ (ω : Ω), MeasureTheory.IsProbabilityMeasure (μ ω))
  {O : Fin 2 → Fin 2 → Set (X × Y)} (mO : ∀ (i j : Fin 2), MeasurableSet (O i j))
  (meas : ∀ (i j : Fin 2), AEMeasurable (fun ω => (μ ω) (O i j)) ν) {q P : Fin 2 → Fin 2 → ℝ}
  {Z : ℝ} (Z0 : 0 < Z) (q0 : ∀ (i j : Fin 2), 0 ≤ q i j)
  (hq : ∀ (i j : Fin 2), ∫⁻ (ω : Ω), (μ ω) (O i j) ∂ν = ENNReal.ofReal (q i j / Z)) {T r x : ℝ}
  (hT : 0 < T) (h : T ≤ P 0 0 + P 0 1 + P 1 0 + P 1 1) (hx : ∀ (i j : Fin 2), |q i j - P i j| ≤ x)
  {α : ℝ} (α0 : 0 ≤ α)
  (acc : ∀ (ω : Ω), ∑ i, ∑ j, ((μ ω).fst.prod (μ ω).snd) (O i j) ≤ ENNReal.ofReal α)
  (hr : 4 * x + g * Z * α ≤ r * T) :
  |(PhyslibColdAtoms.Scattering.countCorr fun i j =>
          PhyslibColdAtoms.Scattering.trialCount ν ρ e₁ e₂ μ (O i j)) -
        PhyslibQuantumMechanics.Bell.corr P / (P 0 0 + P 0 1 + P 1 0 + P 1 1)| ≤
    2 * r
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hm0 : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ 0`
- `hm : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ ⊤`
- `g0 : 0 ≤ g`
- `ho : PhyslibColdAtoms.Scattering.meanOthers ρ ≤ ENNReal.ofReal g * PhyslibColdAtoms.Scattering.meanPairs ρ`
- `h₁ : e₁ ≠ 0`
- `h₁' : e₁ ≠ ⊤`
- `h₂ : e₂ ≠ 0`
- `h₂' : e₂ ≠ ⊤`
- `pμ : ∀ (ω : Ω), MeasureTheory.IsProbabilityMeasure (μ ω)`
- `mO : ∀ (i j : Fin 2), MeasurableSet (O i j)`
- `meas : ∀ (i j : Fin 2), AEMeasurable (fun ω => (μ ω) (O i j)) ν`
- `Z0 : 0 < Z`
- `q0 : ∀ (i j : Fin 2), 0 ≤ q i j`
- `hq : ∀ (i j : Fin 2), ∫⁻ (ω : Ω), (μ ω) (O i j) ∂ν = ENNReal.ofReal (q i j / Z)`
- `hT : 0 < T`
- `h : T ≤ P 0 0 + P 0 1 + P 1 0 + P 1 1`
- `hx : ∀ (i j : Fin 2), |q i j - P i j| ≤ x`
- `α0 : 0 ≤ α`
- `acc : ∀ (ω : Ω), ∑ i, ∑ j, ((μ ω).fst.prod (μ ω).snd) (O i j) ≤ ENNReal.ofReal α`
- `hr : 4 * x + g * Z * α ≤ r * T`
