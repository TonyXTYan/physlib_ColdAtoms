# The counts of a pair whose energies are shifted

Module `PhyslibColdAtoms.Scattering.ShiftCounts`, source [`PhyslibColdAtoms/Scattering/ShiftCounts.lean`](../../../PhyslibColdAtoms/Scattering/ShiftCounts.lean).

## Overview

Two paths of an atom that meet at one place have been in the same two states, one on the first flight and one on the second, in either order. When the field acts on both flights for the same time, both paths get the same phase, and it drops out of the counts. When the times differ by `h`, then a phase of at most about `l h` is left. So small
shifts `l` change the counts little, however long the flights are.

This is why the field has to act on both flights. With the field on the second flight only, the two paths to one place would differ by the phase `t (s₀ - s₁)` for the shifts `s₀` and `s₁` of the two states, and that grows with `t`.

## Key results

* `shift_meet`, `pairShift_meet` : **two paths that meet have the same sum of shifts.**
* `abs_countIn_place_le` : the counts at one place, with and without the phases.
* `abs_count_paths_le` : **the counts of all sixteen paths of a pair**, against those of the model.

## Hypotheses

Shifts of the energies that are at most `l` and have at most the slope `l`, and a wave as in `FlightTime`.

## A. One place

### `PhyslibColdAtoms.Scattering.countIn_phase`

A phase doesn't change a count.

```lean
theorem PhyslibColdAtoms.Scattering.countIn_phase.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  (mD : MeasurableSet D) {θ : S → ℝ} (mθ : Measurable θ)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.countIn D
      ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ κ)) f) =
    PhyslibColdAtoms.Scattering.countIn D f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`
- `mθ : Measurable θ`

### `PhyslibColdAtoms.Scattering.shift_meet`

**Two paths of an atom that meet have been in the same states**, one on the first flight and one on the second. So they get the same phase, when both flights take equally long.

```lean
theorem PhyslibColdAtoms.Scattering.shift_meet (s : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ)
  {c c' : Fin 2 × Fin 2}
  (h : PhyslibColdAtoms.Scattering.meet c = PhyslibColdAtoms.Scattering.meet c')
  (κ : PhyslibColdAtoms.Scattering.Space3) : s c.1 κ + s c.2 κ = s c'.1 κ + s c'.2 κ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.meet c = PhyslibColdAtoms.Scattering.meet c'`

### `PhyslibColdAtoms.Scattering.pairShift_meet`

```lean
theorem PhyslibColdAtoms.Scattering.pairShift_meet (s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ)
  {c c' : (Fin 2 × Fin 2) × Fin 2 × Fin 2}
  (h : PhyslibColdAtoms.Scattering.pairMeet c = PhyslibColdAtoms.Scattering.pairMeet c')
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.pairShift s₁ s₂ c.1 κ +
      PhyslibColdAtoms.Scattering.pairShift s₁ s₂ c.2 κ =
    PhyslibColdAtoms.Scattering.pairShift s₁ s₂ c'.1 κ +
      PhyslibColdAtoms.Scattering.pairShift s₁ s₂ c'.2 κ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.pairMeet c = PhyslibColdAtoms.Scattering.pairMeet c'`

### `PhyslibColdAtoms.Scattering.abs_countIn_place_le`

**The parts of a pair that meet at one place**, with the phases of the shifts. What counts is only by how much the two flights differ from the time `t`, and not how long they are.

```lean
theorem PhyslibColdAtoms.Scattering.abs_countIn_place_le
  {s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ} {l t t₁ Δ h N : ℝ}
  (q₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l)
  (q₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l) (near : |t₁ - t| + |Δ - t| ≤ h)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  {X :
    (Fin 2 × Fin 2) × Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hX : ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2), ‖X c‖ ≤ N) (place : Fin 3 × Fin 3) :
  |PhyslibColdAtoms.Scattering.countIn D
          (∑ c with PhyslibColdAtoms.Scattering.pairMeet c = place,
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t₁ * PhyslibColdAtoms.Scattering.pairShift s₁ s₂ c.1 κ +
                      Δ * PhyslibColdAtoms.Scattering.pairShift s₁ s₂ c.2 κ)))
              (X c)) -
        PhyslibColdAtoms.Scattering.countIn D
          (∑ c with PhyslibColdAtoms.Scattering.pairMeet c = place, X c)| ≤
    ↑{c | PhyslibColdAtoms.Scattering.pairMeet c = place}.card ^ 2 * (4 * l * h * N ^ 2)
```

Hypotheses:

- `q₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l`
- `q₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l`
- `near : |t₁ - t| + |Δ - t| ≤ h`
- `mD : MeasurableSet D`
- `hX : ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2), ‖X c‖ ≤ N`

## B. All places

### `PhyslibColdAtoms.Scattering.abs_count_paths_le`

**The sixteen paths of a pair with the phases of the shifts**, counted place by place. The phases that all paths to one place share drop out of the counts.

```lean
theorem PhyslibColdAtoms.Scattering.abs_count_paths_le {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : F.Bound A₁) (b₂ : F.Bound A₂)
  (o : F.Ordered) {t t₁ Δ h lam e l : ℝ} (ht : 0 < t) (t0 : 0 ≤ t₁) (Δ0 : 0 ≤ Δ)
  (near : |t₁ - t| + |Δ - t| ≤ h) {s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (q₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l)
  (q₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l)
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
  (hf : F.Wave A₁ A₂ D t lam e f) (φ₁ φ₂ : ℝ) (i j : Fin 2) (θ : ℝ) :
  |PhyslibColdAtoms.Scattering.countIn D
          (∑ c,
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t *
                      ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ +
                        (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ))))
              ((PhyslibColdAtoms.Scattering.mult fun κ =>
                  PhyslibQuantumMechanics.Bragg.ph
                    (-(t₁ * PhyslibColdAtoms.Scattering.pairShift s₁ s₂ c.1 κ +
                        Δ * PhyslibColdAtoms.Scattering.pairShift s₁ s₂ c.2 κ)))
                (PhyslibColdAtoms.Scattering.pathPart
                  (fun j => PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ j F.σ)
                  (fun c => PhyslibColdAtoms.Scattering.pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f (i, j)
                  c))) -
        ∫ (κ :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3) in
          D, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) θ i j κ| ≤
    F.overlap t (F.withShift lam l (t₁ + Δ) t) e + 144 * l * h * F.N ^ 2
```

Hypotheses:

- `b₁ : F.Bound A₁`
- `b₂ : F.Bound A₂`
- `o : F.Ordered`
- `ht : 0 < t`
- `t0 : 0 ≤ t₁`
- `Δ0 : 0 ≤ Δ`
- `near : |t₁ - t| + |Δ - t| ≤ h`
- `q₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l`
- `q₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l`
- `mD : MeasurableSet D`
- `hf : F.Wave A₁ A₂ D t lam e f`
