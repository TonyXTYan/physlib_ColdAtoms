# `S` from the counts of the equation of motion

Module `PhyslibColdAtoms.Scattering.DerivedBell`, source [`PhyslibColdAtoms/Scattering/DerivedBell.lean`](../../../PhyslibColdAtoms/Scattering/DerivedBell.lean).

## Overview

This file joins the beams of `BraggBeams` and the wave of a collision to the equation of motion of a pair in `AtomPlaces`, and writes `S` as a function of the four counts.

## Key results

* `BraggBeams.flying₁`, `BraggBeams.flying₂` : the two atoms of a pair in the four beams, with their kinetic energies.
* `BraggBeams.flying₁_branches`, `BraggBeams.flying₂_branches` : their Doppler shifts and matrices are those of `BraggBeams.sequence`.
* `countCHSH` : `S` from the four counts.
* `windowCHSH_eq_countCHSH` : **`windowCHSH` is `S` from the four counts of the model.**
* `LongTail.tendsto_near` : the four amplitudes before the pulses settle, up to their free phases.
* `LongTail.near_final_ne_zero` : some pairs have the selected momenta.

## Hypotheses

Those of `AtomPlaces` and `DerivedCounts`.

## A. The two atoms and the beams of `BraggBeams`

### `PhyslibColdAtoms.Scattering.BraggBeams.flying₁`

The first atom of a pair with its two beams. Its splitting pulse comes late by `T₁`.

```lean
def PhyslibColdAtoms.Scattering.BraggBeams.flying₁ (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₁ : ℝ) : PhyslibColdAtoms.Scattering.FlyingAtom
```

Definition:

```lean
noncomputable def flying₁ (T₁ : ℝ) : FlyingAtom where
  c := M.ħ / (2 * M.m₁)
  c_pos := by have := M.ħ_pos; have := M.m₁_pos; positivity
  p := p
  p' := p'
  κ₀ := M.μ₁ • P₀
  mirror := B.lasers.mirror₁
  split := B.lasers.split₁
  mirrorBeam := B.mirror₁
  splitBeam := B.split₁
  χ := B.lasers.phase₁
  delay := T₁
```

### `PhyslibColdAtoms.Scattering.BraggBeams.flying₂`

The second atom of a pair, with the opposite momenta.

```lean
def PhyslibColdAtoms.Scattering.BraggBeams.flying₂ (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₂ : ℝ) : PhyslibColdAtoms.Scattering.FlyingAtom
```

Definition:

```lean
noncomputable def flying₂ (T₂ : ℝ) : FlyingAtom where
  c := M.ħ / (2 * M.m₂)
  c_pos := by have := M.ħ_pos; have := M.m₂_pos; positivity
  p := -p
  p' := -p'
  κ₀ := M.μ₂ • P₀
  mirror := B.lasers.mirror₂
  split := B.lasers.split₂
  mirrorBeam := B.mirror₂
  splitBeam := B.split₂
  χ := B.lasers.phase₂
  delay := T₂
```

### `PhyslibColdAtoms.Scattering.BraggBeams.flying₁_detuning`

Their detunings are the Doppler shifts of the model.

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.flying₁_detuning (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₁ : ℝ) : (B.flying₁ M P₀ p p' T₁).detuning = M.doppler₁ P₀ (p' - p) 0
```

### `PhyslibColdAtoms.Scattering.BraggBeams.flying₂_detuning`

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.flying₂_detuning (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₂ : ℝ) : (B.flying₂ M P₀ p p' T₂).detuning = fun κ => M.doppler₂ P₀ (p' - p) 0 (-κ)
```

### `PhyslibColdAtoms.Scattering.BraggBeams.flying₁_branches`

**The matrices of `BraggBeams.sequence` are those of the flying atoms.**

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.flying₁_branches (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₁ t φ : ℝ) (κ : PhyslibColdAtoms.Scattering.Space3) :
  (B.flying₁ M P₀ p p' T₁).branches t φ κ = (B.sequence M).first P₀ p p' (t + T₁) φ κ
```

### `PhyslibColdAtoms.Scattering.BraggBeams.flying₂_branches`

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.flying₂_branches (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₂ t φ : ℝ) (κ : PhyslibColdAtoms.Scattering.Space3) :
  (B.flying₂ M P₀ p p' T₂).branches t φ κ = (B.sequence M).second P₀ p p' (t + T₂) φ κ
```

## B. `S` from the four counts

### `PhyslibColdAtoms.Scattering.countCHSH`

`S` from the four counts for all laser phases.

```lean
def PhyslibColdAtoms.Scattering.countCHSH (N : ℝ → ℝ → Fin 2 → Fin 2 → ℝ) (a₀ a₁ b₀ b₁ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def countCHSH (N : ℝ → ℝ → Fin 2 → Fin 2 → ℝ) (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φ₁ φ₂ => corr (N φ₁ φ₂) / (N φ₁ φ₂ 0 0 + N φ₁ φ₂ 0 1 + N φ₁ φ₂ 1 0 + N φ₁ φ₂ 1 1)) a₀ a₁ b₀ b₁
```

### `PhyslibColdAtoms.Scattering.tendsto_countCHSH`

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_countCHSH {N : ℕ → ℝ → ℝ → Fin 2 → Fin 2 → ℝ}
  {N₀ : ℝ → ℝ → Fin 2 → Fin 2 → ℝ}
  (h :
    ∀ (φ₁ φ₂ : ℝ) (i j : Fin 2),
      Filter.Tendsto (fun n => N n φ₁ φ₂ i j) Filter.atTop (nhds (N₀ φ₁ φ₂ i j)))
  (h0 : ∀ (φ₁ φ₂ : ℝ), N₀ φ₁ φ₂ 0 0 + N₀ φ₁ φ₂ 0 1 + N₀ φ₁ φ₂ 1 0 + N₀ φ₁ φ₂ 1 1 ≠ 0)
  (a₀ a₁ b₀ b₁ : ℝ) :
  Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.countCHSH (N n) a₀ a₁ b₀ b₁) Filter.atTop
    (nhds (PhyslibColdAtoms.Scattering.countCHSH N₀ a₀ a₁ b₀ b₁))
```

Hypotheses:

- `h : ∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), Filter.Tendsto (fun n => N n φ₁ φ₂ i j) Filter.atTop (nhds (N₀ φ₁ φ₂ i j))`
- `h0 : ∀ (φ₁ φ₂ : ℝ), N₀ φ₁ φ₂ 0 0 + N₀ φ₁ φ₂ 0 1 + N₀ φ₁ φ₂ 1 0 + N₀ φ₁ φ₂ 1 1 ≠ 0`

### `PhyslibColdAtoms.Scattering.bothIn`

The selected momenta as a set of momenta of both atoms.

```lean
def PhyslibColdAtoms.Scattering.bothIn
  (D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)) :
  Set
    (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3)
```

Definition:

```lean
def bothIn (D : Set (Space3 × Space3)) : Set (Both Space3 Space3) := {κ | (κ.fst, κ.snd) ∈ D}
```

### `PhyslibColdAtoms.Scattering.measurableSet_bothIn`

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_bothIn
  {D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D) : MeasurableSet (PhyslibColdAtoms.Scattering.bothIn D)
```

Hypotheses:

- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.near_of_mem`

```lean
theorem PhyslibColdAtoms.Scattering.near_of_mem {p p' : PhyslibColdAtoms.Scattering.Space3}
  {D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (n : Fin 2 × Fin 2)
  {κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3}
  (h : κ ∈ PhyslibColdAtoms.Scattering.bothIn D) :
  PhyslibColdAtoms.Scattering.nearSelected p p' D Φ n κ =
    Φ (PhyslibColdAtoms.Scattering.site p p' n.1 + WithLp.fst κ)
      (-PhyslibColdAtoms.Scattering.site p p' n.2 + WithLp.snd κ)
```

Hypotheses:

- `h : κ ∈ PhyslibColdAtoms.Scattering.bothIn D`

### `PhyslibColdAtoms.Scattering.near_of_notMem`

```lean
theorem PhyslibColdAtoms.Scattering.near_of_notMem {p p' : PhyslibColdAtoms.Scattering.Space3}
  {D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (n : Fin 2 × Fin 2)
  {κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3}
  (h : κ ∉ PhyslibColdAtoms.Scattering.bothIn D) :
  PhyslibColdAtoms.Scattering.nearSelected p p' D Φ n κ = 0
```

Hypotheses:

- `h : κ ∉ PhyslibColdAtoms.Scattering.bothIn D`

### `PhyslibColdAtoms.Scattering.modelWave_zero`

A pair without a wave gives no counts.

```lean
theorem PhyslibColdAtoms.Scattering.modelWave_zero (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ t : ℝ)
  {ψ :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℂ}
  {κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3}
  (h : ∀ (n : Fin 2 × Fin 2), ψ n κ = 0) (i j : Fin 2) :
  PhyslibColdAtoms.Scattering.modelWave A₁ A₂ φ₁ φ₂ t ψ i j κ = 0
```

Hypotheses:

- `h : ∀ (n : Fin 2 × Fin 2), ψ n κ = 0`

### `PhyslibColdAtoms.Scattering.modelWave_split`

```lean
theorem PhyslibColdAtoms.Scattering.modelWave_split (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (φ₁ φ₂ t : ℝ)
  {p p' : PhyslibColdAtoms.Scattering.Space3} {W V : Set PhyslibColdAtoms.Scattering.Space3}
  (Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  {P x : PhyslibColdAtoms.Scattering.Space3} (hP : P ∈ W) (hx : x ∈ V) (i j : Fin 2) :
  PhyslibColdAtoms.Scattering.modelWave A₁ A₂ φ₁ φ₂ t
      (PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected W V) Φ) i j
      (WithLp.toLp 2 (M.split (P, x))) =
    PhyslibColdAtoms.Scattering.branchProb (A₁.branches t φ₁ (M.μ₁ • P + x))
      (A₂.branches t φ₂ (M.μ₂ • P - x))
      (fun n =>
        Φ (PhyslibColdAtoms.Scattering.site p p' n.1 + (M.split (P, x)).1)
          (-PhyslibColdAtoms.Scattering.site p p' n.2 + (M.split (P, x)).2))
      i j
```

Hypotheses:

- `hP : P ∈ W`
- `hx : x ∈ V`

### `PhyslibColdAtoms.Scattering.integral_window`

**The counts of the model over the selected momenta**, as an integral over the total momentum and the offset.

```lean
theorem PhyslibColdAtoms.Scattering.integral_window (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (φ₁ φ₂ t : ℝ)
  {p p' : PhyslibColdAtoms.Scattering.Space3} {W V : Set PhyslibColdAtoms.Scattering.Space3}
  (hW : MeasurableSet W) (hV : MeasurableSet V)
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hψ :
    ∀ (n : Fin 2 × Fin 2),
      ↑↑(ψ n) =ᵐ[MeasureTheory.volume]
        PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected W V) Φ n)
  (q : Fin 2 → Fin 2 → ℝ) :
  ∑ i,
      ∑ j,
        q i j *
          ∫ (κ :
            PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3) in
            PhyslibColdAtoms.Scattering.bothIn (M.selected W V),
            PhyslibColdAtoms.Scattering.modelWave A₁ A₂ φ₁ φ₂ t (fun n => ↑↑(ψ n)) i j κ =
    ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
      ∫ (x : PhyslibColdAtoms.Scattering.Space3) in V,
        ∑ i,
          ∑ j,
            q i j *
              PhyslibColdAtoms.Scattering.branchProb (A₁.branches t φ₁ (M.μ₁ • P + x))
                (A₂.branches t φ₂ (M.μ₂ • P - x))
                (fun n =>
                  Φ (PhyslibColdAtoms.Scattering.site p p' n.1 + (M.split (P, x)).1)
                    (-PhyslibColdAtoms.Scattering.site p p' n.2 + (M.split (P, x)).2))
                i j
```

Hypotheses:

- `hW : MeasurableSet W`
- `hV : MeasurableSet V`
- `hψ : ∀ (n : Fin 2 × Fin 2), ↑↑(ψ n) =ᵐ[MeasureTheory.volume] PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected W V) Φ n`

### `PhyslibColdAtoms.Scattering.four_eq`

The four amplitudes in the order of `fourPair`.

```lean
theorem PhyslibColdAtoms.Scattering.four_eq (p p' : PhyslibColdAtoms.Scattering.Space3)
  (Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) :
  (fun n =>
      Φ (PhyslibColdAtoms.Scattering.site p p' n.1 + y.1)
        (-PhyslibColdAtoms.Scattering.site p p' n.2 + y.2)) =
    PhyslibColdAtoms.Scattering.fourPair (Φ (p + y.1) (-p + y.2)) (Φ (p + y.1) (-p' + y.2))
      (Φ (p' + y.1) (-p + y.2)) (Φ (p' + y.1) (-p' + y.2))
```

### `PhyslibColdAtoms.Scattering.windowCHSH_eq_countCHSH`

**`windowCHSH` is `S` from the four counts of the model.**

```lean
theorem PhyslibColdAtoms.Scattering.windowCHSH_eq_countCHSH {M : PhyslibColdAtoms.Scattering.TwoMasses}
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t T₁ T₂ : ℝ) {W V : Set PhyslibColdAtoms.Scattering.Space3} (hW : MeasurableSet W)
  (hV : MeasurableSet V)
  {Ψ Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ : PhyslibColdAtoms.Scattering.IsWaveOfPair M t Ψ Φ)
  {ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hψ :
    ∀ (n : Fin 2 × Fin 2),
      ↑↑(ψ n) =ᵐ[MeasureTheory.volume]
        PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected W V) Φ n)
  (a₀ a₁ b₀ b₁ : ℝ) :
  PhyslibColdAtoms.Scattering.windowCHSH M (B.sequence M) W P₀ t T₁ T₂ Ψ p p' V a₀ a₁ b₀ b₁ =
    PhyslibColdAtoms.Scattering.countCHSH
      (fun φ₁ φ₂ i j =>
        ∫ (κ :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3) in
          PhyslibColdAtoms.Scattering.bothIn (M.selected W V),
          PhyslibColdAtoms.Scattering.modelWave (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁
            φ₂ t (fun n => ↑↑(ψ n)) i j κ)
      a₀ a₁ b₀ b₁
```

Hypotheses:

- `hW : MeasurableSet W`
- `hV : MeasurableSet V`
- `hΦ : PhyslibColdAtoms.Scattering.IsWaveOfPair M t Ψ Φ`
- `hψ : ∀ (n : Fin 2 × Fin 2), ↑↑(ψ n) =ᵐ[MeasureTheory.volume] PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected W V) Φ n`

## C. Free flight before the pulses

### `PhyslibColdAtoms.Scattering.pairPhase`

The phases of free flight during the time `t`.

```lean
def PhyslibColdAtoms.Scattering.pairPhase (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (t : ℝ)
  (i : Fin 2 × Fin 2)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ℂ
```

Definition:

```lean
noncomputable def pairPhase (t : ℝ) (i : Fin 2 × Fin 2) (κ : Both Space3 Space3) : ℂ := ph (-(t * A₁.kinetic i.1 κ.fst)) * ph (-(t * A₂.kinetic i.2 κ.snd))
```

### `PhyslibColdAtoms.Scattering.tame_pairPhase`

```lean
theorem PhyslibColdAtoms.Scattering.tame_pairPhase (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (t : ℝ)
  (i : Fin 2 × Fin 2) :
  PhyslibColdAtoms.Scattering.Tame (PhyslibColdAtoms.Scattering.pairPhase A₁ A₂ t i)
```

### `PhyslibColdAtoms.Scattering.norm_pairPhase`

```lean
theorem PhyslibColdAtoms.Scattering.norm_pairPhase (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (t : ℝ)
  (i : Fin 2 × Fin 2)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ‖PhyslibColdAtoms.Scattering.pairPhase A₁ A₂ t i κ‖ = 1
```

### `PhyslibColdAtoms.Scattering.mult_energy`

In the frame that turns with the lasers, free flight only gets phases that don't depend on the momenta.

```lean
theorem PhyslibColdAtoms.Scattering.mult_energy (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (t : ℝ)
  (i : Fin 2 × Fin 2)
  (f :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))) :
  (PhyslibColdAtoms.Scattering.mult fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
          (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
      f =
    PhyslibQuantumMechanics.Bragg.ph (t * (![0, A₁.freq] i.1 + ![0, A₂.freq] i.2)) •
      (PhyslibColdAtoms.Scattering.mult (PhyslibColdAtoms.Scattering.pairPhase A₁ A₂ t i)) f
```

### `PhyslibColdAtoms.Scattering.integral_modelWave_free`

The counts of the model for a wave after free flight.

```lean
theorem PhyslibColdAtoms.Scattering.integral_modelWave_free (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ t : ℝ)
  (D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i j : Fin 2) :
  ∫ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3) in
      D,
      PhyslibColdAtoms.Scattering.modelWave A₁ A₂ φ₁ φ₂ t
        (fun n =>
          ↑↑((PhyslibColdAtoms.Scattering.mult (PhyslibColdAtoms.Scattering.pairPhase A₁ A₂ t n))
                (f n)))
        i j κ =
    ∫ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3) in
      D, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) t i j κ
```

### `PhyslibColdAtoms.Scattering.sum_modelCount`

The four counts of the model add up to the number of pairs with momenta in `D`.

```lean
theorem PhyslibColdAtoms.Scattering.sum_modelCount (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ : ℝ)
  (D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  (((∫ (κ :
            PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3) in
            D, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 0 0 κ) +
          ∫ (κ :
            PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3) in
            D, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 0 1 κ) +
        ∫ (κ :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3) in
          D, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 1 0 κ) +
      ∫ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3) in
        D, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 1 1 κ =
    ∫ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3) in
      D, ‖↑↑(f (0, 0)) κ‖ ^ 2 + ‖↑↑(f (1, 1)) κ‖ ^ 2 + (‖↑↑(f (0, 1)) κ‖ ^ 2 + ‖↑↑(f (1, 0)) κ‖ ^ 2)
```

### `PhyslibColdAtoms.Scattering.ae_zero_of_sum`

Without pairs in `D` all four amplitudes vanish there.

```lean
theorem PhyslibColdAtoms.Scattering.ae_zero_of_sum
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (h :
    ∫ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3) in
        D,
        ‖↑↑(f (0, 0)) κ‖ ^ 2 + ‖↑↑(f (1, 1)) κ‖ ^ 2 +
          (‖↑↑(f (0, 1)) κ‖ ^ 2 + ‖↑↑(f (1, 0)) κ‖ ^ 2) =
      0) :
  ∀ᵐ (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3),
    κ ∈ D → ∀ (i : Fin 2 × Fin 2), ↑↑(f i) κ = 0
```

Hypotheses:

- `mD : MeasurableSet D`
- `h : ∫ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3) in D, ‖↑↑(f (0, 0)) κ‖ ^ 2 + ‖↑↑(f (1, 1)) κ‖ ^ 2 + (‖↑↑(f (0, 1)) κ‖ ^ 2 + ‖↑↑(f (1, 0)) κ‖ ^ 2) = 0`

## D. The wave of the collision before the pulses

### `PhyslibColdAtoms.Scattering.LongTail.memLp_near_final`

The final momenta near the selected ones are square-integrable.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.memLp_near_final {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (p p' : PhyslibColdAtoms.Scattering.Space3)
  {E : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE : MeasurableSet E) (n : Fin 2 × Fin 2) :
  MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.nearSelected p p' E G n) 2 MeasureTheory.volume
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `mE : MeasurableSet E`

### `PhyslibColdAtoms.Scattering.LongTail.ofReal_norm_near_sub_le`

**How far each of the four waves near the selected momenta is from its final form**: at most as far as the whole wave of the pair.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.ofReal_norm_near_sub_le
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₁ T₂ : ℝ)
  {E :
    Fin 2 × Fin 2 → Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)) {t : ℝ}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    PhyslibColdAtoms.Scattering.IsWaveOfPair M t
      (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ)
  {ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hψ :
    ∀ (i : Fin 2 × Fin 2),
      ↑↑(ψ i) =ᵐ[MeasureTheory.volume] PhyslibColdAtoms.Scattering.nearSelected p p' (E i) Φ i)
  (i : Fin 2 × Fin 2) :
  ENNReal.ofReal
      (‖ψ i -
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                    (-(t * (B.flying₁ M P₀ p p' T₁).kinetic i.1 (WithLp.fst κ))) *
                  PhyslibQuantumMechanics.Bragg.ph
                    (-(t * (B.flying₂ M P₀ p p' T₂).kinetic i.2 (WithLp.snd κ))))
              (MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i)
                ⋯)‖ ^
        2) ≤
    ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
      ‖PhyslibColdAtoms.Scattering.LongTail.waveGap M t Φ G (M.split y).1 (M.split y).2‖ₑ ^ 2
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)`
- `hΦ : PhyslibColdAtoms.Scattering.IsWaveOfPair M t (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ`
- `hψ : ∀ (i : Fin 2 × Fin 2), ↑↑(ψ i) =ᵐ[MeasureTheory.volume] PhyslibColdAtoms.Scattering.nearSelected p p' (E i) Φ i`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_near`

**Long after the collision the four waves near the selected momenta have fixed momenta and free phases.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_near {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₁ T₂ : ℝ)
  {E :
    Fin 2 × Fin 2 → Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {Φ : ℕ → PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    ∀ (n : ℕ),
      PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n)
        (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n))
  {ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hψ :
    ∀ (n : ℕ) (i : Fin 2 × Fin 2),
      ↑↑(ψ n i) =ᵐ[MeasureTheory.volume]
        PhyslibColdAtoms.Scattering.nearSelected p p' (E i) (Φ n) i) :
  Filter.Tendsto
    (fun n =>
      ‖ψ n - fun i =>
          (PhyslibColdAtoms.Scattering.mult
              (PhyslibColdAtoms.Scattering.pairPhase (B.flying₁ M P₀ p p' T₁)
                (B.flying₂ M P₀ p p' T₂) (t n) i))
            (MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯)‖)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
- `hψ : ∀ (n : ℕ) (i : Fin 2 × Fin 2), ↑↑(ψ n i) =ᵐ[MeasureTheory.volume] PhyslibColdAtoms.Scattering.nearSelected p p' (E i) (Φ n) i`

### `PhyslibColdAtoms.Scattering.LongTail.near_final_ne_zero`

Some pairs have the selected momenta, so the detectors see something.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.near_final_ne_zero {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (p p' : PhyslibColdAtoms.Scattering.Space3) {W V : Set PhyslibColdAtoms.Scattering.Space3}
  (hW : MeasurableSet W) (hV : MeasurableSet V)
  (held :
    0 <
      ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
        PhyslibColdAtoms.Scattering.selWeight p p' V
          ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))) :
  ¬∀ᵐ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3),
      ∀ (n : Fin 2 × Fin 2),
        PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected W V) G n κ = 0
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hW : MeasurableSet W`
- `hV : MeasurableSet V`
- `held : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W, PhyslibColdAtoms.Scattering.selWeight p p' V ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))`
