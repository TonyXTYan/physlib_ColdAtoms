# `S > 2√2 - δ` with a force between the atoms at all times

Module `PhyslibColdAtoms.Scattering.ForcedBell`, source [`PhyslibColdAtoms/Scattering/ForcedBell.lean`](../../../PhyslibColdAtoms/Scattering/ForcedBell.lean).

## Overview

`PairForce` shows that a long flight with a force between the atoms ends as without it. So the counts come as close as we like to those without the force, and `S` with them.

## Key results

* `sum_abs_sq_sub_le` : how far the counts of two flights can be apart.
* `abs_corr_sub_le_of_counts` : how far their correlations then are.
* `LongTail.forced_square_chsh_all` : **`S > 2√2 - δ` with a force between the atoms**, during the pulses and on the way between them.

## Hypotheses

Those of `SquareBell` and `PairForce`.

## A. Counts of flights that end close to each other

### `PhyslibColdAtoms.Scattering.sum_abs_sq_sub_le`

**The counts of two flights that end close to each other.**

```lean
theorem PhyslibColdAtoms.Scattering.sum_abs_sq_sub_le.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] {D : Set S} (mD : MeasurableSet D)
  (x y : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ∑ j, |PhyslibColdAtoms.Scattering.countIn D (x j) - PhyslibColdAtoms.Scattering.countIn D (y j)| ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (x - y) *
      (PhyslibColdAtoms.Scattering.sizeOf₂ (x - y) + 2 * PhyslibColdAtoms.Scattering.sizeOf₂ y)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.abs_corr_sub_le_of_counts`

**Counts that differ by a part `y` have correlations that differ by at most `2y`.**

```lean
theorem PhyslibColdAtoms.Scattering.abs_corr_sub_le_of_counts {N N' : Fin 2 → Fin 2 → ℝ} {y : ℝ}
  (hN : ∀ (i j : Fin 2), 0 ≤ N i j) (pos : 0 < PhyslibColdAtoms.Scattering.total N')
  (h : ∑ i, ∑ j, |N i j - N' i j| ≤ y * PhyslibColdAtoms.Scattering.total N') :
  |PhyslibQuantumMechanics.Bell.corr N / PhyslibColdAtoms.Scattering.total N -
        PhyslibQuantumMechanics.Bell.corr N' / PhyslibColdAtoms.Scattering.total N'| ≤
    2 * y
```

Hypotheses:

- `hN : ∀ (i j : Fin 2), 0 ≤ N i j`
- `pos : 0 < PhyslibColdAtoms.Scattering.total N'`
- `h : ∑ i, ∑ j, |N i j - N' i j| ≤ y * PhyslibColdAtoms.Scattering.total N'`

### `PhyslibColdAtoms.Scattering.sum_rung₂_le`

The four outcomes among all pairs of states.

```lean
theorem PhyslibColdAtoms.Scattering.sum_rung₂_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] {g : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℝ}
  (h : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), 0 ≤ g j) :
  ∑ i, g (PhyslibColdAtoms.Scattering.rung₂ i) ≤ ∑ j, g j
```

Hypotheses:

- `h : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), 0 ≤ g j`

### `PhyslibColdAtoms.Scattering.otherPairs_le`

The pairs in other states, for two flights that end close to each other.

```lean
theorem PhyslibColdAtoms.Scattering.otherPairs_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂]
  (x y :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.otherPairs x ≤
    PhyslibColdAtoms.Scattering.otherPairs y +
      2 *
        (PhyslibColdAtoms.Scattering.sizeOf₂ (x - y) *
          (PhyslibColdAtoms.Scattering.sizeOf₂ (x - y) + 2 * PhyslibColdAtoms.Scattering.sizeOf₂ y))
```

## B. Flights through the lasers

### `PhyslibColdAtoms.Scattering.AtomLasers.ForcedFlight`

The flight of a pair through the lasers of its two atoms, with the force `F` between them at all times.

```lean
abbrev PhyslibColdAtoms.Scattering.AtomLasers.ForcedFlight {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type}
  {B₁ B₂ : ℝ} (k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁)
  (k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂)
  (F : PhyslibColdAtoms.Scattering.PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) (c₁ : C₁) (c₂ : C₂)
  (t σ ρ₀ ρ' φ₁ φ₂ : ℝ)
  (a c b :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))) :
  Prop
```

Definition:

```lean
abbrev AtomLasers.ForcedFlight (F : PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) (c₁ : C₁) (c₂ : C₂) (t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (a c b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : Prop :=
  ForcedPulses F (k₁.mirror c₁) (k₁.split c₁ φ₁) (k₂.mirror c₂) (k₂.split c₂ φ₂) t (2 * t) σ ρ₀ ρ' a c b
```

### `PhyslibColdAtoms.Scattering.AtomLasers.tendsto_forced_flight`

**A long flight through the lasers with the force ends as without it.** The start has the two states of each atom alone, and they settle to `f`.

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.tendsto_forced_flight {ρ₁ ρ₂ : Type} [Fintype ρ₁]
  [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {C₁ C₂ : Type} {B₁ B₂ : ℝ} {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂}
  (F : PhyslibColdAtoms.Scattering.PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) {α₁ α₂ : ℝ} (a0 : 0 < α₁)
  (kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i))
  (kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i))
  {σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) {φ₁ φ₂ : ℝ}
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hψ :
    Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0))
  {c₁ : C₁} {c₂ : C₂}
  {a' b' a c b :
    ℕ →
      ℝ →
        (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (plain : ∀ (n : ℕ), k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a' n) (b' n))
  (forced : ∀ (n : ℕ), k₁.ForcedFlight k₂ F c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (c n) (b n))
  (h' : ∀ (n : ℕ), a' n 0 = PhyslibColdAtoms.Scattering.extend (ψ n))
  (h : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (ψ n)) :
  Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (b n ρ' - b' n ρ')) Filter.atTop
    (nhds 0)
```

Hypotheses:

- `a0 : 0 < α₁`
- `kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i)`
- `kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i)`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hψ : Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
- `plain : ∀ (n : ℕ), k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a' n) (b' n)`
- `forced : ∀ (n : ℕ), k₁.ForcedFlight k₂ F c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (c n) (b n)`
- `h' : ∀ (n : ℕ), a' n 0 = PhyslibColdAtoms.Scattering.extend (ψ n)`
- `h : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (ψ n)`

### `PhyslibColdAtoms.Scattering.AtomLasers.eventually_forced`

**After long flights the counts are those without the force**, up to any small part `ε` of the pairs, and no more pairs are in other states.

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.eventually_forced {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type}
  {B₁ B₂ : ℝ} {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂}
  (F : PhyslibColdAtoms.Scattering.PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) {α₁ α₂ : ℝ} (a0 : 0 < α₁)
  (kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i))
  (kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i))
  {σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) {φ₁ φ₂ : ℝ}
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
  {ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hψ :
    Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0))
  {c₁ : C₁} {c₂ : C₂}
  {a' b' a c b :
    ℕ →
      ℝ →
        (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (plain : ∀ (n : ℕ), k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a' n) (b' n))
  (forced : ∀ (n : ℕ), k₁.ForcedFlight k₂ F c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (c n) (b n))
  (h' : ∀ (n : ℕ), a' n 0 = PhyslibColdAtoms.Scattering.extend (ψ n))
  (h : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (ψ n)) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∑ i,
          |PhyslibColdAtoms.Scattering.countIn D (b n ρ' (PhyslibColdAtoms.Scattering.rung₂ i)) -
              PhyslibColdAtoms.Scattering.countIn D
                (b' n ρ' (PhyslibColdAtoms.Scattering.rung₂ i))| ≤
        ε ∧
      PhyslibColdAtoms.Scattering.otherPairs (b n ρ') ≤
        PhyslibColdAtoms.Scattering.otherPairs (b' n ρ') + ε
```

Hypotheses:

- `a0 : 0 < α₁`
- `kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i)`
- `kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i)`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `mD : MeasurableSet D`
- `hψ : Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
- `plain : ∀ (n : ℕ), k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a' n) (b' n)`
- `forced : ∀ (n : ℕ), k₁.ForcedFlight k₂ F c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (c n) (b n)`
- `h' : ∀ (n : ℕ), a' n 0 = PhyslibColdAtoms.Scattering.extend (ψ n)`
- `h : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (ψ n)`
- `hε : 0 < ε`

## C. `S` with the force

### `PhyslibColdAtoms.Scattering.LongTail.forced_square_chsh_all`

**`S` of a colliding pair with a force between its atoms at all times.** The lasers are near ideal, and the detectors may also count pairs in other states, `e`, in whatever way. When all flights of the two states alone end with almost
`S = 2√2` (`two`), the real lasers with the force give `S > 2√2 - δ`, if the lasers change the amplitudes by at most the part `z` and its square is at most `δ/72`. The force costs nothing in the limit of long flights.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.forced_square_chsh_all {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ}
  (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) {C B₁ B₂ z : ℝ}
  (P₀ : PhyslibColdAtoms.Scattering.Space3) {p p' : PhyslibColdAtoms.Scattering.Space3}
  (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} {C₁ C₂ : Type}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ C₂ B₂} (z0 : 0 ≤ z)
  (W : PhyslibColdAtoms.Scattering.PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) {α₁ α₂ : ℝ} (a0 : 0 < α₁)
  (kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i))
  (kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i))
  (hC :
    ∀ (κ : PhyslibColdAtoms.Scattering.Space3),
      (B.flying₁ M P₀ p p' T₁).mirrorBeam.strength κ ≤ C ∧
        (B.flying₁ M P₀ p p' T₁).splitBeam.strength κ ≤ C ∧
          (B.flying₂ M P₀ p p' T₂).mirrorBeam.strength κ ≤ C ∧
            (B.flying₂ M P₀ p p' T₂).splitBeam.strength κ ≤ C)
  {«δ» : ℝ} (hδ : 0 < «δ») (hδ' : «δ» ≤ 1 / 5) (off : z ^ 2 ≤ «δ» / 72)
  (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
  (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂)
  (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
  (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ}
  (N :
    k₁.Near k₂
      (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) σ ρ₀ ρ'
      z)
  (held :
    0 <
      ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w,
        PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η)
          ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)))
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {Φ : ℕ → PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    ∀ (n : ℕ),
      PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n)
        (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n))
  {a₀ a₁ b₀ b₁ : ℝ}
  (two :
    ∀
      {a b :
        ℝ →
          ℝ →
            ℕ →
              ℝ →
                Fin 2 × Fin 2 →
                  ↥(PhyslibColdAtoms.Scattering.Packet
                      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                        PhyslibColdAtoms.Scattering.Space3))},
      (∀ (φ₁ φ₂ : ℝ) (m : ℕ),
          PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)
            (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
        (∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2),
            ↑↑(a φ₁ φ₂ m 0 i) =ᵐ[MeasureTheory.volume] fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                  (t m *
                    (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 +
                      ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
                PhyslibColdAtoms.Scattering.nearSelected p p'
                  (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) →
          ∀ᶠ (m : ℕ) in Filter.atTop,
            2 * √2 - «δ» / 7200 <
              PhyslibColdAtoms.Scattering.countCHSH
                (fun φ₁ φ₂ i j =>
                  PhyslibColdAtoms.Scattering.countIn
                    (PhyslibColdAtoms.Scattering.bothIn
                      (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
                    (b φ₁ φ₂ m ρ' (i, j)))
                a₀ a₁ b₀ b₁)
  {c₁ : C₁} {c₂ : C₂}
  {a c b :
    ℝ →
      ℝ →
        ℕ →
          ℝ →
            (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
              ↥(PhyslibColdAtoms.Scattering.Packet
                  (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                    PhyslibColdAtoms.Scattering.Space3))}
  (fly :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ),
      k₁.ForcedFlight k₂ W c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (c φ₁ φ₂ m) (b φ₁ φ₂ m))
  (start :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2),
      ↑↑(a φ₁ φ₂ m 0 (PhyslibColdAtoms.Scattering.rung₂ i)) =ᵐ[MeasureTheory.volume] fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
            (t m *
              (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
          PhyslibColdAtoms.Scattering.nearSelected p p'
            (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ)
  (empty :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      (∀ (i : Fin 2 × Fin 2), j ≠ PhyslibColdAtoms.Scattering.rung₂ i) → a φ₁ φ₂ m 0 j = 0) :
  ∀ᶠ (m : ℕ) in Filter.atTop,
    ∀ (e : ℝ → ℝ → Fin 2 → Fin 2 → ℝ),
      (∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), 0 ≤ e φ₁ φ₂ i j) →
        (∀ (φ₁ φ₂ : ℝ),
            PhyslibColdAtoms.Scattering.total (e φ₁ φ₂) ≤
              PhyslibColdAtoms.Scattering.otherPairs (b φ₁ φ₂ m ρ')) →
          2 * √2 - «δ» <
            PhyslibColdAtoms.Scattering.countCHSH
              (fun φ₁ φ₂ i j =>
                PhyslibColdAtoms.Scattering.countIn
                    (PhyslibColdAtoms.Scattering.bothIn
                      (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
                    (b φ₁ φ₂ m ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))) +
                  e φ₁ φ₂ i j)
              a₀ a₁ b₀ b₁
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hp : p ≠ p'`
- `z0 : 0 ≤ z`
- `a0 : 0 < α₁`
- `kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i)`
- `kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i)`
- `hC : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (B.flying₁ M P₀ p p' T₁).mirrorBeam.strength κ ≤ C ∧ (B.flying₁ M P₀ p p' T₁).splitBeam.strength κ ≤ C ∧ (B.flying₂ M P₀ p p' T₂).mirrorBeam.strength κ ≤ C ∧ (B.flying₂ M P₀ p p' T₂).splitBeam.strength κ ≤ C`
- `hδ : 0 < «δ»`
- `hδ' : «δ» ≤ 1 / 5`
- `off : z ^ 2 ≤ «δ» / 72`
- `g₁ : B.lasers.mirror₁.duration ≤ σ`
- `g₂ : B.lasers.mirror₂.duration ≤ σ`
- `j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁`
- `j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂`
- `g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ'`
- `g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ'`
- `N : k₁.Near k₂ (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) σ ρ₀ ρ' z`
- `held : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w, PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η) ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
- `two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))}, (∀ (φ₁ φ₂ : ℝ) (m : ℕ), PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(a φ₁ φ₂ m 0 i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) → ∀ᶠ (m : ℕ) in Filter.atTop, 2 * √2 - «δ» / 7200 < PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁`
- `fly : ∀ (φ₁ φ₂ : ℝ) (m : ℕ), k₁.ForcedFlight k₂ W c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (c φ₁ φ₂ m) (b φ₁ φ₂ m)`
- `start : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(a φ₁ φ₂ m 0 (PhyslibColdAtoms.Scattering.rung₂ i)) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ`
- `empty : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), (∀ (i : Fin 2 × Fin 2), j ≠ PhyslibColdAtoms.Scattering.rung₂ i) → a φ₁ φ₂ m 0 j = 0`
