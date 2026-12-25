# Lasers with a phase that wanders during a pulse

Module `PhyslibColdAtoms.Scattering.SweptLasers`, source [`PhyslibColdAtoms/Scattering/SweptLasers.lean`](../../../PhyslibColdAtoms/Scattering/SweptLasers.lean).

## Overview

So far the lasers had one frequency during a pulse. A real laser is swept or noisy. Its phase at the time `s` is then `φ + ϑ s`, with a wander `ϑ` whose derivative is how far the frequency is off. In the
equation of motion only the strength of the laser changes: a step up the ladder gets the further phase `ϑ s` and a step down the opposite one. The energies stay those of the right frequency.

Two lasers whose strengths are close move the atoms nearly alike, at all times and for any number of states. This bound needs no long flight and no small Doppler shift.

## Key results

* `sizeOf₂_lasers_le` : **how far the atoms in two different lasers get away from each other.**
* `swept` : a laser beam on a ladder of momentum states whose phase wanders.
* `sum_swept_le` : a wander of at most `θ` changes the strengths at each rung by at most the part `θ`.
* `driftPhase`, `abs_driftPhase_le` : a frequency that is off by at most `N` during a pulse of duration `d` takes the phase at most `N d/2` from its value in the middle of the pulse.
* `abs_sweep_le` : for a linear sweep at the rate `r` it is at most `|r| d²/8`.

## Hypotheses

The same wander for all atoms in the beam and for all steps of the ladder. It is a given function of time, so the atoms don't act back on the laser.

## A. Two lasers with different strengths

### `PhyslibColdAtoms.Scattering.sqrt_sum_sq_le`

A sum over the ways into each state, in the mean square.

```lean
theorem PhyslibColdAtoms.Scattering.sqrt_sum_sq_le.{u_2} {ι : Type u_2} [Fintype ι] {c : ι → ι → ℝ}
  (c0 : ∀ (i j : ι), 0 ≤ c i j) {C : ℝ} (row : ∀ (i : ι), ∑ j, c i j ≤ C)
  (col : ∀ (j : ι), ∑ i, c i j ≤ C) (C0 : 0 ≤ C) (x : ι → ℝ) :
  √(∑ i, (∑ j, c i j * x j) ^ 2) ≤ C * √(∑ j, x j ^ 2)
```

Hypotheses:

- `c0 : ∀ (i j : ι), 0 ≤ c i j`
- `row : ∀ (i : ι), ∑ j, c i j ≤ C`
- `col : ∀ (j : ι), ∑ i, c i j ≤ C`
- `C0 : 0 ≤ C`

### `PhyslibColdAtoms.Scattering.sizeOf₂_push_sub_le`

How differently two lasers push the same atoms, in the mean square. The bound doesn't grow with the number of states.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_push_sub_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L L' : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (B0 : 0 ≤ B)
  (hL : L.Regular A B) (e1 : L'.energy = L.energy) (e2 : L'.profile = L.profile) (T : ℝ) {s C : ℝ}
  (C0 : 0 ≤ C) (row : ∀ (i : ι), ∑ j, ‖L.strength i j s - L'.strength i j s‖ ≤ C)
  (col : ∀ (j : ι), ∑ i, ‖L.strength i j s - L'.strength i j s‖ ≤ C)
  (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (L.push T s x - L'.push T s x) ≤
    B * C * PhyslibColdAtoms.Scattering.sizeOf₂ x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `B0 : 0 ≤ B`
- `hL : L.Regular A B`
- `e1 : L'.energy = L.energy`
- `e2 : L'.profile = L.profile`
- `C0 : 0 ≤ C`
- `row : ∀ (i : ι), ∑ j, ‖L.strength i j s - L'.strength i j s‖ ≤ C`
- `col : ∀ (j : ι), ∑ i, ‖L.strength i j s - L'.strength i j s‖ ≤ C`

### `PhyslibColdAtoms.Scattering.sizeOf₂_lasers_le`

**How far the atoms in two different lasers get away from each other**, at any time and for any number of states. `c s` bounds the difference of the strengths.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_lasers_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L L' : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (B0 : 0 ≤ B)
  (hL : L.Regular A B) (hH : L.Hermitian) (hL' : L'.Regular A B) (hH' : L'.Hermitian)
  (e1 : L'.energy = L.energy) (e2 : L'.profile = L.profile) {T s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
  {a a' : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} (ha : L.Moves T s₀ s₁ a)
  (ha' : L'.Moves T s₀ s₁ a') {c H : ℝ → ℝ} (c0 : ∀ (s : ℝ), 0 ≤ c s)
  (cH : ContinuousOn H (Set.Icc s₀ s₁))
  (dH : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt H (c s) (Set.Ici s) s)
  (row : ∀ (s : ℝ) (i : ι), ∑ j, ‖L.strength i j s - L'.strength i j s‖ ≤ c s)
  (col : ∀ (s : ℝ) (j : ι), ∑ i, ‖L.strength i j s - L'.strength i j s‖ ≤ c s) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (a s₁ - a' s₁) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (a s₀ - a' s₀) +
      B * (H s₁ - H s₀) * PhyslibColdAtoms.Scattering.sizeOf₂ (a' s₀)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `B0 : 0 ≤ B`
- `hL : L.Regular A B`
- `hH : L.Hermitian`
- `hL' : L'.Regular A B`
- `hH' : L'.Hermitian`
- `e1 : L'.energy = L.energy`
- `e2 : L'.profile = L.profile`
- `hs : s₀ ≤ s₁`
- `ha : L.Moves T s₀ s₁ a`
- `ha' : L'.Moves T s₀ s₁ a'`
- `c0 : ∀ (s : ℝ), 0 ≤ c s`
- `cH : ContinuousOn H (Set.Icc s₀ s₁)`
- `dH : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt H (c s) (Set.Ici s) s`
- `row : ∀ (s : ℝ) (i : ι), ∑ j, ‖L.strength i j s - L'.strength i j s‖ ≤ c s`
- `col : ∀ (s : ℝ) (j : ι), ∑ i, ‖L.strength i j s - L'.strength i j s‖ ≤ c s`

## B. A wandering phase

### `PhyslibColdAtoms.Scattering.norm_hop_sub_le`

The phase of a step changes by the change of the laser phase.

```lean
theorem PhyslibColdAtoms.Scattering.norm_hop_sub_le (φ x : ℝ) (m n : ℤ) :
  ‖PhyslibColdAtoms.Scattering.hop (φ + x) m n - PhyslibColdAtoms.Scattering.hop φ m n‖ ≤
    |x| * ((if m = n + 1 then 1 else 0) + if m = n - 1 then 1 else 0)
```

### `PhyslibColdAtoms.Scattering.norm_hop_symm`

```lean
theorem PhyslibColdAtoms.Scattering.norm_hop_symm (φ x : ℝ) (m n : ℤ) :
  ‖PhyslibColdAtoms.Scattering.hop (φ + x) m n - PhyslibColdAtoms.Scattering.hop φ m n‖ =
    ‖PhyslibColdAtoms.Scattering.hop (φ + x) n m - PhyslibColdAtoms.Scattering.hop φ n m‖
```

### `PhyslibColdAtoms.Scattering.sum_hop_sub_le`

```lean
theorem PhyslibColdAtoms.Scattering.sum_hop_sub_le.{u_1} {ι : Type u_1} [Fintype ι] {r : ι → ℤ}
  (hr : Function.Injective r) (φ x : ℝ) (n : ℤ) :
  ∑ i,
      ‖PhyslibColdAtoms.Scattering.hop (φ + x) (r i) n -
          PhyslibColdAtoms.Scattering.hop φ (r i) n‖ ≤
    2 * |x|
```

Hypotheses:

- `hr : Function.Injective r`

### `PhyslibColdAtoms.Scattering.swept`

**A laser beam on a ladder whose phase wanders during the pulse.** At the time `s` the laser phase is `φ + ϑ s`, so the laser frequency is off by the derivative of `ϑ`.

```lean
def PhyslibColdAtoms.Scattering.swept.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  (energy : Fin 2 ⊕ ρ → S → ℝ) (rung : ρ → ℤ) (P : PhyslibQuantumMechanics.Bragg.PulseShape)
  (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) (ϑ : ℝ → ℝ) : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) S
```

Definition:

```lean
noncomputable def swept (energy : Fin 2 ⊕ ρ → S → ℝ) (rung : ρ → ℤ) (P : PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) (ϑ : ℝ → ℝ) : Lasers (Fin 2 ⊕ ρ) S where
  energy := energy
  strength i j s := hop (φ + ϑ s) (rungs rung i) (rungs rung j) * ((if s ∈ Ico s₀ (s₀ + P.duration) then P.strength (s - s₀) / 2 else 0 : ℝ) : ℂ)
  profile _ _ v := g v
```

### `PhyslibColdAtoms.Scattering.swept_zero`

Without a wander it is the `ladder`.

```lean
theorem PhyslibColdAtoms.Scattering.swept_zero.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PhyslibQuantumMechanics.Bragg.PulseShape}
  {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} :
  (PhyslibColdAtoms.Scattering.swept energy rung P s₀ g φ fun x => 0) =
    PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ
```

### `PhyslibColdAtoms.Scattering.swept_regular`

```lean
theorem PhyslibColdAtoms.Scattering.swept_regular.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PhyslibQuantumMechanics.Bragg.PulseShape}
  {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} {ϑ : ℝ → ℝ} [NormedAddCommGroup S] {A B : ℝ}
  (h : (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).Regular A B) :
  (PhyslibColdAtoms.Scattering.swept energy rung P s₀ g φ ϑ).Regular A B
```

Hypotheses:

- `h : (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).Regular A B`

### `PhyslibColdAtoms.Scattering.swept_hermitian`

```lean
theorem PhyslibColdAtoms.Scattering.swept_hermitian.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PhyslibQuantumMechanics.Bragg.PulseShape}
  {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} {ϑ : ℝ → ℝ} :
  (PhyslibColdAtoms.Scattering.swept energy rung P s₀ g φ ϑ).Hermitian
```

### `PhyslibColdAtoms.Scattering.switched_swept`

```lean
theorem PhyslibColdAtoms.Scattering.switched_swept.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PhyslibQuantumMechanics.Bragg.PulseShape}
  {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} {ϑ : ℝ → ℝ} (cϑ : Continuous ϑ) :
  PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j =>
    (PhyslibColdAtoms.Scattering.swept energy rung P s₀ g φ ϑ).strength i j s
```

Hypotheses:

- `cϑ : Continuous ϑ`

### `PhyslibColdAtoms.Scattering.sum_swept_le`

How much a wander of at most `θ` changes the strengths.

```lean
theorem PhyslibColdAtoms.Scattering.sum_swept_le.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PhyslibQuantumMechanics.Bragg.PulseShape}
  {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} {ϑ : ℝ → ℝ} [Fintype ρ]
  (hr : Function.Injective (PhyslibColdAtoms.Scattering.rungs rung)) {m m' θ : ℝ}
  (hP : PhyslibColdAtoms.Scattering.Gentle P m m')
  (hϑ : ∀ s ∈ Set.Ico s₀ (s₀ + P.duration), |ϑ s| ≤ θ) (j : Fin 2 ⊕ ρ) (s : ℝ) :
  ∑ i,
      ‖(PhyslibColdAtoms.Scattering.swept energy rung P s₀ g φ ϑ).strength i j s -
          (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).strength i j s‖ ≤
    θ * (m * if s ∈ Set.Ico s₀ (s₀ + P.duration) then 1 else 0)
```

Hypotheses:

- `hr : Function.Injective (PhyslibColdAtoms.Scattering.rungs rung)`
- `hP : PhyslibColdAtoms.Scattering.Gentle P m m'`
- `hϑ : ∀ s ∈ Set.Ico s₀ (s₀ + P.duration), |ϑ s| ≤ θ`

### `PhyslibColdAtoms.Scattering.swept_symm`

```lean
theorem PhyslibColdAtoms.Scattering.swept_symm.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PhyslibQuantumMechanics.Bragg.PulseShape}
  {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} {ϑ : ℝ → ℝ} (i j : Fin 2 ⊕ ρ) (s : ℝ) :
  ‖(PhyslibColdAtoms.Scattering.swept energy rung P s₀ g φ ϑ).strength i j s -
        (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).strength i j s‖ =
    ‖(PhyslibColdAtoms.Scattering.swept energy rung P s₀ g φ ϑ).strength j i s -
        (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).strength j i s‖
```

## C. A laser frequency that is off

### `PhyslibColdAtoms.Scattering.driftPhase`

**The phase of a laser whose frequency is off by `ν`**, counted from its phase at the time `c`.

```lean
def PhyslibColdAtoms.Scattering.driftPhase (ν : ℝ → ℝ) (c s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def driftPhase (ν : ℝ → ℝ) (c s : ℝ) : ℝ := ∫ x in c..s, ν x
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_driftPhase`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_driftPhase {ν : ℝ → ℝ} (cν : Continuous ν) (c s : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Scattering.driftPhase ν c) (ν s) s
```

Hypotheses:

- `cν : Continuous ν`

### `PhyslibColdAtoms.Scattering.continuous_driftPhase`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_driftPhase {ν : ℝ → ℝ} (cν : Continuous ν) (c : ℝ) :
  Continuous (PhyslibColdAtoms.Scattering.driftPhase ν c)
```

Hypotheses:

- `cν : Continuous ν`

### `PhyslibColdAtoms.Scattering.abs_driftPhase_le`

**A frequency that is off by at most `N` during a pulse of duration `d`** takes the phase at most `N d/2` from its value in the middle of the pulse.

```lean
theorem PhyslibColdAtoms.Scattering.abs_driftPhase_le {ν : ℝ → ℝ} {s₀ d N : ℝ}
  (hν : ∀ s ∈ Set.Icc s₀ (s₀ + d), |ν s| ≤ N) {s : ℝ} (hs : s ∈ Set.Icc s₀ (s₀ + d)) :
  |PhyslibColdAtoms.Scattering.driftPhase ν (s₀ + d / 2) s| ≤ N * (d / 2)
```

Hypotheses:

- `hν : ∀ s ∈ Set.Icc s₀ (s₀ + d), |ν s| ≤ N`
- `hs : s ∈ Set.Icc s₀ (s₀ + d)`

### `PhyslibColdAtoms.Scattering.abs_sweep_le`

**A linear sweep** by `r` per unit of time that has the right frequency in the middle of the pulse takes the phase at most `|r| d²/8` away.

```lean
theorem PhyslibColdAtoms.Scattering.abs_sweep_le {s₀ d : ℝ} (r : ℝ) {s : ℝ} (hs : s ∈ Set.Icc s₀ (s₀ + d)) :
  PhyslibColdAtoms.Scattering.driftPhase (fun x => r * (x - (s₀ + d / 2))) (s₀ + d / 2) s =
      r * (s - (s₀ + d / 2)) ^ 2 / 2 ∧
    |PhyslibColdAtoms.Scattering.driftPhase (fun x => r * (x - (s₀ + d / 2))) (s₀ + d / 2) s| ≤
      |r| * d ^ 2 / 8
```

Hypotheses:

- `hs : s ∈ Set.Icc s₀ (s₀ + d)`
