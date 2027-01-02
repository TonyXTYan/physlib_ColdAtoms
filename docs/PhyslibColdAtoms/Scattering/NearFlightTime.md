# After a flight of a given time, for lasers that are near ideal

Module `PhyslibColdAtoms.Scattering.NearFlightTime`, source [`PhyslibColdAtoms/Scattering/NearFlightTime.lean`](../../../PhyslibColdAtoms/Scattering/NearFlightTime.lean).

## Overview

`FlightTime` bounds the error of the two pulses after a flight of the time `t` for ideal pulses, which join two states of each atom. The lasers of a real atom join many more states: the excited state, the other momenta of the ladder and the states with photons. This file compares such lasers with the ideal ones after a flight of a
given time.

## Key results

* `pulse_close_le` : two pulses that act nearly alike at each momentum act nearly alike on a wave, also when the momentum gives the places only up to `O(1/t)`.
* `FlightNumbers.Cover` : the numbers of a flight bound all lasers of an atom.
* `FlightNumbers.nearCost` : what is lost because the flight is finite. It falls like `1/t`.
* `near_flight_le` : **after both pulses the pair is within `(2 (z₁ + z₂) + 4 (w₁ + w₂)) ‖f‖ + nearCost` of the ideal one.**

## Hypotheses

Those of `FlightTime`. The lasers of each atom are off by `z` for the mirror pulse and by `w` for the splitting pulse (`AtomLasers.Ideal`). They have a finite number of states, all with the kinetic energy of the atom, bounded strengths, and profiles that are sums of plane waves (`FlightNumbers.Cover`).

## A. One pulse

### `PhyslibColdAtoms.Scattering.extend_parts`

Parts that are each in one of the two states of an ideal pulse, among all states.

```lean
theorem PhyslibColdAtoms.Scattering.extend_parts.{u_1} {ρ₁ ρ₂ : Type} [DecidableEq ρ₁] [DecidableEq ρ₂]
  {β : Type u_1} [Fintype β]
  (θ :
    β →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ)
  (i : β → Fin 2 × Fin 2)
  (G :
    β →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.extend
      (PhyslibColdAtoms.Scattering.branchSum θ fun b => Pi.single (i b) (G b)) =
    PhyslibColdAtoms.Scattering.branchSum θ fun b =>
      Pi.single (PhyslibColdAtoms.Scattering.rung₂ (i b)) (G b)
```

### `PhyslibColdAtoms.Scattering.pulse_close_le`

**One pulse on a pair that is at several places, after a flight of the time `T`.** If the pulse takes each part almost where an ideal pulse takes it, up to a phase `γ`, then this holds for the whole, up to an error that falls like `1/T`. `d` is how far the pair is from the
sum of its parts when the pulse begins.

```lean
theorem PhyslibColdAtoms.Scattering.pulse_close_le.{u_1} {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {L₀ :
    PhyslibColdAtoms.Scattering.Lasers (Fin 2 × Fin 2)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {A B : ℝ} (hL : L.Regular A B) (hL₀ : L₀.Regular A B) (hA : 0 ≤ A) (hH : L.Hermitian)
  (hH₀ : L₀.Hermitian)
  {v :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3}
  {v₀ :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3}
  {a m n r : ℝ} (hR : L.Rated v a m n r) (hR₀ : L₀.Rated v₀ a m n r) {T τ : ℝ} (hT : 0 < T)
  (hτ : τ ≤ T) {β : Type u_1} [Fintype β]
  {Θ :
    β →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  (cΘ : ∀ (b : β), Measurable (Θ b))
  {u :
    β →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3}
  (cu : ∀ (b : β), Measurable (u b))
  (hΘ :
    ∀ (b : β)
      (η κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      |Θ b κ - Θ b (κ - T⁻¹ • η) - inner ℝ η (u b κ)| ≤ r * ‖η‖ ^ 2 / T)
  {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (hs' : ∀ s ∈ Set.Icc s₀ s₁, |s| ≤ τ)
  {W :
    β →
      ℝ →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
  (hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b))
  (W0 :
    ∀ (b : β)
      (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      W b s₀ κ = 1)
  {W₀ :
    β →
      ℝ →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
  (hW₀ : ∀ (b : β), L₀.Turns (u b) s₀ s₁ (W₀ b))
  (W0' :
    ∀ (b : β)
      (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      W₀ b s₀ κ = 1)
  {ℓ : ℝ} (gW : ∀ (b : β), PhyslibColdAtoms.Scattering.Sloped (W b) s₀ s₁ ℓ)
  (gW₀ : ∀ (b : β), PhyslibColdAtoms.Scattering.Sloped (W₀ b) s₀ s₁ ℓ) {i : β → Fin 2 × Fin 2}
  {G :
    β →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hG :
    ∀ (b : β),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(G b) κ = 0)
  {z : ℝ} (z0 : 0 ≤ z) {γ : ℂ} (hγ : ‖γ‖ = 1)
  (near :
    ∀ (b : β),
      ∀ κ ∈ D,
        ‖WithLp.toLp 2 fun j =>
              W b s₁ κ j (PhyslibColdAtoms.Scattering.rung₂ (i b)) -
                γ * PhyslibColdAtoms.Scattering.liftRung (W₀ b s₁ κ) (i b) j‖ ≤
          z)
  {N lam V : ℝ} (hN : ∀ (b : β), ‖G b‖ ≤ N)
  (hx : ∀ (b : β), PhyslibColdAtoms.Scattering.Steady T lam (G b))
  (hV :
    ∀ (b : β) (k : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Spread (v k) V (G b))
  (hV₀ : ∀ (b : β) (k : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Spread (v₀ k) V (G b))
  {y :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hy : L.Moves T s₀ s₁ y)
  {y₀ :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hy₀ : L₀.Moves T s₀ s₁ y₀) (start : y s₀ = PhyslibColdAtoms.Scattering.extend (y₀ s₀)) {d : ℝ}
  (start₀ :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (y₀ s₀ - PhyslibColdAtoms.Scattering.branchSum Θ fun b => Pi.single (i b) (G b)) ≤
      d) :
  PhyslibColdAtoms.Scattering.sizeOf₂
        (y₀ s₁ -
          PhyslibColdAtoms.Scattering.branchSum Θ fun b =>
            PhyslibColdAtoms.Scattering.turned (W₀ b s₁) (Pi.single (i b) (G b))) ≤
      d +
        (s₁ - s₀) *
          (2 *
            (↑(Fintype.card β) * (a * PhyslibColdAtoms.Scattering.placeRate m n r N V τ ℓ T lam))) ∧
    PhyslibColdAtoms.Scattering.sizeOf₂ (y s₁ - γ • PhyslibColdAtoms.Scattering.extend (y₀ s₁)) ≤
      z * ∑ b, ‖G b‖ +
        (2 * d +
          (s₁ - s₀) *
            ((√↑(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) *
              (↑(Fintype.card β) *
                (a * PhyslibColdAtoms.Scattering.placeRate m n r N V τ ℓ T lam))))
```

Hypotheses:

- `hL : L.Regular A B`
- `hL₀ : L₀.Regular A B`
- `hA : 0 ≤ A`
- `hH : L.Hermitian`
- `hH₀ : L₀.Hermitian`
- `hR : L.Rated v a m n r`
- `hR₀ : L₀.Rated v₀ a m n r`
- `hT : 0 < T`
- `hτ : τ ≤ T`
- `cΘ : ∀ (b : β), Measurable (Θ b)`
- `cu : ∀ (b : β), Measurable (u b)`
- `hΘ : ∀ (b : β) (η κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), |Θ b κ - Θ b (κ - T⁻¹ • η) - inner ℝ η (u b κ)| ≤ r * ‖η‖ ^ 2 / T`
- `hs : s₀ ≤ s₁`
- `hs' : ∀ s ∈ Set.Icc s₀ s₁, |s| ≤ τ`
- `hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b)`
- `W0 : ∀ (b : β) (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), W b s₀ κ = 1`
- `hW₀ : ∀ (b : β), L₀.Turns (u b) s₀ s₁ (W₀ b)`
- `W0' : ∀ (b : β) (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), W₀ b s₀ κ = 1`
- `gW : ∀ (b : β), PhyslibColdAtoms.Scattering.Sloped (W b) s₀ s₁ ℓ`
- `gW₀ : ∀ (b : β), PhyslibColdAtoms.Scattering.Sloped (W₀ b) s₀ s₁ ℓ`
- `hG : ∀ (b : β), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(G b) κ = 0`
- `z0 : 0 ≤ z`
- `hγ : ‖γ‖ = 1`
- `near : ∀ (b : β), ∀ κ ∈ D, ‖WithLp.toLp 2 fun j => W b s₁ κ j (PhyslibColdAtoms.Scattering.rung₂ (i b)) - γ * PhyslibColdAtoms.Scattering.liftRung (W₀ b s₁ κ) (i b) j‖ ≤ z`
- `hN : ∀ (b : β), ‖G b‖ ≤ N`
- `hx : ∀ (b : β), PhyslibColdAtoms.Scattering.Steady T lam (G b)`
- `hV : ∀ (b : β) (k : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Spread (v k) V (G b)`
- `hV₀ : ∀ (b : β) (k : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Spread (v₀ k) V (G b)`
- `hy : L.Moves T s₀ s₁ y`
- `hy₀ : L₀.Moves T s₀ s₁ y₀`
- `start : y s₀ = PhyslibColdAtoms.Scattering.extend (y₀ s₀)`
- `start₀ : PhyslibColdAtoms.Scattering.sizeOf₂ (y₀ s₀ - PhyslibColdAtoms.Scattering.branchSum Θ fun b => Pi.single (i b) (G b)) ≤ d`

### `PhyslibColdAtoms.Scattering.sizeOf₂_after_first`

**The flight from one pulse to the next.** Each part of the first pulse goes on as one part for each state in which it left the pulse.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_after_first.{u_1, u_2} {ι : Type u_1} {S : Type u_2} [Fintype ι]
  [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] {E : ι → S → ℝ} (mE : ∀ (i : ι), Measurable (E i)) {t : ℝ}
  {W : ι → S → Matrix ι ι ℂ} (f x y : ι → ↥(PhyslibColdAtoms.Scattering.Packet S))
  (flight :
    ∀ (i : ι),
      y i =
        (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * E i κ)))
          (x i)) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (y -
        PhyslibColdAtoms.Scattering.branchSum (fun c κ => t * (E c.1 κ + E c.2 κ)) fun c =>
          Pi.single c.2 ((PhyslibColdAtoms.Scattering.mult fun κ => W c.1 κ c.2 c.1) (f c.1))) =
    PhyslibColdAtoms.Scattering.sizeOf₂
      (x -
        PhyslibColdAtoms.Scattering.branchSum (fun j κ => t * E j κ) fun j =>
          PhyslibColdAtoms.Scattering.turned (W j) (Pi.single j (f j)))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mE : ∀ (i : ι), Measurable (E i)`
- `flight : ∀ (i : ι), y i = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * E i κ))) (x i)`

## B. What the numbers of a flight say of the lasers of an atom

### `PhyslibColdAtoms.Scattering.FlightNumbers.Cover`

**What the numbers `K` say of the lasers of an atom with all its states.** All strengths that act on one state add up to at most `K.a`, the beams are sums of plane waves with the numbers `K.m` and `K.n`, and the momenta of two states differ by at most `K.q`.

```lean
structure PhyslibColdAtoms.Scattering.FlightNumbers.Cover {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ C : Type} [Fintype ρ] {B : ℝ} (K : PhyslibColdAtoms.Scattering.FlightNumbers)
  (k : PhyslibColdAtoms.Scattering.AtomLasers A ρ C B) (c : C) : Prop
```

Definition:

```lean
structure FlightNumbers.Cover {A : FlyingAtom} {ρ C : Type} [Fintype ρ] {B : ℝ} (K : FlightNumbers) (k : AtomLasers A ρ C B) (c : C) : Prop where
  kinetic : ∀ i, FlyingAtom.Kinetic₁ A.c (k.energy i)
  kick : ∀ i j κ κ', |(k.energy i κ - k.energy j κ) - (k.energy i κ' - k.energy j κ')| ≤ 2 * K.r * K.q * ‖κ - κ'‖
  mirror_row : ∀ i s, ∑ j, ‖(k.mirror c).strength i j s‖ ≤ K.a
  mirror_col : ∀ j s, ∑ i, ‖(k.mirror c).strength i j s‖ ≤ K.a
  mirror_waves : ∀ i j, WaveSum ((k.mirror c).profile i j) K.m K.n
  split_row : ∀ φ i s, ∑ j, ‖(k.split c φ).strength i j s‖ ≤ K.a
  split_col : ∀ φ j s, ∑ i, ‖(k.split c φ).strength i j s‖ ≤ K.a
  split_waves : ∀ φ i j, WaveSum ((k.split c φ).profile i j) K.m K.n
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.Cover.exists_velocity`

**The velocities of an atom in all its states.** They differ from that in the first state by at most `2 r q`.

```lean
theorem PhyslibColdAtoms.Scattering.FlightNumbers.Cover.exists_velocity
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ C : Type} [Fintype ρ] {B : ℝ}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers}
  {k : PhyslibColdAtoms.Scattering.AtomLasers A ρ C B} {c : C} (h : K.Cover k c) (r0 : 0 ≤ K.r)
  (q0 : 0 ≤ K.q) (hr : A.c ≤ K.r) :
  ∃ v,
    (∀ (i : Fin 2 ⊕ ρ), Continuous (v i)) ∧
      (∀ (i : Fin 2 ⊕ ρ) (η κ : PhyslibColdAtoms.Scattering.Space3),
          |k.energy i κ - k.energy i (κ - η) - inner ℝ η (v i κ)| ≤ K.r * ‖η‖ ^ 2) ∧
        ∀ (i : Fin 2 ⊕ ρ) (κ : PhyslibColdAtoms.Scattering.Space3),
          ‖v i κ‖ ≤ ‖A.velocity 0 κ‖ + 2 * K.r * K.q
```

Hypotheses:

- `h : K.Cover k c`
- `r0 : 0 ≤ K.r`
- `q0 : 0 ≤ K.q`
- `hr : A.c ≤ K.r`

### `PhyslibColdAtoms.Scattering.FlightNumbers.Cover.rated`

The first pulse and its velocities, as `Lasers.Rated` wants them.

```lean
theorem PhyslibColdAtoms.Scattering.FlightNumbers.Cover.rated {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ C : Type} [Fintype ρ] {B : ℝ} {K : PhyslibColdAtoms.Scattering.FlightNumbers}
  {k : PhyslibColdAtoms.Scattering.AtomLasers A ρ C B} {c : C} (h : K.Cover k c) (r0 : 0 ≤ K.r)
  {v : Fin 2 ⊕ ρ → PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3}
  (cv : ∀ (i : Fin 2 ⊕ ρ), Continuous (v i))
  (sv :
    ∀ (i : Fin 2 ⊕ ρ) (η κ : PhyslibColdAtoms.Scattering.Space3),
      |k.energy i κ - k.energy i (κ - η) - inner ℝ η (v i κ)| ≤ K.r * ‖η‖ ^ 2) :
  (k.mirror c).Rated v K.a K.m K.n K.r ∧ ∀ (φ : ℝ), (k.split c φ).Rated v K.a K.m K.n K.r
```

Hypotheses:

- `h : K.Cover k c`
- `r0 : 0 ≤ K.r`
- `cv : ∀ (i : Fin 2 ⊕ ρ), Continuous (v i)`
- `sv : ∀ (i : Fin 2 ⊕ ρ) (η κ : PhyslibColdAtoms.Scattering.Space3), |k.energy i κ - k.energy i (κ - η) - inner ℝ η (v i κ)| ≤ K.r * ‖η‖ ^ 2`

## C. A pair

### `PhyslibColdAtoms.Scattering.pairLasers_col`

The strengths that act from one state of a pair add up like those of the atoms.

```lean
theorem PhyslibColdAtoms.Scattering.pairLasers_col.{u_1, u_2, u_3, u_4} {ι₁ : Type u_1} {ι₂ : Type u_2}
  {S₁ : Type u_3} {S₂ : Type u_4} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂}
  {a₁ a₂ : ℝ} (h₁ : ∀ (k : ι₁) (s : ℝ), ∑ i, ‖L₁.strength i k s‖ ≤ a₁)
  (h₂ : ∀ (k : ι₂) (s : ℝ), ∑ i, ‖L₂.strength i k s‖ ≤ a₂) (k : ι₁ × ι₂) (s : ℝ) :
  ∑ i, ‖(PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).strength i k s‖ ≤ a₁ + a₂
```

Hypotheses:

- `h₁ : ∀ (k : ι₁) (s : ℝ), ∑ i, ‖L₁.strength i k s‖ ≤ a₁`
- `h₂ : ∀ (k : ι₂) (s : ℝ), ∑ i, ‖L₂.strength i k s‖ ≤ a₂`

### `PhyslibColdAtoms.Scattering.Spread.larger`

A velocity that is larger by a constant at most.

```lean
theorem PhyslibColdAtoms.Scattering.Spread.larger.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {v v' : S → S}
  {V s : ℝ} {f : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h : PhyslibColdAtoms.Scattering.Spread v V f) (s0 : 0 ≤ s) (hv : ∀ (κ : S), ‖v' κ‖ ≤ ‖v κ‖ + s) :
  PhyslibColdAtoms.Scattering.Spread v' (V + s * ‖f‖) f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Spread v V f`
- `s0 : 0 ≤ s`
- `hv : ∀ (κ : S), ‖v' κ‖ ≤ ‖v κ‖ + s`

### `PhyslibColdAtoms.Scattering.pair_kick`

The energies of two states of a pair differ by what they differ by in both atoms.

```lean
theorem PhyslibColdAtoms.Scattering.pair_kick.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2} [DecidableEq ι₁]
  [DecidableEq ι₂] {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ PhyslibColdAtoms.Scattering.Space3}
  {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ PhyslibColdAtoms.Scattering.Space3} {w : ℝ}
  (w0 : 0 ≤ w)
  (h₁ :
    ∀ (i j : ι₁) (κ κ' : PhyslibColdAtoms.Scattering.Space3),
      |L₁.energy i κ - L₁.energy j κ - (L₁.energy i κ' - L₁.energy j κ')| ≤ w * ‖κ - κ'‖)
  (h₂ :
    ∀ (i j : ι₂) (κ κ' : PhyslibColdAtoms.Scattering.Space3),
      |L₂.energy i κ - L₂.energy j κ - (L₂.energy i κ' - L₂.energy j κ')| ≤ w * ‖κ - κ'‖)
  (i j : ι₁ × ι₂)
  (κ κ' :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  |(PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).energy i κ -
          (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).energy j κ -
        ((PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).energy i κ' -
          (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).energy j κ')| ≤
    2 * w * ‖κ - κ'‖
```

Hypotheses:

- `w0 : 0 ≤ w`
- `h₁ : ∀ (i j : ι₁) (κ κ' : PhyslibColdAtoms.Scattering.Space3), |L₁.energy i κ - L₁.energy j κ - (L₁.energy i κ' - L₁.energy j κ')| ≤ w * ‖κ - κ'‖`
- `h₂ : ∀ (i j : ι₂) (κ κ' : PhyslibColdAtoms.Scattering.Space3), |L₂.energy i κ - L₂.energy j κ - (L₂.energy i κ' - L₂.energy j κ')| ≤ w * ‖κ - κ'‖`

### `PhyslibColdAtoms.Scattering.pair_places`

The places of a pair change `2r` times as fast as its momenta.

```lean
theorem PhyslibColdAtoms.Scattering.pair_places {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r : ℝ}
  (r₁ : A₁.c ≤ r) (r₂ : A₂.c ≤ r)
  {κ κ' x :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3}
  (h :
    x =
      WithLp.toLp 2
        ((2 * A₁.c) • (WithLp.fst κ - WithLp.fst κ'),
          (2 * A₂.c) • (WithLp.snd κ - WithLp.snd κ'))) :
  ‖x‖ ≤ 2 * r * ‖κ - κ'‖
```

Hypotheses:

- `r₁ : A₁.c ≤ r`
- `r₂ : A₂.c ≤ r`
- `h : x = WithLp.toLp 2 ((2 * A₁.c) • (WithLp.fst κ - WithLp.fst κ'), (2 * A₂.c) • (WithLp.snd κ - WithLp.snd κ'))`

### `PhyslibColdAtoms.Scattering.pair_faster`

Two atoms that are each faster by `s` at most.

```lean
theorem PhyslibColdAtoms.Scattering.pair_faster {x x' y y' : PhyslibColdAtoms.Scattering.Space3} {s : ℝ}
  (s0 : 0 ≤ s) (hx : ‖x‖ ≤ ‖x'‖ + s) (hy : ‖y‖ ≤ ‖y'‖ + s) :
  ‖WithLp.toLp 2 (x, y)‖ ≤ ‖WithLp.toLp 2 (x', y')‖ + 2 * s
```

Hypotheses:

- `s0 : 0 ≤ s`
- `hx : ‖x‖ ≤ ‖x'‖ + s`
- `hy : ‖y‖ ≤ ‖y'‖ + s`

### `PhyslibColdAtoms.Scattering.Spread.mono`

```lean
theorem PhyslibColdAtoms.Scattering.Spread.mono.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {v : S → S}
  {V V' : ℝ} {f : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h : PhyslibColdAtoms.Scattering.Spread v V f) (hV : V ≤ V') :
  PhyslibColdAtoms.Scattering.Spread v V' f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Spread v V f`
- `hV : V ≤ V'`

### `PhyslibColdAtoms.Scattering.beam_col`

The two strengths of a beam are equally large.

```lean
theorem PhyslibColdAtoms.Scattering.beam_col.{u_1} {S : Type u_1} (energy : Fin 2 → S → ℝ)
  (P : PhyslibQuantumMechanics.Bragg.PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) {a : ℝ}
  (h : ∀ (s : ℝ), P.strength s ≤ 2 * a) (j : Fin 2) (s : ℝ) :
  ∑ i, ‖(PhyslibColdAtoms.Scattering.beam energy P s₀ g φ).strength i j s‖ ≤ a
```

Hypotheses:

- `h : ∀ (s : ℝ), P.strength s ≤ 2 * a`

### `PhyslibColdAtoms.Scattering.Sloped.mono`

```lean
theorem PhyslibColdAtoms.Scattering.Sloped.mono.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] {W : ℝ → S → Matrix ι ι ℂ} {s₀ s₁ ℓ ℓ' : ℝ}
  (h : PhyslibColdAtoms.Scattering.Sloped W s₀ s₁ ℓ) (hℓ : ℓ ≤ ℓ') :
  PhyslibColdAtoms.Scattering.Sloped W s₀ s₁ ℓ'
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Sloped W s₀ s₁ ℓ`
- `hℓ : ℓ ≤ ℓ'`

### `PhyslibColdAtoms.Scattering.FlightNumbers.slopeAll`

The slope of all pulses of a pair in the momentum, for lasers with any number of states.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.slopeAll (K : PhyslibColdAtoms.Scattering.FlightNumbers) :
  ℝ
```

Definition:

```lean
def slopeAll : ℝ := (K.σ + (K.ρ₁ - K.ρ₀)) * (2 * K.a * (K.m * (2 * K.r + K.τ * (4 * K.r * K.q))))
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.mirrorAll`

The slope of the mirror pulses of a pair.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.mirrorAll
  (K : PhyslibColdAtoms.Scattering.FlightNumbers) : ℝ
```

Definition:

```lean
def mirrorAll : ℝ := K.σ * (2 * K.a * (K.m * (2 * K.r + K.τ * (4 * K.r * K.q))))
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.splitAll`

The slope of the splitting pulses of a pair.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.splitAll (K : PhyslibColdAtoms.Scattering.FlightNumbers) :
  ℝ
```

Definition:

```lean
def splitAll : ℝ := (K.ρ₁ - K.ρ₀) * (2 * K.a * (K.m * (2 * K.r + K.τ * (4 * K.r * K.q))))
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.nearCost`

**What a finite flight adds to the error of lasers that are near ideal**, for a pair with `J` states, a flight of the time `t`, and a wave that changes by `lam` over a momentum `1/t`. `d` is how far the wave is from its final momenta when the pulses begin.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.nearCost (K : PhyslibColdAtoms.Scattering.FlightNumbers)
  (J : ℕ) (t lam d : ℝ) : ℝ
```

Definition:

```lean
noncomputable def nearCost (J : ℕ) (t lam d : ℝ) : ℝ :=
  4 * d + 8 * K.a * (√J + 6) * (K.σ + 4 * (K.ρ₁ - K.ρ₀)) * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.slopeAll t lam
```

### `PhyslibColdAtoms.Scattering.pair_pulse_le`

**One pulse of a pair**, as in `pulse_close_le`, with the slopes of its matrices. The strengths that act on or from one state add up to at most `2a`.

```lean
theorem PhyslibColdAtoms.Scattering.pair_pulse_le.{u_1} {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {L₀ :
    PhyslibColdAtoms.Scattering.Lasers (Fin 2 × Fin 2)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {A B : ℝ} (hL : L.Regular A B) (hL₀ : L₀.Regular A B) (hA : 0 ≤ A) (hH : L.Hermitian)
  (hH₀ : L₀.Hermitian)
  {v :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3}
  {v₀ :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3}
  {a m n r w : ℝ} (a0 : 0 ≤ a) (m0 : 0 ≤ m) (w0 : 0 ≤ w) (hR : L.Rated v a m n r)
  (hR₀ : L₀.Rated v₀ a m n r)
  (col : ∀ (k : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (s : ℝ), ∑ i, ‖L.strength i k s‖ ≤ a)
  (col₀ : ∀ (k : Fin 2 × Fin 2) (s : ℝ), ∑ i, ‖L₀.strength i k s‖ ≤ a)
  (kick :
    ∀ (i k : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))
      (κ κ' :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      |L.energy i κ - L.energy k κ - (L.energy i κ' - L.energy k κ')| ≤ w * ‖κ - κ'‖)
  (kick₀ :
    ∀ (i k : Fin 2 × Fin 2)
      (κ κ' :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      |L₀.energy i κ - L₀.energy k κ - (L₀.energy i κ' - L₀.energy k κ')| ≤ w * ‖κ - κ'‖)
  {T τ : ℝ} (hT : 0 < T) (hτ : τ ≤ T) {β : Type u_1} [Fintype β]
  {Θ :
    β →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  (cΘ : ∀ (b : β), Measurable (Θ b))
  {u :
    β →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3}
  (cu : ∀ (b : β), Measurable (u b))
  (hu :
    ∀ (b : β)
      (κ κ' :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      ‖u b κ - u b κ'‖ ≤ 2 * r * ‖κ - κ'‖)
  (hΘ :
    ∀ (b : β)
      (η κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      |Θ b κ - Θ b (κ - T⁻¹ • η) - inner ℝ η (u b κ)| ≤ r * ‖η‖ ^ 2 / T)
  {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (hs' : ∀ s ∈ Set.Icc s₀ s₁, |s| ≤ τ)
  {W :
    β →
      ℝ →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
  (hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b))
  (W0 :
    ∀ (b : β)
      (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      W b s₀ κ = 1)
  {W₀ :
    β →
      ℝ →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
  (hW₀ : ∀ (b : β), L₀.Turns (u b) s₀ s₁ (W₀ b))
  (W0' :
    ∀ (b : β)
      (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      W₀ b s₀ κ = 1)
  {i : β → Fin 2 × Fin 2}
  {G :
    β →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hG :
    ∀ (b : β),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(G b) κ = 0)
  {z : ℝ} (z0 : 0 ≤ z) {γ : ℂ} (hγ : ‖γ‖ = 1)
  (near :
    ∀ (b : β),
      ∀ κ ∈ D,
        ‖WithLp.toLp 2 fun j =>
              W b s₁ κ j (PhyslibColdAtoms.Scattering.rung₂ (i b)) -
                γ * PhyslibColdAtoms.Scattering.liftRung (W₀ b s₁ κ) (i b) j‖ ≤
          z)
  {N lam V : ℝ} (hN : ∀ (b : β), ‖G b‖ ≤ N)
  (hx : ∀ (b : β), PhyslibColdAtoms.Scattering.Steady T lam (G b))
  (hV :
    ∀ (b : β) (k : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Spread (v k) V (G b))
  (hV₀ : ∀ (b : β) (k : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Spread (v₀ k) V (G b))
  {y :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hy : L.Moves T s₀ s₁ y)
  {y₀ :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hy₀ : L₀.Moves T s₀ s₁ y₀) (start : y s₀ = PhyslibColdAtoms.Scattering.extend (y₀ s₀)) {d : ℝ}
  (start₀ :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (y₀ s₀ - PhyslibColdAtoms.Scattering.branchSum Θ fun b => Pi.single (i b) (G b)) ≤
      d) :
  (∀ (b : β),
      PhyslibColdAtoms.Scattering.Sloped (W₀ b) s₀ s₁ ((s₁ - s₀) * (a * (m * (2 * r + τ * w))))) ∧
    PhyslibColdAtoms.Scattering.sizeOf₂
          (y₀ s₁ -
            PhyslibColdAtoms.Scattering.branchSum Θ fun b =>
              PhyslibColdAtoms.Scattering.turned (W₀ b s₁) (Pi.single (i b) (G b))) ≤
        d +
          (s₁ - s₀) *
            (2 *
              (↑(Fintype.card β) *
                (a *
                  PhyslibColdAtoms.Scattering.placeRate m n r N V τ
                    ((s₁ - s₀) * (a * (m * (2 * r + τ * w)))) T lam))) ∧
      PhyslibColdAtoms.Scattering.sizeOf₂ (y s₁ - γ • PhyslibColdAtoms.Scattering.extend (y₀ s₁)) ≤
        z * ∑ b, ‖G b‖ +
          (2 * d +
            (s₁ - s₀) *
              ((√↑(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) *
                (↑(Fintype.card β) *
                  (a *
                    PhyslibColdAtoms.Scattering.placeRate m n r N V τ
                      ((s₁ - s₀) * (a * (m * (2 * r + τ * w)))) T lam))))
```

Hypotheses:

- `hL : L.Regular A B`
- `hL₀ : L₀.Regular A B`
- `hA : 0 ≤ A`
- `hH : L.Hermitian`
- `hH₀ : L₀.Hermitian`
- `a0 : 0 ≤ a`
- `m0 : 0 ≤ m`
- `w0 : 0 ≤ w`
- `hR : L.Rated v a m n r`
- `hR₀ : L₀.Rated v₀ a m n r`
- `col : ∀ (k : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (s : ℝ), ∑ i, ‖L.strength i k s‖ ≤ a`
- `col₀ : ∀ (k : Fin 2 × Fin 2) (s : ℝ), ∑ i, ‖L₀.strength i k s‖ ≤ a`
- `kick : ∀ (i k : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (κ κ' : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), |L.energy i κ - L.energy k κ - (L.energy i κ' - L.energy k κ')| ≤ w * ‖κ - κ'‖`
- `kick₀ : ∀ (i k : Fin 2 × Fin 2) (κ κ' : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), |L₀.energy i κ - L₀.energy k κ - (L₀.energy i κ' - L₀.energy k κ')| ≤ w * ‖κ - κ'‖`
- `hT : 0 < T`
- `hτ : τ ≤ T`
- `cΘ : ∀ (b : β), Measurable (Θ b)`
- `cu : ∀ (b : β), Measurable (u b)`
- `hu : ∀ (b : β) (κ κ' : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ‖u b κ - u b κ'‖ ≤ 2 * r * ‖κ - κ'‖`
- `hΘ : ∀ (b : β) (η κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), |Θ b κ - Θ b (κ - T⁻¹ • η) - inner ℝ η (u b κ)| ≤ r * ‖η‖ ^ 2 / T`
- `hs : s₀ ≤ s₁`
- `hs' : ∀ s ∈ Set.Icc s₀ s₁, |s| ≤ τ`
- `hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b)`
- `W0 : ∀ (b : β) (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), W b s₀ κ = 1`
- `hW₀ : ∀ (b : β), L₀.Turns (u b) s₀ s₁ (W₀ b)`
- `W0' : ∀ (b : β) (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), W₀ b s₀ κ = 1`
- `hG : ∀ (b : β), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(G b) κ = 0`
- `z0 : 0 ≤ z`
- `hγ : ‖γ‖ = 1`
- `near : ∀ (b : β), ∀ κ ∈ D, ‖WithLp.toLp 2 fun j => W b s₁ κ j (PhyslibColdAtoms.Scattering.rung₂ (i b)) - γ * PhyslibColdAtoms.Scattering.liftRung (W₀ b s₁ κ) (i b) j‖ ≤ z`
- `hN : ∀ (b : β), ‖G b‖ ≤ N`
- `hx : ∀ (b : β), PhyslibColdAtoms.Scattering.Steady T lam (G b)`
- `hV : ∀ (b : β) (k : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Spread (v k) V (G b)`
- `hV₀ : ∀ (b : β) (k : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Spread (v₀ k) V (G b)`
- `hy : L.Moves T s₀ s₁ y`
- `hy₀ : L₀.Moves T s₀ s₁ y₀`
- `start : y s₀ = PhyslibColdAtoms.Scattering.extend (y₀ s₀)`
- `start₀ : PhyslibColdAtoms.Scattering.sizeOf₂ (y₀ s₀ - PhyslibColdAtoms.Scattering.branchSum Θ fun b => Pi.single (i b) (G b)) ≤ d`

### `PhyslibColdAtoms.Scattering.FlightNumbers.Cover.pair`

The lasers of a pair, with the velocities in all states.

```lean
theorem PhyslibColdAtoms.Scattering.FlightNumbers.Cover.pair {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B₂}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ())
  (r0 : 0 ≤ K.r) (q0 : 0 ≤ K.q) (r₁ : A₁.c ≤ K.r) (r₂ : A₂.c ≤ K.r) :
  ∃ v,
    (PhyslibColdAtoms.Scattering.pairLasers (k₁.mirror ()) (k₂.mirror ())).Rated v (K.a + K.a) K.m
        K.n K.r ∧
      (∀ (φ₁ φ₂ : ℝ),
          (PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Rated v
            (K.a + K.a) K.m K.n K.r) ∧
        ∀
          {f :
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))}
          {N V : ℝ},
          ‖f‖ ≤ N →
            PhyslibColdAtoms.Scattering.Spread (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ 0) V
                f →
              ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
                PhyslibColdAtoms.Scattering.Spread (v j) (V + 4 * K.r * K.q * N) f
```

Hypotheses:

- `h₁ : K.Cover k₁ ()`
- `h₂ : K.Cover k₂ ()`
- `r0 : 0 ≤ K.r`
- `q0 : 0 ≤ K.q`
- `r₁ : A₁.c ≤ K.r`
- `r₂ : A₂.c ≤ K.r`

### `PhyslibColdAtoms.Scattering.exists_common`

Common bounds for the lasers with all states and for ideal pulses.

```lean
theorem PhyslibColdAtoms.Scattering.exists_common.{u_1} {ι : Type u_1} [Fintype ι]
  {L :
    PhyslibColdAtoms.Scattering.Lasers ι
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {L₀ :
    PhyslibColdAtoms.Scattering.Lasers (Fin 2 × Fin 2)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {A B A' B' : ℝ} (h : L.Regular A B) (h' : L₀.Regular A' B') (A0 : 0 ≤ A) :
  ∃ Q X, 0 ≤ Q ∧ L.Regular Q X ∧ L₀.Regular Q X
```

Hypotheses:

- `h : L.Regular A B`
- `h' : L₀.Regular A' B'`
- `A0 : 0 ≤ A`

### `PhyslibColdAtoms.Scattering.pair_places'`

The places of the parts of a pair before the second pulse.

```lean
theorem PhyslibColdAtoms.Scattering.pair_places' {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (r₁ : A₁.c ≤ K.r) (r₂ : A₂.c ≤ K.r)
  (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2)
  (κ κ' :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ‖PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ c.1 κ -
          PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ c.1 κ'‖ ≤
      2 * K.r * ‖κ - κ'‖ ∧
    ‖(1 / 2) •
            (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ c.1 κ +
              PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ c.2 κ) -
          (1 / 2) •
            (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ c.1 κ' +
              PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ c.2 κ')‖ ≤
      2 * K.r * ‖κ - κ'‖
```

Hypotheses:

- `r₁ : A₁.c ≤ K.r`
- `r₂ : A₂.c ≤ K.r`

### `PhyslibColdAtoms.Scattering.near_first_le`

**The mirror pulses**, after a flight of the time `t`. The first part is for ideal pulses, up to the start of the splitting pulses.

```lean
theorem PhyslibColdAtoms.Scattering.near_first_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B₂}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : K.Bound A₁) (b₂ : K.Bound A₂)
  (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ())
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {z₁ z₂ : ℝ} (z0 : 0 ≤ z₁ + z₂) {γ₁ γ₂ : ℂ}
  (g₁ : ‖γ₁‖ = 1) (g₂ : ‖γ₂‖ = 1)
  (m₁ :
    ∀ (a : Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal (k₁.mirror ()) (A₁.mirrorTurn a) (A₁.velocity a) 0 K.σ
        D₁ a γ₁ z₁)
  (m₂ :
    ∀ (a : Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal (k₂.mirror ()) (A₂.mirrorTurn a) (A₂.velocity a) 0 K.σ
        D₂ a γ₂ z₂)
  {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : K.τ ≤ t)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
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
  {a₂ b₂' :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂')
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (a₂ 0 - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)) ≤
      d)
  {a :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (ha : (PhyslibColdAtoms.Scattering.pairLasers (k₁.mirror ()) (k₂.mirror ())).Moves t 0 K.σ a)
  (h0 : a 0 = PhyslibColdAtoms.Scattering.extend (a₂ 0)) :
  (∀ (c : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.Sloped (PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ c) 0 K.σ
        K.mirrorAll) ∧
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
                  (f c.1))) ≤
        d +
          K.σ *
            (16 * K.a *
              PhyslibColdAtoms.Scattering.placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ
                K.mirrorAll t lam) ∧
      PhyslibColdAtoms.Scattering.sizeOf₂
          (a K.σ - (γ₁ * γ₂) • PhyslibColdAtoms.Scattering.extend (a₂ K.σ)) ≤
        (z₁ + z₂) * ∑ b, ‖f b‖ +
          (2 * d +
            K.σ *
              ((√↑(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) *
                (8 * K.a *
                  PhyslibColdAtoms.Scattering.placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N)
                    K.τ K.mirrorAll t lam)))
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
- `ht : 0 < t`
- `hτ : K.τ ≤ t`
- `hf : K.Wave A₁ A₂ D t lam e f`
- `off : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0`
- `h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂'`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (a₂ 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`
- `ha : (PhyslibColdAtoms.Scattering.pairLasers (k₁.mirror ()) (k₂.mirror ())).Moves t 0 K.σ a`
- `h0 : a 0 = PhyslibColdAtoms.Scattering.extend (a₂ 0)`

### `PhyslibColdAtoms.Scattering.split_phase`

The phase of a part of the pair at the second pulse gives its place there.

```lean
theorem PhyslibColdAtoms.Scattering.split_phase {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r t : ℝ}
  (R :
    (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).Slopes
      (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂) r)
  (ht : 0 < t) (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2)
  (η κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  |t *
            ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ +
              (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ) -
          t *
            ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 (κ - (2 * t)⁻¹ • η) +
              (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 (κ - (2 * t)⁻¹ • η)) -
        inner ℝ η
          ((1 / 2) •
            (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ c.1 κ +
              PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ c.2 κ))| ≤
    r * ‖η‖ ^ 2 / (2 * t)
```

Hypotheses:

- `R : (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).Slopes (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂) r`
- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.split_lasers`

What the splitting pulses need: the lasers with all states and the ideal ones, side by side.

```lean
theorem PhyslibColdAtoms.Scattering.split_lasers {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B₂}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : K.Bound A₁) (b₂ : K.Bound A₂)
  (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) (φ₁ φ₂ : ℝ) :
  ∃ Q X v,
    (0 ≤ Q ∧
        (PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Regular Q X ∧
          (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).Regular Q X) ∧
      ((PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Hermitian ∧
          (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).Hermitian) ∧
        ((PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Rated v
              (K.a + K.a) K.m K.n K.r ∧
            (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).Rated
              (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂) (K.a + K.a) K.m K.n K.r) ∧
          ((∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (s : ℝ),
                ∑ i,
                    ‖(PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁)
                            (k₂.split () φ₂)).strength
                        i j s‖ ≤
                  K.a + K.a) ∧
              ∀ (j : Fin 2 × Fin 2) (s : ℝ),
                ∑ i, ‖(PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).strength i j s‖ ≤
                  K.a + K.a) ∧
            ((∀ (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))
                  (κ κ' :
                    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                      PhyslibColdAtoms.Scattering.Space3),
                  |(PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).energy
                            i κ -
                          (PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁)
                                (k₂.split () φ₂)).energy
                            j κ -
                        ((PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁)
                                (k₂.split () φ₂)).energy
                            i κ' -
                          (PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁)
                                (k₂.split () φ₂)).energy
                            j κ')| ≤
                    2 * (2 * K.r * K.q) * ‖κ - κ'‖) ∧
                ∀ (i j : Fin 2 × Fin 2)
                  (κ κ' :
                    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                      PhyslibColdAtoms.Scattering.Space3),
                  |(PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).energy i κ -
                          (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).energy j κ -
                        ((PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).energy i κ' -
                          (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).energy j κ')| ≤
                    2 * (2 * K.r * K.q) * ‖κ - κ'‖) ∧
              ∀
                {f :
                  ↥(PhyslibColdAtoms.Scattering.Packet
                      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                        PhyslibColdAtoms.Scattering.Space3))}
                {N V : ℝ},
                ‖f‖ ≤ N →
                  PhyslibColdAtoms.Scattering.Spread
                      (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ 0) V f →
                    ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
                      PhyslibColdAtoms.Scattering.Spread (v j) (V + 4 * K.r * K.q * N) f
```

Hypotheses:

- `b₁ : K.Bound A₁`
- `b₂ : K.Bound A₂`
- `o : K.Ordered`
- `h₁ : K.Cover k₁ ()`
- `h₂ : K.Cover k₂ ()`

### `PhyslibColdAtoms.Scattering.split_near`

What the splitting pulses do to each part of the pair.

```lean
theorem PhyslibColdAtoms.Scattering.split_near {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B₂}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : K.Bound A₁) (o : K.Ordered)
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {w₁ w₂ : ℝ} {η₁ η₂ : ℂ} (e₁ : ‖η₁‖ = 1)
  {φ₁ φ₂ : ℝ}
  (s₁ :
    ∀ (c : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal (k₁.split () φ₁) (A₁.splitTurn φ₁ c)
        (fun κ => (1 / 2) • (A₁.velocity c.1 κ + A₁.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₁ c.2 η₁ w₁)
  (s₂ :
    ∀ (c : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal (k₂.split () φ₂) (A₂.splitTurn φ₂ c)
        (fun κ => (1 / 2) • (A₂.velocity c.1 κ + A₂.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₂ c.2 η₂ w₂) :
  ∃ U,
    (∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2),
        (PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Turns
          (fun κ =>
            (1 / 2) •
              (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ c.1 κ +
                PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ c.2 κ))
          K.ρ₀ K.ρ₁ (U c)) ∧
      (∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2)
          (κ :
            PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3),
          U c K.ρ₀ κ = 1) ∧
        ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2),
          ∀ κ ∈ {κ | WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂},
            ‖WithLp.toLp 2 fun j =>
                  U c K.ρ₁ κ j (PhyslibColdAtoms.Scattering.rung₂ c.2) -
                    η₁ * η₂ *
                      PhyslibColdAtoms.Scattering.liftRung
                        (PhyslibColdAtoms.Scattering.pairSplitTurn A₁ A₂ φ₁ φ₂ c K.ρ₁ κ) c.2 j‖ ≤
              w₁ + w₂
```

Hypotheses:

- `b₁ : K.Bound A₁`
- `o : K.Ordered`
- `e₁ : ‖η₁‖ = 1`
- `s₁ : ∀ (c : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.NearIdeal (k₁.split () φ₁) (A₁.splitTurn φ₁ c) (fun κ => (1 / 2) • (A₁.velocity c.1 κ + A₁.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₁ c.2 η₁ w₁`
- `s₂ : ∀ (c : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.NearIdeal (k₂.split () φ₂) (A₂.splitTurn φ₂ c) (fun κ => (1 / 2) • (A₂.velocity c.1 κ + A₂.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₂ c.2 η₂ w₂`

### `PhyslibColdAtoms.Scattering.near_split_le`

**The splitting pulses**, after the second flight, for any parts `g` of the pair. A part has gone through one state for each pulse.

```lean
theorem PhyslibColdAtoms.Scattering.near_split_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {B₁ B₂ : ℝ}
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
    ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Steady (2 * t) lam (g c))
  (gV :
    ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2) (k : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.Spread (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ k) K.V
        (g c))
  {b₂' :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).Moves (2 * t) K.ρ₀ K.ρ₁ b₂')
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (b₂' K.ρ₀ -
          PhyslibColdAtoms.Scattering.branchSum
            (fun c κ =>
              t *
                ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ +
                  (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ))
            fun c => Pi.single c.2 (g c)) ≤
      d)
  {b' :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (mb' :
    (PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Moves (2 * t) K.ρ₀
      K.ρ₁ b')
  (b0' : b' K.ρ₀ = PhyslibColdAtoms.Scattering.extend (b₂' K.ρ₀)) :
  0 ≤ K.splitAll ∧
    PhyslibColdAtoms.Scattering.sizeOf₂
          (b₂' K.ρ₁ -
            PhyslibColdAtoms.Scattering.branchSum
              (fun c κ =>
                t *
                  ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ +
                    (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ))
              fun c =>
              PhyslibColdAtoms.Scattering.turned
                (PhyslibColdAtoms.Scattering.pairSplitTurn A₁ A₂ φ₁ φ₂ c K.ρ₁)
                (Pi.single c.2 (g c))) ≤
        d +
          (K.ρ₁ - K.ρ₀) *
            (64 * K.a *
              PhyslibColdAtoms.Scattering.placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ
                K.splitAll (2 * t) lam) ∧
      PhyslibColdAtoms.Scattering.sizeOf₂
          (b' K.ρ₁ - (η₁ * η₂) • PhyslibColdAtoms.Scattering.extend (b₂' K.ρ₁)) ≤
        (w₁ + w₂) * ∑ c, ‖g c‖ +
          (2 * d +
            (K.ρ₁ - K.ρ₀) *
              ((√↑(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) *
                (32 * K.a *
                  PhyslibColdAtoms.Scattering.placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N)
                    K.τ K.splitAll (2 * t) lam)))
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
- `gN : ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2), ‖g c‖ ≤ K.N`
- `gD : ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(g c) κ = 0`
- `gS : ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Steady (2 * t) lam (g c)`
- `gV : ∀ (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2) (k : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Spread (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ k) K.V (g c)`
- `h : (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).Moves (2 * t) K.ρ₀ K.ρ₁ b₂'`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (b₂' K.ρ₀ - PhyslibColdAtoms.Scattering.branchSum (fun c κ => t * ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ + (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ)) fun c => Pi.single c.2 (g c)) ≤ d`
- `mb' : (PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Moves (2 * t) K.ρ₀ K.ρ₁ b'`
- `b0' : b' K.ρ₀ = PhyslibColdAtoms.Scattering.extend (b₂' K.ρ₀)`

### `PhyslibColdAtoms.Scattering.near_second_le`

**The splitting pulses**, after the second flight.

```lean
theorem PhyslibColdAtoms.Scattering.near_second_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B₂}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : K.Bound A₁) (b₂ : K.Bound A₂)
  (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ())
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {w₁ w₂ : ℝ} (w0 : 0 ≤ w₁ + w₂) {η₁ η₂ : ℂ}
  (e₁ : ‖η₁‖ = 1) (e₂ : ‖η₂‖ = 1) {t lam e d φ₁ φ₂ : ℝ}
  (s₁ :
    ∀ (c : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal (k₁.split () φ₁) (A₁.splitTurn φ₁ c)
        (fun κ => (1 / 2) • (A₁.velocity c.1 κ + A₁.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₁ c.2 η₁ w₁)
  (s₂ :
    ∀ (c : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal (k₂.split () φ₂) (A₂.splitTurn φ₂ c)
        (fun κ => (1 / 2) • (A₂.velocity c.1 κ + A₂.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₂ c.2 η₂ w₂)
  (ht : 0 < t) (hτ : K.τ ≤ t)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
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
  (sm :
    ∀ (c : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.Sloped (PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ c) 0 K.σ
        K.mirrorAll)
  {b₂' :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).Moves (2 * t) K.ρ₀ K.ρ₁ b₂')
  (start :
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
                (f c.1))) ≤
      d)
  {b' :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (mb' :
    (PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Moves (2 * t) K.ρ₀
      K.ρ₁ b')
  (b0' : b' K.ρ₀ = PhyslibColdAtoms.Scattering.extend (b₂' K.ρ₀)) :
  0 ≤ K.splitAll ∧
    PhyslibColdAtoms.Scattering.sizeOf₂
        (b' K.ρ₁ - (η₁ * η₂) • PhyslibColdAtoms.Scattering.extend (b₂' K.ρ₁)) ≤
      4 * (w₁ + w₂) * PhyslibColdAtoms.Scattering.sizeOf₂ f +
        (2 * d +
          (K.ρ₁ - K.ρ₀) *
            ((√↑(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) *
              (32 * K.a *
                PhyslibColdAtoms.Scattering.placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N)
                  K.τ K.splitAll (2 * t) (lam + K.mirrorAll * K.N / (2 * t)))))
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
- `hf : K.Wave A₁ A₂ D t lam e f`
- `off : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0`
- `sm : ∀ (c : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Sloped (PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ c) 0 K.σ K.mirrorAll`
- `h : (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).Moves (2 * t) K.ρ₀ K.ρ₁ b₂'`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (b₂' K.ρ₀ - PhyslibColdAtoms.Scattering.branchSum (fun c κ => t * ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ + (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ)) fun c => Pi.single c.2 ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ c.1 K.σ κ c.2 c.1) (f c.1))) ≤ d`
- `mb' : (PhyslibColdAtoms.Scattering.pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Moves (2 * t) K.ρ₀ K.ρ₁ b'`
- `b0' : b' K.ρ₀ = PhyslibColdAtoms.Scattering.extend (b₂' K.ρ₀)`

### `PhyslibColdAtoms.Scattering.near_flight_le`

**Both pulses, after a flight of the time `t`.** Lasers that are near ideal take the pair where ideal pulses take it, up to `z₁`, `z₂`, `w₁`, `w₂` and up to a part that falls like `1/t`.

```lean
theorem PhyslibColdAtoms.Scattering.near_flight_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B₂}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : K.Bound A₁) (b₂ : K.Bound A₂)
  (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ())
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {z₁ z₂ w₁ w₂ : ℝ} (z0 : 0 ≤ z₁ + z₂)
  (w0 : 0 ≤ w₁ + w₂) (i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁) (i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂)
  {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : K.τ ≤ t)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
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
  {a₂ b₂' :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂')
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (a₂ 0 - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)) ≤
      d)
  {a b :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hab : k₁.Flight k₂ () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a b)
  (h0 : a 0 = PhyslibColdAtoms.Scattering.extend (a₂ 0)) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (b K.ρ₁ - (k₁.turn () φ₁ * k₂.turn () φ₂) • PhyslibColdAtoms.Scattering.extend (b₂' K.ρ₁)) ≤
    (2 * (z₁ + z₂) + 4 * (w₁ + w₂)) * PhyslibColdAtoms.Scattering.sizeOf₂ f +
      K.nearCost (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) t lam d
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
- `ht : 0 < t`
- `hτ : K.τ ≤ t`
- `hf : K.Wave A₁ A₂ D t lam e f`
- `off : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0`
- `h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂'`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (a₂ 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`
- `hab : k₁.Flight k₂ () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a b`
- `h0 : a 0 = PhyslibColdAtoms.Scattering.extend (a₂ 0)`
