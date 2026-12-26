# Two long flights compared place by place

Module `PhyslibColdAtoms.Scattering.PathBounds`, source [`PhyslibColdAtoms/Scattering/PathBounds.lean`](../../../PhyslibColdAtoms/Scattering/PathBounds.lean).

## Overview

An atom has many more states than the two of an ideal pulse. After a long flight each part of a pair is at a known place, and there a pulse is a matrix for each momentum. When the columns of the matrices are near those
of ideal pulses, the amplitudes of the whole flight are near those of an ideal flight. All parts may share a phase.

## Key results

* `NearIdeal` : the lasers of one atom act on a part of it almost as an ideal pulse does.
* `pulse_close` : **one pulse on a pair that is at several places**.
* `two_pulses_close` : **the whole flight**: the amplitudes are off by at most twice what the mirror pulse is off by and four times what the splitting pulse is off by.

## Hypotheses

Kinetic energies that are quadratic in the momentum (`Lasers.Flies`), and lasers that are real, bounded and switched (`Lasers.OneAtom`).

## A. A packet that is spread over the states

### `PhyslibColdAtoms.Scattering.sizeOf₂_spread_le`

A packet with momenta in `D` that is spread over the states with small amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_spread_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {m : ι → S → ℂ} (hm : ∀ (i : ι), PhyslibColdAtoms.Scattering.Tame (m i)) {D : Set S}
  {g : ↥(PhyslibColdAtoms.Scattering.Packet S)} (hg : ∀ᵐ (κ : S), κ ∉ D → ↑↑g κ = 0) {z : ℝ}
  (z0 : 0 ≤ z) (hz : ∀ κ ∈ D, ‖WithLp.toLp 2 fun i => m i κ‖ ≤ z) :
  (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult (m i)) g) ≤
    z * ‖g‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hm : ∀ (i : ι), PhyslibColdAtoms.Scattering.Tame (m i)`
- `hg : ∀ᵐ (κ : S), κ ∉ D → ↑↑g κ = 0`
- `z0 : 0 ≤ z`
- `hz : ∀ κ ∈ D, ‖WithLp.toLp 2 fun i => m i κ‖ ≤ z`

### `PhyslibColdAtoms.Scattering.mult_zero'`

```lean
theorem PhyslibColdAtoms.Scattering.mult_zero'.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.mult fun x => 0) f = 0
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.mult_const_mul`

```lean
theorem PhyslibColdAtoms.Scattering.mult_const_mul.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m : S → ℂ}
  (hm : PhyslibColdAtoms.Scattering.Tame m) (c : ℂ) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.mult fun κ => c * m κ) f = c • (PhyslibColdAtoms.Scattering.mult m) f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hm : PhyslibColdAtoms.Scattering.Tame m`

### `PhyslibColdAtoms.Scattering.mult_gap`

```lean
theorem PhyslibColdAtoms.Scattering.mult_gap.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (p : S → ℂ)
  {m m' : S → ℂ} (hm : PhyslibColdAtoms.Scattering.Tame m)
  (hm' : PhyslibColdAtoms.Scattering.Tame m') (c : ℂ)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.mult p) ((PhyslibColdAtoms.Scattering.mult m) f) -
      c • (PhyslibColdAtoms.Scattering.mult p) ((PhyslibColdAtoms.Scattering.mult m') f) =
    (PhyslibColdAtoms.Scattering.mult p)
      ((PhyslibColdAtoms.Scattering.mult fun κ => m κ - c * m' κ) f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hm : PhyslibColdAtoms.Scattering.Tame m`
- `hm' : PhyslibColdAtoms.Scattering.Tame m'`

## B. One pulse

### `PhyslibColdAtoms.Scattering.liftRung`

A column of an ideal matrix, with zeros for all other states.

```lean
def PhyslibColdAtoms.Scattering.liftRung {ρ₁ ρ₂ : Type} (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  (i : Fin 2 × Fin 2) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : ℂ
```

Definition:

```lean
noncomputable def liftRung (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i : Fin 2 × Fin 2) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : ℂ := j.1.elim (fun a => j.2.elim (fun b => M (a, b) i) 0) 0
```

### `PhyslibColdAtoms.Scattering.rung₂_inj`

```lean
theorem PhyslibColdAtoms.Scattering.rung₂_inj {ρ₁ ρ₂ : Type} {i i' : Fin 2 × Fin 2}
  (h : PhyslibColdAtoms.Scattering.rung₂ i = PhyslibColdAtoms.Scattering.rung₂ i') : i = i'
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.rung₂ i = PhyslibColdAtoms.Scattering.rung₂ i'`

### `PhyslibColdAtoms.Scattering.tame_lift`

```lean
theorem PhyslibColdAtoms.Scattering.tame_lift {ρ₁ ρ₂ : Type}
  {M :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
  (h : ∀ (i j : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Tame fun κ => M κ i j)
  (i : Fin 2 × Fin 2) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  PhyslibColdAtoms.Scattering.Tame fun κ => PhyslibColdAtoms.Scattering.liftRung (M κ) i j
```

Hypotheses:

- `h : ∀ (i j : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Tame fun κ => M κ i j`

### `PhyslibColdAtoms.Scattering.extend_branch`

An ideal matrix on a packet in one state, with zeros for all other states.

```lean
theorem PhyslibColdAtoms.Scattering.extend_branch.{u_1} {ρ₁ ρ₂ : Type} {β : Type u_1} [Fintype β]
  {θ :
    β →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  {M :
    β →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
  (i : β → Fin 2 × Fin 2)
  (G :
    β →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  PhyslibColdAtoms.Scattering.extend
      (PhyslibColdAtoms.Scattering.branchSum θ fun b =>
        PhyslibColdAtoms.Scattering.turned (M b) (Pi.single (i b) (G b)))
      j =
    ∑ b,
      (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ b κ))
        ((PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibColdAtoms.Scattering.liftRung (M b κ) (i b) j)
          (G b))
```

### `PhyslibColdAtoms.Scattering.branch_gap_le`

Parts at several places, once with all states and once with the two of an ideal pulse.

```lean
theorem PhyslibColdAtoms.Scattering.branch_gap_le.{u_1} {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {β : Type u_1} [Fintype β]
  {θ :
    β →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  (cθ : ∀ (b : β), Measurable (θ b))
  {M :
    β →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
  {M₀ :
    β →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
  (m :
    ∀ (b : β) (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      PhyslibColdAtoms.Scattering.Tame fun κ => M b κ i j)
  (m₀ : ∀ (b : β) (i j : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Tame fun κ => M₀ b κ i j)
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
  {z : ℝ} (z0 : 0 ≤ z) {γ : ℂ}
  (near :
    ∀ (b : β),
      ∀ κ ∈ D,
        ‖WithLp.toLp 2 fun j =>
              M b κ j (PhyslibColdAtoms.Scattering.rung₂ (i b)) -
                γ * PhyslibColdAtoms.Scattering.liftRung (M₀ b κ) (i b) j‖ ≤
          z) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      ((PhyslibColdAtoms.Scattering.branchSum θ fun b =>
          PhyslibColdAtoms.Scattering.turned (M b)
            (Pi.single (PhyslibColdAtoms.Scattering.rung₂ (i b)) (G b))) -
        γ •
          PhyslibColdAtoms.Scattering.extend
            (PhyslibColdAtoms.Scattering.branchSum θ fun b =>
              PhyslibColdAtoms.Scattering.turned (M₀ b) (Pi.single (i b) (G b)))) ≤
    z * ∑ b, ‖G b‖
```

Hypotheses:

- `cθ : ∀ (b : β), Measurable (θ b)`
- `m : ∀ (b : β) (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => M b κ i j`
- `m₀ : ∀ (b : β) (i j : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.Tame fun κ => M₀ b κ i j`
- `hG : ∀ (b : β), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(G b) κ = 0`
- `z0 : 0 ≤ z`
- `near : ∀ (b : β), ∀ κ ∈ D, ‖WithLp.toLp 2 fun j => M b κ j (PhyslibColdAtoms.Scattering.rung₂ (i b)) - γ * PhyslibColdAtoms.Scattering.liftRung (M₀ b κ) (i b) j‖ ≤ z`

### `PhyslibColdAtoms.Scattering.pulse_close`

**One pulse on a pair that is at several places.** A part `b` starts in the state `i b` at the place `u b`. If the pulse takes each part almost where an ideal pulse takes it, up to a phase `γ`, then this holds for the whole.

```lean
theorem PhyslibColdAtoms.Scattering.pulse_close.{u_1} {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {L₀ :
    PhyslibColdAtoms.Scattering.Lasers (Fin 2 × Fin 2)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {A B : ℝ} [DecidableEq ρ₁] [DecidableEq ρ₂] (hL : L.Regular A B) (hL₀ : L₀.Regular A B)
  (hA : 0 ≤ A) {T : ℕ → ℝ} (hT : Filter.Tendsto T Filter.atTop Filter.atTop) {β : Type u_1}
  [Fintype β]
  {Θ :
    β →
      ℕ →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  (cΘ : ∀ (b : β) (n : ℕ), Measurable (Θ b n))
  {u :
    β →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3}
  (cu : ∀ (b : β), Measurable (u b))
  (h :
    ∀ (b : β)
      (η κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      Filter.Tendsto (fun n => Θ b n κ - Θ b n (κ - (T n)⁻¹ • η)) Filter.atTop
        (nhds (inner ℝ η (u b κ))))
  {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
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
  {z : ℝ} (z0 : 0 ≤ z) {γ : ℂ}
  (near :
    ∀ (b : β),
      ∀ κ ∈ D,
        ‖WithLp.toLp 2 fun j =>
              W b s₁ κ j (PhyslibColdAtoms.Scattering.rung₂ (i b)) -
                γ * PhyslibColdAtoms.Scattering.liftRung (W₀ b s₁ κ) (i b) j‖ ≤
          z)
  {a :
    ℕ →
      ℝ →
        (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (ha : ∀ (n : ℕ), L.Moves (T n) s₀ s₁ (a n))
  {a₀ :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (ha₀ : ∀ (n : ℕ), L₀.Moves (T n) s₀ s₁ (a₀ n))
  (start : ∀ (n : ℕ), a n s₀ = PhyslibColdAtoms.Scattering.extend (a₀ n s₀))
  (start₀ :
    Filter.Tendsto
      (fun n =>
        ‖a₀ n s₀ -
            PhyslibColdAtoms.Scattering.branchSum (fun b => Θ b n) fun b => Pi.single (i b) (G b)‖)
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    PhyslibColdAtoms.Scattering.sizeOf₂
        (a n s₁ - γ • PhyslibColdAtoms.Scattering.extend (a₀ n s₁)) ≤
      z * ∑ b, ‖G b‖ + ε
```

Hypotheses:

- `hL : L.Regular A B`
- `hL₀ : L₀.Regular A B`
- `hA : 0 ≤ A`
- `hT : Filter.Tendsto T Filter.atTop Filter.atTop`
- `cΘ : ∀ (b : β) (n : ℕ), Measurable (Θ b n)`
- `cu : ∀ (b : β), Measurable (u b)`
- `h : ∀ (b : β) (η κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), Filter.Tendsto (fun n => Θ b n κ - Θ b n (κ - (T n)⁻¹ • η)) Filter.atTop (nhds (inner ℝ η (u b κ)))`
- `hs : s₀ ≤ s₁`
- `hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b)`
- `W0 : ∀ (b : β) (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), W b s₀ κ = 1`
- `hW₀ : ∀ (b : β), L₀.Turns (u b) s₀ s₁ (W₀ b)`
- `W0' : ∀ (b : β) (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), W₀ b s₀ κ = 1`
- `hG : ∀ (b : β), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(G b) κ = 0`
- `z0 : 0 ≤ z`
- `near : ∀ (b : β), ∀ κ ∈ D, ‖WithLp.toLp 2 fun j => W b s₁ κ j (PhyslibColdAtoms.Scattering.rung₂ (i b)) - γ * PhyslibColdAtoms.Scattering.liftRung (W₀ b s₁ κ) (i b) j‖ ≤ z`
- `ha : ∀ (n : ℕ), L.Moves (T n) s₀ s₁ (a n)`
- `ha₀ : ∀ (n : ℕ), L₀.Moves (T n) s₀ s₁ (a₀ n)`
- `start : ∀ (n : ℕ), a n s₀ = PhyslibColdAtoms.Scattering.extend (a₀ n s₀)`
- `start₀ : Filter.Tendsto (fun n => ‖a₀ n s₀ - PhyslibColdAtoms.Scattering.branchSum (fun b => Θ b n) fun b => Pi.single (i b) (G b)‖) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

## C. The lasers of one atom

### `PhyslibColdAtoms.Scattering.NearIdeal`

**The lasers act on one part of an atom almost as an ideal pulse does.** The part starts in the state `a` at the place `u κ`, for a momentum `κ` in `D`. The ideal pulse gives the matrix `M`. The amplitudes in all
states differ from its column, with a phase `γ`, by at most `z` in the mean square.

```lean
def PhyslibColdAtoms.Scattering.NearIdeal {ρ : Type} [Fintype ρ] [DecidableEq ρ]
  (L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) PhyslibColdAtoms.Scattering.Space3)
  (M : ℝ → PhyslibColdAtoms.Scattering.Space3 → Matrix (Fin 2) (Fin 2) ℂ)
  (u : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3) (σ₀ σ₁ : ℝ)
  (D : Set PhyslibColdAtoms.Scattering.Space3) (a : Fin 2) (γ : ℂ) (z : ℝ) : Prop
```

Definition:

```lean
def NearIdeal (L : Lasers (Fin 2 ⊕ ρ) Space3) (M : ℝ → Space3 → Matrix (Fin 2) (Fin 2) ℂ) (u : Space3 → Space3) (σ₀ σ₁ : ℝ) (D : Set Space3) (a : Fin 2) (γ : ℂ) (z : ℝ) : Prop :=
  ∃ W, L.Turns u σ₀ σ₁ W ∧ (∀ κ, W σ₀ κ = 1) ∧ ∀ κ ∈ D, ‖(WithLp.toLp 2 fun j => W σ₁ κ j (.inl a) - γ * Sum.elim (fun i => M σ₁ κ i a) 0 j : EuclideanSpace ℂ (Fin 2 ⊕ ρ))‖ ≤ z
```

### `PhyslibColdAtoms.Scattering.norm_product`

```lean
theorem PhyslibColdAtoms.Scattering.norm_product.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2} [Fintype ι₁]
  [Fintype ι₂] (x : ι₁ → ℂ) (y : ι₂ → ℂ) :
  ‖WithLp.toLp 2 fun j => x j.1 * y j.2‖ = ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖
```

### `PhyslibColdAtoms.Scattering.norm_product_sub_le`

Two atoms that are both near what they should be.

```lean
theorem PhyslibColdAtoms.Scattering.norm_product_sub_le.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [Fintype ι₁] [Fintype ι₂] {x x₀ : ι₁ → ℂ} {y y₀ : ι₂ → ℂ} {γ γ' : ℂ} {z z' : ℝ}
  (hx : ‖WithLp.toLp 2 fun j => x j - γ * x₀ j‖ ≤ z)
  (hy : ‖WithLp.toLp 2 fun j => y j - γ' * y₀ j‖ ≤ z') (h : ‖WithLp.toLp 2 y‖ ≤ 1)
  (h₀ : ‖WithLp.toLp 2 x₀‖ ≤ 1) (hγ : ‖γ‖ = 1) :
  ‖WithLp.toLp 2 fun j => x j.1 * y j.2 - γ * γ' * (x₀ j.1 * y₀ j.2)‖ ≤ z + z'
```

Hypotheses:

- `hx : ‖WithLp.toLp 2 fun j => x j - γ * x₀ j‖ ≤ z`
- `hy : ‖WithLp.toLp 2 fun j => y j - γ' * y₀ j‖ ≤ z'`
- `h : ‖WithLp.toLp 2 y‖ ≤ 1`
- `h₀ : ‖WithLp.toLp 2 x₀‖ ≤ 1`
- `hγ : ‖γ‖ = 1`

### `PhyslibColdAtoms.Scattering.NearIdeal.pair`

**The lasers of both atoms act on one part of a pair almost as ideal pulses do.**

```lean
theorem PhyslibColdAtoms.Scattering.NearIdeal.pair {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂]
  {L₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {L₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  {N₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2) PhyslibColdAtoms.Scattering.Space3}
  {M₁ M₂ : ℝ → PhyslibColdAtoms.Scattering.Space3 → Matrix (Fin 2) (Fin 2) ℂ}
  {u₁ u₂ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3} {σ₀ σ₁ : ℝ}
  (hs : σ₀ ≤ σ₁) {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {a : Fin 2 × Fin 2} {γ₁ γ₂ : ℂ}
  {z₁ z₂ : ℝ} (h₁ : PhyslibColdAtoms.Scattering.NearIdeal L₁ M₁ u₁ σ₀ σ₁ D₁ a.1 γ₁ z₁)
  (h₂ : PhyslibColdAtoms.Scattering.NearIdeal L₂ M₂ u₂ σ₀ σ₁ D₂ a.2 γ₂ z₂) (H₂ : L₂.Hermitian)
  (d₁ : ∀ (i : Fin 2 ⊕ ρ₁) (s : ℝ), L₁.strength i i s = 0)
  (d₂ : ∀ (i : Fin 2 ⊕ ρ₂) (s : ℝ), L₂.strength i i s = 0) (hM₁ : N₁.Turns u₁ σ₀ σ₁ M₁)
  (M0 : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), M₁ σ₀ κ = 1) (K₁ : N₁.Hermitian)
  (hγ : ‖γ₁‖ = 1) :
  ∃ W,
    (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Turns
        (fun κ => WithLp.toLp 2 (u₁ (WithLp.fst κ), u₂ (WithLp.snd κ))) σ₀ σ₁ W ∧
      (∀
          (κ :
            PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3),
          W σ₀ κ = 1) ∧
        ∀
          (κ :
            PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3),
          WithLp.fst κ ∈ D₁ →
            WithLp.snd κ ∈ D₂ →
              ‖WithLp.toLp 2 fun j =>
                    W σ₁ κ j (PhyslibColdAtoms.Scattering.rung₂ a) -
                      γ₁ * γ₂ *
                        PhyslibColdAtoms.Scattering.liftRung
                          (Matrix.of fun i j =>
                            M₁ σ₁ (WithLp.fst κ) i.1 j.1 * M₂ σ₁ (WithLp.snd κ) i.2 j.2)
                          a j‖ ≤
                z₁ + z₂
```

Hypotheses:

- `hs : σ₀ ≤ σ₁`
- `h₁ : PhyslibColdAtoms.Scattering.NearIdeal L₁ M₁ u₁ σ₀ σ₁ D₁ a.1 γ₁ z₁`
- `h₂ : PhyslibColdAtoms.Scattering.NearIdeal L₂ M₂ u₂ σ₀ σ₁ D₂ a.2 γ₂ z₂`
- `H₂ : L₂.Hermitian`
- `d₁ : ∀ (i : Fin 2 ⊕ ρ₁) (s : ℝ), L₁.strength i i s = 0`
- `d₂ : ∀ (i : Fin 2 ⊕ ρ₂) (s : ℝ), L₂.strength i i s = 0`
- `hM₁ : N₁.Turns u₁ σ₀ σ₁ M₁`
- `M0 : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), M₁ σ₀ κ = 1`
- `K₁ : N₁.Hermitian`
- `hγ : ‖γ₁‖ = 1`

## D. The whole flight

### `PhyslibColdAtoms.Scattering.sum_norm_le_card`

```lean
theorem PhyslibColdAtoms.Scattering.sum_norm_le_card.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) {c : ℝ} (c0 : 0 ≤ c)
  (hc : ↑(Fintype.card ι) = c ^ 2) : ∑ i, ‖x i‖ ≤ c * PhyslibColdAtoms.Scattering.sizeOf₂ x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `c0 : 0 ≤ c`
- `hc : ↑(Fintype.card ι) = c ^ 2`

### `PhyslibColdAtoms.Scattering.extend_flight`

The two states fly freely between the pulses, also among more states.

```lean
theorem PhyslibColdAtoms.Scattering.extend_flight {ρ₁ ρ₂ : Type} [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {M₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {M₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  {σ ρ₀ ρ' φ₁ φ₂ t : ℝ} (e₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a)
  (e₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a)
  {a₂ b₂ :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂)
  (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  PhyslibColdAtoms.Scattering.extend (b₂ ρ₀) j =
    (PhyslibColdAtoms.Scattering.mult fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
          (-(t * (PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy j κ)))
      (PhyslibColdAtoms.Scattering.extend (a₂ σ) j)
```

Hypotheses:

- `e₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a`
- `e₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a`
- `h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂`

### `PhyslibColdAtoms.Scattering.second_pulse_le`

A second pulse on two flights at once.

```lean
theorem PhyslibColdAtoms.Scattering.second_pulse_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {B M ρ₀ ρ' : ℝ}
  {L :
    PhyslibColdAtoms.Scattering.Lasers ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (S2 : L.Sound M B) (hρ : ρ₀ ≤ ρ') {T : ℝ}
  {b b' :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : L.Moves T ρ₀ ρ' b) (h' : L.Moves T ρ₀ ρ' b') {γ η : ℂ} (hγ : ‖γ‖ = 1)
  (e :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (b ρ' - (γ * η) • e) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (b ρ₀ - γ • b' ρ₀) +
      PhyslibColdAtoms.Scattering.sizeOf₂ (b' ρ' - η • e)
```

Hypotheses:

- `S2 : L.Sound M B`
- `hρ : ρ₀ ≤ ρ'`
- `h : L.Moves T ρ₀ ρ' b`
- `h' : L.Moves T ρ₀ ρ' b'`
- `hγ : ‖γ‖ = 1`

### `PhyslibColdAtoms.Scattering.after_flight`

The second pulse keeps what the first one is off by.

```lean
theorem PhyslibColdAtoms.Scattering.after_flight {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  {B M σ ρ₀ ρ' φ₁ φ₂ : ℝ} (S2 : (PhyslibColdAtoms.Scattering.pairLasers N₁ N₂).Sound M B)
  (hρ : ρ₀ ≤ ρ') {t : ℝ}
  (mE :
    ∀ (i : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      Measurable ((PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy i))
  (e₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a)
  (e₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a)
  {a b b' :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {a₂ b₂ :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t (2 * t) σ ρ₀ ρ' a b)
  (h₂ : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂)
  (h' : (PhyslibColdAtoms.Scattering.pairLasers N₁ N₂).Moves (2 * t) ρ₀ ρ' b')
  (h0 : b' ρ₀ = PhyslibColdAtoms.Scattering.extend (b₂ ρ₀)) {γ η : ℂ} (hγ : ‖γ‖ = 1) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (b ρ' - (γ * η) • PhyslibColdAtoms.Scattering.extend (b₂ ρ')) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (a σ - γ • PhyslibColdAtoms.Scattering.extend (a₂ σ)) +
      PhyslibColdAtoms.Scattering.sizeOf₂ (b' ρ' - η • PhyslibColdAtoms.Scattering.extend (b₂ ρ'))
```

Hypotheses:

- `S2 : (PhyslibColdAtoms.Scattering.pairLasers N₁ N₂).Sound M B`
- `hρ : ρ₀ ≤ ρ'`
- `mE : ∀ (i : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable ((PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy i)`
- `e₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a`
- `e₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a`
- `h : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t (2 * t) σ ρ₀ ρ' a b`
- `h₂ : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂`
- `h' : (PhyslibColdAtoms.Scattering.pairLasers N₁ N₂).Moves (2 * t) ρ₀ ρ' b'`
- `h0 : b' ρ₀ = PhyslibColdAtoms.Scattering.extend (b₂ ρ₀)`
- `hγ : ‖γ‖ = 1`

### `PhyslibColdAtoms.Scattering.sum_parts_le`

The parts of a pair between the pulses, one for each start and each state.

```lean
theorem PhyslibColdAtoms.Scattering.sum_parts_le
  {W :
    Fin 2 × Fin 2 →
      ℝ →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
  {L :
    PhyslibColdAtoms.Scattering.Lasers (Fin 2 × Fin 2)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hH : L.Hermitian)
  {u :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3}
  {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (hW : ∀ (a : Fin 2 × Fin 2), L.Turns (u a) s₀ s₁ (W a))
  (W0 :
    ∀ (a : Fin 2 × Fin 2)
      (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      W a s₀ κ = 1)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∑ c, ‖(PhyslibColdAtoms.Scattering.mult fun κ => W c.1 s₁ κ c.2 c.1) (f c.1)‖ ≤
    4 * PhyslibColdAtoms.Scattering.sizeOf₂ f
```

Hypotheses:

- `hH : L.Hermitian`
- `hs : s₀ ≤ s₁`
- `hW : ∀ (a : Fin 2 × Fin 2), L.Turns (u a) s₀ s₁ (W a)`
- `W0 : ∀ (a : Fin 2 × Fin 2) (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), W a s₀ κ = 1`

### `PhyslibColdAtoms.Scattering.two_pulses_close`

**The whole flight of a pair, compared place by place.** `f` is the pair long after the collision, with momenta in `D₁` and `D₂`. The lasers of each atom act on each part almost as the ideal pulses do, up to `z₁` and `z₂` for the
mirrors and up to `w₁` and `w₂` for the splitting pulses. Then the amplitudes in all states after both pulses are those of the ideal flight, with a common phase, up to the part `2(z₁ + z₂) + 4(w₁ + w₂)`.

```lean
theorem PhyslibColdAtoms.Scattering.two_pulses_close {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  {B M M' σ ρ₀ ρ' φ₁ φ₂ : ℝ} {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ') (m₁ : M₁.OneAtom M B)
  (n₁ : N₁.OneAtom M B) (m₂ : M₂.OneAtom M' B) (n₂ : N₂.OneAtom M' B)
  (e₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a)
  (e₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a) {γ₁ γ₂ η₁ η₂ : ℂ} (g₁ : ‖γ₁‖ = 1)
  (g₂ : ‖γ₂‖ = 1) (h₁ : ‖η₁‖ = 1) {z₁ z₂ w₁ w₂ : ℝ} (z0 : 0 ≤ z₁ + z₂) (w0 : 0 ≤ w₁ + w₂)
  (near₁ :
    ∀ (a : Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal M₁ (A₁.mirrorTurn a) (A₁.velocity a) 0 σ D₁ a γ₁ z₁)
  (near₂ :
    ∀ (a : Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal M₂ (A₂.mirrorTurn a) (A₂.velocity a) 0 σ D₂ a γ₂ z₂)
  (far₁ :
    ∀ (c : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal N₁ (A₁.splitTurn φ₁ c)
        (fun κ => (1 / 2) • (A₁.velocity c.1 κ + A₁.velocity c.2 κ)) ρ₀ ρ' D₁ c.2 η₁ w₁)
  (far₂ :
    ∀ (c : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal N₂ (A₂.splitTurn φ₂ c)
        (fun κ => (1 / 2) • (A₂.velocity c.1 κ + A₂.velocity c.2 κ)) ρ₀ ρ' D₂ c.2 η₂ w₂)
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0)
  {a₂ b₂ :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n))
  (start :
    Filter.Tendsto (fun n => ‖a₂ n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀
      {a b :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))},
      PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ (t n) (2 * t n) σ ρ₀ ρ' a b →
        a 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0) →
          PhyslibColdAtoms.Scattering.sizeOf₂
              (b ρ' - (γ₁ * γ₂ * (η₁ * η₂)) • PhyslibColdAtoms.Scattering.extend (b₂ n ρ')) ≤
            (2 * (z₁ + z₂) + 4 * (w₁ + w₂)) * PhyslibColdAtoms.Scattering.sizeOf₂ f + ε
```

Hypotheses:

- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `m₁ : M₁.OneAtom M B`
- `n₁ : N₁.OneAtom M B`
- `m₂ : M₂.OneAtom M' B`
- `n₂ : N₂.OneAtom M' B`
- `e₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a`
- `e₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a`
- `g₁ : ‖γ₁‖ = 1`
- `g₂ : ‖γ₂‖ = 1`
- `h₁ : ‖η₁‖ = 1`
- `z0 : 0 ≤ z₁ + z₂`
- `w0 : 0 ≤ w₁ + w₂`
- `near₁ : ∀ (a : Fin 2), PhyslibColdAtoms.Scattering.NearIdeal M₁ (A₁.mirrorTurn a) (A₁.velocity a) 0 σ D₁ a γ₁ z₁`
- `near₂ : ∀ (a : Fin 2), PhyslibColdAtoms.Scattering.NearIdeal M₂ (A₂.mirrorTurn a) (A₂.velocity a) 0 σ D₂ a γ₂ z₂`
- `far₁ : ∀ (c : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.NearIdeal N₁ (A₁.splitTurn φ₁ c) (fun κ => (1 / 2) • (A₁.velocity c.1 κ + A₁.velocity c.2 κ)) ρ₀ ρ' D₁ c.2 η₁ w₁`
- `far₂ : ∀ (c : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.NearIdeal N₂ (A₂.splitTurn φ₂ c) (fun κ => (1 / 2) • (A₂.velocity c.1 κ + A₂.velocity c.2 κ)) ρ₀ ρ' D₂ c.2 η₂ w₂`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)`
- `start : Filter.Tendsto (fun n => ‖a₂ n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
- `hε : 0 < ε`
