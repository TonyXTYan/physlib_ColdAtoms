# A state far below all others that it is coupled to

Module `PhyslibColdAtoms.Scattering.LowestState`, source [`PhyslibColdAtoms/Scattering/LowestState.lean`](../../../PhyslibColdAtoms/Scattering/LowestState.lean).

## Overview

A finite number of states with fixed energies and couplings that don't change with the time. One state `a` lies at least `G` below all others that it is coupled to, and the couplings are at most `v < G`. Then there is a state with a sharp energy next to `a`, and the couplings only turn the phase of `a`, for as long as they act. This file also bounds how
much the energy of that state is shifted and how the shift depends on the momentum.

## Key results

* `exists_low_state` : **the state with a sharp energy next to `a`**. It differs from `a` by at most `v/(G - v)`, and its energy is shifted by at most `v²/(G - v)`.
* `exists_low_shift` : the shift as a function of the momentum, with the slope at most `w (v/(G - v))²`.
* `Lasers.Turns.stays_sharp` : **an atom that starts in `a` stays there up to `2v/(G - v)`, however long the couplings act.**

## Hypotheses

Finitely many states. The gap `G` holds for the states that `a` is coupled to over any number of steps, and nothing is said on the others. The differences of the energies change by at most `w` per momentum.

### `PhyslibColdAtoms.Scattering.withCouplings`

The matrix with the energies `E` and the couplings `B`.

```lean
def PhyslibColdAtoms.Scattering.withCouplings.{u_1} {ι : Type u_1} [DecidableEq ι] (E : ι → ℝ)
  (B : Matrix ι ι ℂ) : Matrix ι ι ℂ
```

Definition:

```lean
def withCouplings (E : ι → ℝ) (B : Matrix ι ι ℂ) : Matrix ι ι ℂ := Matrix.diagonal (fun i => (E i : ℂ)) + B
```

### `PhyslibColdAtoms.Scattering.meanEnergy`

The mean energy.

```lean
def PhyslibColdAtoms.Scattering.meanEnergy.{u_1} {ι : Type u_1} [Fintype ι] (E : ι → ℝ)
  (B : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ
```

Definition:

```lean
noncomputable def meanEnergy (E : ι → ℝ) (B : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := ∑ i, E i * ‖x i‖ ^ 2 + (∑ i, conj (x i) * ∑ j, B i j * x j).re
```

### `PhyslibColdAtoms.Scattering.exists_lowest`

**The lowest state.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_lowest.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] (E : ι → ℝ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
  ∃ l x,
    x ≠ 0 ∧
      (∀ (i : ι), ↑(E i) * x i + ∑ j, B i j * x j = ↑l * x i) ∧
        ∀ (y : ι → ℂ), l * ∑ i, ‖y i‖ ^ 2 ≤ PhyslibColdAtoms.Scattering.meanEnergy E B y
```

Hypotheses:

- `[Nonempty ι]`
- `hB : B.IsHermitian`

### `PhyslibColdAtoms.Scattering.norm_couplings_le`

Couplings whose rows add up to at most `v` are no larger than `v`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_couplings_le.{u_1} {ι : Type u_1} [Fintype ι] {B : Matrix ι ι ℂ}
  (hB : B.IsHermitian) {v : ℝ} (v0 : 0 ≤ v) (row : ∀ (i : ι), ∑ j, ‖B i j‖ ≤ v) (x : ι → ℂ) :
  ‖WithLp.toLp 2 fun i => ∑ j, B i j * x j‖ ≤ v * ‖WithLp.toLp 2 x‖
```

Hypotheses:

- `hB : B.IsHermitian`
- `v0 : 0 ≤ v`
- `row : ∀ (i : ι), ∑ j, ‖B i j‖ ≤ v`

### `PhyslibColdAtoms.Scattering.meanEnergy_sharp`

The mean energy of a state with the sharp energy `l`.

```lean
theorem PhyslibColdAtoms.Scattering.meanEnergy_sharp.{u_1} {ι : Type u_1} [Fintype ι] {E : ι → ℝ}
  {B : Matrix ι ι ℂ} {l : ℝ} {y : ι → ℂ}
  (h : ∀ (i : ι), ↑(E i) * y i + ∑ j, B i j * y j = ↑l * y i) :
  PhyslibColdAtoms.Scattering.meanEnergy E B y = l * ∑ i, ‖y i‖ ^ 2
```

Hypotheses:

- `h : ∀ (i : ι), ↑(E i) * y i + ∑ j, B i j * y j = ↑l * y i`

### `PhyslibColdAtoms.Scattering.rest_small`

What a state with an energy `l ≤ 0` has in the states that lie at `G` or higher.

```lean
theorem PhyslibColdAtoms.Scattering.rest_small.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {E' : ι → ℝ}
  {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {v G l : ℝ} (v0 : 0 ≤ v) (hG : v ≤ G)
  (row : ∀ (i : ι), ∑ j, ‖B i j‖ ≤ v) (l0 : l ≤ 0) {a : ι} (Ej : ∀ (j : ι), j ≠ a → G ≤ E' j)
  {y : ι → ℂ} (hy : ∀ (i : ι), ↑(E' i) * y i + ∑ j, B i j * y j = ↑l * y i) :
  G * ‖WithLp.toLp 2 (y - Pi.single a (y a))‖ ≤ v * ‖WithLp.toLp 2 y‖
```

Hypotheses:

- `hB : B.IsHermitian`
- `v0 : 0 ≤ v`
- `hG : v ≤ G`
- `row : ∀ (i : ι), ∑ j, ‖B i j‖ ≤ v`
- `l0 : l ≤ 0`
- `Ej : ∀ (j : ι), j ≠ a → G ≤ E' j`
- `hy : ∀ (i : ι), ↑(E' i) * y i + ∑ j, B i j * y j = ↑l * y i`

### `PhyslibColdAtoms.Scattering.seenFrom`

The energies seen from the state `a`, with all states outside of `C` put at `G`.

```lean
def PhyslibColdAtoms.Scattering.seenFrom.{u_1} {ι : Type u_1} (E : ι → ℝ) (C : ι → Prop) (a : ι) (G : ℝ)
  (j : ι) : ℝ
```

Definition:

```lean
noncomputable def seenFrom (E : ι → ℝ) (C : ι → Prop) (a : ι) (G : ℝ) (j : ι) : ℝ := by classical exact if C j then E j - E a else G
```

### `PhyslibColdAtoms.Scattering.exists_low_state`

**A state `a` that lies at least `G` below all others that it is coupled to**, over any number of steps. `C` holds those. When the couplings are at most `v`, there is a state `x` with a sharp energy that differs from `a` by at most `v/(G - v)`. Its energy is lower than that of `a` by the shift `l`.

```lean
theorem PhyslibColdAtoms.Scattering.exists_low_state.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (E : ι → ℝ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {v G : ℝ} (v0 : 0 ≤ v) (hG : v < G)
  (row : ∀ (i : ι), ∑ j, ‖B i j‖ ≤ v) {a : ι} (ha : B a a = 0) {C : ι → Prop} (aC : C a)
  (keep : ∀ (i j : ι), B i j ≠ 0 → (C i ↔ C j)) (gap : ∀ (j : ι), C j → j ≠ a → E a + G ≤ E j) :
  ∃ l x,
    x a = 1 ∧
      (∀ (i : ι), ↑(E i) * x i + ∑ j, B i j * x j = ↑(E a + l) * x i) ∧
        ‖WithLp.toLp 2 (x - Pi.single a 1)‖ ≤ v / (G - v) ∧
          |l| ≤ v * (v / (G - v)) ∧
            (∀ (j : ι), ¬C j → x j = 0) ∧
              PhyslibColdAtoms.Scattering.meanEnergy (PhyslibColdAtoms.Scattering.seenFrom E C a G)
                    B x =
                  l * ∑ i, ‖x i‖ ^ 2 ∧
                ∀ (y : ι → ℂ),
                  l * ∑ i, ‖y i‖ ^ 2 ≤
                    PhyslibColdAtoms.Scattering.meanEnergy
                      (PhyslibColdAtoms.Scattering.seenFrom E C a G) B y
```

Hypotheses:

- `hB : B.IsHermitian`
- `v0 : 0 ≤ v`
- `hG : v < G`
- `row : ∀ (i : ι), ∑ j, ‖B i j‖ ≤ v`
- `ha : B a a = 0`
- `aC : C a`
- `keep : ∀ (i j : ι), B i j ≠ 0 → (C i ↔ C j)`
- `gap : ∀ (j : ι), C j → j ≠ a → E a + G ≤ E j`

### `PhyslibColdAtoms.Scattering.shift_sub_le`

**The shift of the energy hardly depends on the momentum.** When the energies of the other states, seen from `a`, change by at most `w`, then the shift grows by at most `w` times the part of the other states in `x`.

```lean
theorem PhyslibColdAtoms.Scattering.shift_sub_le.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {E E' : ι → ℝ} {B : Matrix ι ι ℂ} {C : ι → Prop} {a : ι} {G w l l' : ℝ} (w0 : 0 ≤ w) (aC : C a)
  (near : ∀ (j : ι), |E' j - E' a - (E j - E a)| ≤ w) {x : ι → ℂ} (xa : x a = 1)
  (e :
    PhyslibColdAtoms.Scattering.meanEnergy (PhyslibColdAtoms.Scattering.seenFrom E C a G) B x =
      l * ∑ i, ‖x i‖ ^ 2)
  (low :
    ∀ (y : ι → ℂ),
      l' * ∑ i, ‖y i‖ ^ 2 ≤
        PhyslibColdAtoms.Scattering.meanEnergy (PhyslibColdAtoms.Scattering.seenFrom E' C a G) B
          y) :
  l' - l ≤ w * ‖PhyslibColdAtoms.Scattering.vec (x - Pi.single a 1)‖ ^ 2
```

Hypotheses:

- `w0 : 0 ≤ w`
- `aC : C a`
- `near : ∀ (j : ι), |E' j - E' a - (E j - E a)| ≤ w`
- `xa : x a = 1`
- `e : PhyslibColdAtoms.Scattering.meanEnergy (PhyslibColdAtoms.Scattering.seenFrom E C a G) B x = l * ∑ i, ‖x i‖ ^ 2`
- `low : ∀ (y : ι → ℂ), l' * ∑ i, ‖y i‖ ^ 2 ≤ PhyslibColdAtoms.Scattering.meanEnergy (PhyslibColdAtoms.Scattering.seenFrom E' C a G) B y`

### `PhyslibColdAtoms.Scattering.exists_low_shift`

**The shift as a function of the momentum**, for all momenta in `D`: it is at most `v²/(G - v)`, and its slope is at most `w (v/(G - v))²`.

```lean
theorem PhyslibColdAtoms.Scattering.exists_low_shift.{u_1, u_2} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : Type u_2} [NormedAddCommGroup S] {E : ι → S → ℝ} {D : Set S} {B : Matrix ι ι ℂ}
  (hB : B.IsHermitian) {v G w : ℝ} (v0 : 0 ≤ v) (w0 : 0 ≤ w) (hG : v < G)
  (row : ∀ (i : ι), ∑ j, ‖B i j‖ ≤ v) {a : ι} (ha : B a a = 0) {C : ι → Prop} (aC : C a)
  (keep : ∀ (i j : ι), B i j ≠ 0 → (C i ↔ C j))
  (gap : ∀ κ ∈ D, ∀ (j : ι), C j → j ≠ a → E a κ + G ≤ E j κ)
  (kick : ∀ (j : ι) (κ κ' : S), |E j κ - E a κ - (E j κ' - E a κ')| ≤ w * ‖κ - κ'‖) :
  ∃ s,
    (∀ (κ κ' : S), |s κ - s κ'| ≤ w * (v / (G - v)) ^ 2 * ‖κ - κ'‖) ∧
      (∀ (κ : S), |s κ| ≤ v * (v / (G - v))) ∧
        ∀ κ ∈ D,
          ∃ x,
            x a = 1 ∧
              (∀ (i : ι), ↑(E i κ) * x i + ∑ j, B i j * x j = ↑(E a κ + s κ) * x i) ∧
                ‖PhyslibColdAtoms.Scattering.vec (x - Pi.single a 1)‖ ≤ v / (G - v)
```

Hypotheses:

- `hB : B.IsHermitian`
- `v0 : 0 ≤ v`
- `w0 : 0 ≤ w`
- `hG : v < G`
- `row : ∀ (i : ι), ∑ j, ‖B i j‖ ≤ v`
- `ha : B a a = 0`
- `aC : C a`
- `keep : ∀ (i j : ι), B i j ≠ 0 → (C i ↔ C j)`
- `gap : ∀ κ ∈ D, ∀ (j : ι), C j → j ≠ a → E a κ + G ≤ E j κ`
- `kick : ∀ (j : ι) (κ κ' : S), |E j κ - E a κ - (E j κ' - E a κ')| ≤ w * ‖κ - κ'‖`

## B. Its motion

### `PhyslibColdAtoms.Scattering.Lasers.Turns.stays_sharp`

**A state with a sharp energy only turns its phase.** When the couplings stay the same from `σ₀` to `σ₁`, an atom that starts in the state `a` stays there up to twice the distance of `a` from the state `x`. Its phase shows the shift `l` of the energy.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.stays_sharp.{u_1, u_2} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {S : Type u_2} [MeasurableSpace S] {L : PhyslibColdAtoms.Scattering.Lasers ι S}
  {u : S → S} (hH : L.Hermitian) {σ₀ σ₁ : ℝ} (hs : σ₀ ≤ σ₁) {W : ℝ → S → Matrix ι ι ℂ}
  (h : L.Turns u σ₀ σ₁ W) (W0 : ∀ (κ : S), W σ₀ κ = 1) {κ : S} {B : Matrix ι ι ℂ}
  (hB : ∀ s ∈ Set.Ico σ₀ σ₁, ∀ (i k : ι), L.strength i k s * L.profile i k (u κ) = B i k) {a : ι}
  {l : ℝ} {x : ι → ℂ} (xa : x a = 1)
  (sharp : ∀ (i : ι), ↑(L.energy i κ) * x i + ∑ j, B i j * x j = ↑(L.energy a κ + l) * x i) :
  ‖PhyslibColdAtoms.Scattering.vec fun i =>
        W σ₁ κ i a - PhyslibQuantumMechanics.Bragg.ph (-((σ₁ - σ₀) * l)) * Pi.single a 1 i‖ ≤
    2 * ‖PhyslibColdAtoms.Scattering.vec (x - Pi.single a 1)‖
```

Hypotheses:

- `hH : L.Hermitian`
- `hs : σ₀ ≤ σ₁`
- `h : L.Turns u σ₀ σ₁ W`
- `W0 : ∀ (κ : S), W σ₀ κ = 1`
- `hB : ∀ s ∈ Set.Ico σ₀ σ₁, ∀ (i k : ι), L.strength i k s * L.profile i k (u κ) = B i k`
- `xa : x a = 1`
- `sharp : ∀ (i : ι), ↑(L.energy i κ) * x i + ∑ j, B i j * x j = ↑(L.energy a κ + l) * x i`
