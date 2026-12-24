# The entangled pair that a collision makes

Module `PhyslibColdAtoms.Scattering.HaloPairs`, source [`PhyslibColdAtoms/Scattering/HaloPairs.lean`](../../../PhyslibColdAtoms/Scattering/HaloPairs.lean).

## Overview

Two different atoms start with one relative momentum `ħκ₀` and interact through a contact term
`g δ(x₁ - x₂)` in a box of volume `Ω`. The total momentum is conserved, so the state is
`∑ c_κ(t) |P₁ + κ⟩|P₂ - κ⟩` with one amplitude for each relative momentum. The contact term couples
every relative momentum to every other with the same strength `G = g/Ω`:

`iħ ċ_κ = ε_κ c_κ + G ∑_κ' c_κ'`, with `ε_κ = ħ²κ²/2m_r`.

Here the relative momenta are any finite set of modes, so there is a largest momentum.

## Key results

* `IsCollidingPair.eq_of_energy_eq` : **all scattered pairs of the same energy have the same
  amplitude and the same phase**, at every time and to all orders in the interaction.
* `IsCollidingPair.sum_normSq` : the probabilities add up to one.
* `IsCollidingPair.first_order` : to first order `c_κ = -(iG/ħ)∫₀ᵗ e^{i(ε_κ-ε₀)s/ħ}ds`, with an
  error of at most `(|G|nt/ħ)²/2` for `n` modes; `IsCollidingPair.norm_firstOrder_le` : without
  energy conservation this stays small, `norm_on_shell_sub_le` : with it, it grows like `t`.
* `IsCollidingPair.bell`, `bell_of_norm_eq`, `chsh` : **two pairs of opposite directions on the halo
  are a Bell state**: a `π/2` Bragg pulse on each atom gives the correlation `-cos(φ_A + φ_B)` and
  the CHSH value `2√2`.
* `reducedState_eq`, `purity_eq_inv_card` : one atom alone is a mixture of its momenta, with purity
  `1/n` when `n` directions are equally likely.

## Hypotheses

Contact interaction with finitely many modes, one sharp total momentum and one sharp initial
relative momentum, one pair per trial, ideal pulses, and only trials with both atoms in the chosen
modes are counted.

## A. The amplitudes

### `PhyslibColdAtoms.Scattering.IsCollidingPair`

The amplitudes `c i` of a pair with energies `ε i` of the relative motion, coupled by a contact
term of strength `G` between any two modes, that starts in the mode `i₀`.

```lean
structure PhyslibColdAtoms.Scattering.IsCollidingPair.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (ħ G : ℝ) (ε : ι → ℝ) (i₀ : ι) (c : ι → ℝ → ℂ) : Prop
```

Definition:

```lean
structure IsCollidingPair (ħ G : ℝ) (ε : ι → ℝ) (i₀ : ι) (c : ι → ℝ → ℂ) : Prop where
  hasDerivAt : ∀ i t, HasDerivAt (c i)
    (-(Complex.I / ħ) * (ε i * c i t + G * ∑ j, c j t)) t
  start : ∀ i, c i 0 = if i = i₀ then 1 else 0
```

### `PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack`

The phase `e^{iεt/ħ}` of free motion, taken out of the amplitudes.

```lean
def PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack (ħ e t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def turnBack (ħ e t : ℝ) : ℂ := Complex.exp (((e / ħ * t : ℝ) : ℂ) * Complex.I)
```

### `PhyslibColdAtoms.Scattering.IsCollidingPair.norm_turnBack`

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.norm_turnBack (ħ e t : ℝ) :
  ‖PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack ħ e t‖ = 1
```

### `PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack_zero`

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack_zero (ħ e : ℝ) :
  PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack ħ e 0 = 1
```

### `PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack_mul`

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack_mul (ħ e e' t : ℝ) :
  PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack ħ e t *
      PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack ħ e' t =
    PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack ħ (e + e') t
```

### `PhyslibColdAtoms.Scattering.IsCollidingPair.hasDerivAt_turnBack`

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.hasDerivAt_turnBack (ħ e t : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack ħ e)
    (PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack ħ e t * (Complex.I / ↑ħ * ↑e)) t
```

### `PhyslibColdAtoms.Scattering.IsCollidingPair.continuous_turnBack`

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.continuous_turnBack (ħ e : ℝ) :
  Continuous (PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack ħ e)
```

### `PhyslibColdAtoms.Scattering.IsCollidingPair.hasDerivAt_free`

Without the free phase only the interaction changes the amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.hasDerivAt_free.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {ħ G : ℝ} {ε : ι → ℝ} {i₀ : ι} {c : ι → ℝ → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c) (i : ι) (t : ℝ) :
  HasDerivAt (fun t => PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack ħ (ε i) t * c i t)
    (-(Complex.I / ↑ħ) * ↑G *
      (PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack ħ (ε i) t * ∑ j, c j t))
    t
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c`

### `PhyslibColdAtoms.Scattering.IsCollidingPair.continuous`

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.continuous.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {ħ G : ℝ} {ε : ι → ℝ} {i₀ : ι} {c : ι → ℝ → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c) (i : ι) : Continuous (c i)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c`

### `PhyslibColdAtoms.Scattering.IsCollidingPair.eq_of_energy_eq`

**Scattered pairs of the same energy have the same amplitude**, phase included, at every time
and to all orders in the interaction. So the collision fills the halo coherently: the state is one
superposition of all directions.

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.eq_of_energy_eq.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {ħ G : ℝ} {ε : ι → ℝ} {i₀ : ι} {c : ι → ℝ → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c) {i j : ι} (hi : i ≠ i₀) (hj : j ≠ i₀)
  (he : ε i = ε j) (t : ℝ) : c i t = c j t
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c`
- `hi : i ≠ i₀`
- `hj : j ≠ i₀`
- `he : ε i = ε j`

### `PhyslibColdAtoms.Scattering.IsCollidingPair.sum_normSq`

**The probabilities add up to one** at every time.

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.sum_normSq.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {ħ G : ℝ} {ε : ι → ℝ} {i₀ : ι} {c : ι → ℝ → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c) (t : ℝ) : ∑ i, ‖c i t‖ ^ 2 = 1
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c`

### `PhyslibColdAtoms.Scattering.IsCollidingPair.norm_le_one`

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.norm_le_one.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {ħ G : ℝ} {ε : ι → ℝ} {i₀ : ι} {c : ι → ℝ → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c) (i : ι) (t : ℝ) : ‖c i t‖ ≤ 1
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c`

## B. First order

### `PhyslibColdAtoms.Scattering.IsCollidingPair.firstOrder`

The amplitude to first order, without the phase of free motion:
`-(iG/ħ)∫₀ᵗ e^{i(ε_i - ε₀)s/ħ}ds`.

```lean
def PhyslibColdAtoms.Scattering.IsCollidingPair.firstOrder.{u_1} {ι : Type u_1} (ħ G : ℝ) (ε : ι → ℝ)
  (i₀ i : ι) (t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def firstOrder (ħ G : ℝ) (ε : ι → ℝ) (i₀ i : ι) (t : ℝ) : ℂ :=
  -(Complex.I / ħ) * G * ∫ s in (0 : ℝ)..t, turnBack ħ (ε i - ε i₀) s
```

### `PhyslibColdAtoms.Scattering.IsCollidingPair.norm_coupling`

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.norm_coupling {ħ : ℝ} (hħ : 0 < ħ) (G : ℝ) :
  ‖-(Complex.I / ↑ħ) * ↑G‖ = |G| / ħ
```

Hypotheses:

- `hħ : 0 < ħ`

### `PhyslibColdAtoms.Scattering.IsCollidingPair.first_order`

**First-order perturbation theory with its error.** For `n` modes the amplitudes are those of
first order up to `(|G|nt/ħ)²/2`.

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.first_order.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {ħ G : ℝ} {ε : ι → ℝ} {i₀ : ι} {c : ι → ℝ → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c) (hħ : 0 < ħ) (i : ι) {t : ℝ}
  (ht : 0 ≤ t) :
  ‖(PhyslibColdAtoms.Scattering.IsCollidingPair.turnBack ħ (ε i) t * c i t -
          if i = i₀ then 1 else 0) -
        PhyslibColdAtoms.Scattering.IsCollidingPair.firstOrder ħ G ε i₀ i t‖ ≤
    (|G| * ↑(Fintype.card ι) * t / ħ) ^ 2 / 2
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Scattering.IsCollidingPair.firstOrder_on_shell`

With energy conservation the first-order amplitude is `-iGt/ħ`.

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.firstOrder_on_shell.{u_1} {ι : Type u_1} (ħ G : ℝ)
  {ε : ι → ℝ} {i₀ i : ι} (he : ε i = ε i₀) (t : ℝ) :
  PhyslibColdAtoms.Scattering.IsCollidingPair.firstOrder ħ G ε i₀ i t = -(Complex.I / ↑ħ) * ↑G * ↑t
```

Hypotheses:

- `he : ε i = ε i₀`

### `PhyslibColdAtoms.Scattering.IsCollidingPair.norm_firstOrder_le`

Without energy conservation it stays below `2|G|/|ε_i - ε₀|` at all times.

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.norm_firstOrder_le.{u_1} {ι : Type u_1} {ħ : ℝ}
  (hħ : 0 < ħ) (G : ℝ) {ε : ι → ℝ} {i₀ i : ι} (he : ε i ≠ ε i₀) (t : ℝ) :
  ‖PhyslibColdAtoms.Scattering.IsCollidingPair.firstOrder ħ G ε i₀ i t‖ ≤ 2 * |G| / |ε i - ε i₀|
```

Hypotheses:

- `hħ : 0 < ħ`
- `he : ε i ≠ ε i₀`

### `PhyslibColdAtoms.Scattering.IsCollidingPair.norm_on_shell_sub_le`

On the halo the amplitude grows like `|G|t/ħ`, up to the second-order error.

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.norm_on_shell_sub_le.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {ħ G : ℝ} {ε : ι → ℝ} {i₀ : ι} {c : ι → ℝ → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c) (hħ : 0 < ħ) {i : ι} (hi : i ≠ i₀)
  (he : ε i = ε i₀) {t : ℝ} (ht : 0 ≤ t) :
  |‖c i t‖ - |G| * t / ħ| ≤ (|G| * ↑(Fintype.card ι) * t / ħ) ^ 2 / 2
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c`
- `hħ : 0 < ħ`
- `hi : i ≠ i₀`
- `he : ε i = ε i₀`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Scattering.IsCollidingPair.ne_zero_on_shell`

So at early times pairs do scatter onto the halo.

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.ne_zero_on_shell.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {ħ G : ℝ} {ε : ι → ℝ} {i₀ : ι} {c : ι → ℝ → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c) (hħ : 0 < ħ) (hG : G ≠ 0) {i : ι}
  (hi : i ≠ i₀) (he : ε i = ε i₀) {t : ℝ} (ht : 0 < t)
  (ht' : |G| * ↑(Fintype.card ι) ^ 2 * t / ħ < 2) : c i t ≠ 0
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c`
- `hħ : 0 < ħ`
- `hG : G ≠ 0`
- `hi : i ≠ i₀`
- `he : ε i = ε i₀`
- `ht : 0 < t`
- `ht' : |G| * ↑(Fintype.card ι) ^ 2 * t / ħ < 2`

## C. Two directions: a Bell state

### `PhyslibColdAtoms.Scattering.selectedPair`

The part of the pair state in which atom one is in one of two momenta and atom two in one of
their two partners. Momentum conservation leaves only the amplitudes `u` for the first pair of
opposite directions and `w` for the second.

```lean
def PhyslibColdAtoms.Scattering.selectedPair (u w : ℂ) : PhyslibQuantumMechanics.Bell.PairState
```

Definition:

```lean
noncomputable def selectedPair (u w : ℂ) : PairState := fun ij =>
  if ij = (0, 0) then u else if ij = (1, 1) then w else 0
```

### `PhyslibColdAtoms.Scattering.selectedPair_eq`

With amplitudes of the same size it is a momentum-entangled Bell state, up to a factor.

```lean
theorem PhyslibColdAtoms.Scattering.selectedPair_eq (u : ℂ) (α : ℝ) :
  PhyslibColdAtoms.Scattering.selectedPair u (PhyslibQuantumMechanics.Bragg.ph α * u) =
    (↑√2 * u) • PhyslibQuantumMechanics.Bell.momentumPair α
```

### `PhyslibColdAtoms.Scattering.outProb_smul`

```lean
theorem PhyslibColdAtoms.Scattering.outProb_smul (U V : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ)
  (Ψ : PhyslibQuantumMechanics.Bell.PairState) (i j : Fin 2) :
  PhyslibQuantumMechanics.Bell.outProb U V (z • Ψ) i j =
    Complex.normSq z * PhyslibQuantumMechanics.Bell.outProb U V Ψ i j
```

### `PhyslibColdAtoms.Scattering.selectedCorr`

The correlation of the outcomes among the trials in which both atoms are found in the selected
modes.

```lean
def PhyslibColdAtoms.Scattering.selectedCorr (U V : Matrix (Fin 2) (Fin 2) ℂ)
  (Ψ : PhyslibQuantumMechanics.Bell.PairState) : ℝ
```

Definition:

```lean
noncomputable def selectedCorr (U V : Matrix (Fin 2) (Fin 2) ℂ) (Ψ : PairState) : ℝ :=
  corr (outProb U V Ψ) / ∑ i, ∑ j, outProb U V Ψ i j
```

### `PhyslibColdAtoms.Scattering.selectedCorr_splitter`

**Bragg pulses on two pairs of directions** with amplitudes that differ by the phase `α` give
the correlation `-cos(φ_A + φ_B - α)`, however rare the scattering is.

```lean
theorem PhyslibColdAtoms.Scattering.selectedCorr_splitter {u : ℂ} (hu : u ≠ 0) (α φA φB : ℝ) :
  PhyslibColdAtoms.Scattering.selectedCorr (PhyslibQuantumMechanics.Bragg.splitter φA)
      (PhyslibQuantumMechanics.Bragg.splitter φB)
      (PhyslibColdAtoms.Scattering.selectedPair u (PhyslibQuantumMechanics.Bragg.ph α * u)) =
    -Real.cos (φA + φB - α)
```

Hypotheses:

- `hu : u ≠ 0`

### `PhyslibColdAtoms.Scattering.IsCollidingPair.bell`

**The halo is entangled.** Take two directions `a`, `b` on the halo, that is two scattered modes
of the same energy, for atom one, and the opposite ones for atom two. After a `π/2` Bragg pulse that
mixes the two momenta of each atom, the outcomes are correlated as `-cos(φ_A + φ_B)`. The proof does
not use that the directions differ, but only then is `selectedPair` a part of the pair state.

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.bell.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {ħ G : ℝ} {ε : ι → ℝ} {i₀ : ι} {c : ι → ℝ → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c) {a b : ι} (_hab : a ≠ b)
  (ha : a ≠ i₀) (hb : b ≠ i₀) (he : ε a = ε b) {t : ℝ} (h0 : c a t ≠ 0) (φA φB : ℝ) :
  PhyslibColdAtoms.Scattering.selectedCorr (PhyslibQuantumMechanics.Bragg.splitter φA)
      (PhyslibQuantumMechanics.Bragg.splitter φB)
      (PhyslibColdAtoms.Scattering.selectedPair (c a t) (c b t)) =
    -Real.cos (φA + φB)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c`
- `_hab : a ≠ b`
- `ha : a ≠ i₀`
- `hb : b ≠ i₀`
- `he : ε a = ε b`
- `h0 : c a t ≠ 0`

### `PhyslibColdAtoms.Scattering.IsCollidingPair.chsh`

**It violates the CHSH inequality as much as quantum mechanics allows**: `S = 2√2`.

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.chsh.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {ħ G : ℝ} {ε : ι → ℝ} {i₀ : ι} {c : ι → ℝ → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c) {a b : ι} (hab : a ≠ b) (ha : a ≠ i₀)
  (hb : b ≠ i₀) (he : ε a = ε b) {t : ℝ} (h0 : c a t ≠ 0) :
  PhyslibQuantumMechanics.Bell.bellS
      (fun φA φB =>
        PhyslibColdAtoms.Scattering.selectedCorr (PhyslibQuantumMechanics.Bragg.splitter φA)
          (PhyslibQuantumMechanics.Bragg.splitter φB)
          (PhyslibColdAtoms.Scattering.selectedPair (c a t) (c b t)))
      0 (Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
    2 * √2
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G ε i₀ c`
- `hab : a ≠ b`
- `ha : a ≠ i₀`
- `hb : b ≠ i₀`
- `he : ε a = ε b`
- `h0 : c a t ≠ 0`

### `PhyslibColdAtoms.Scattering.IsCollidingPair.bell_of_norm_eq`

The same for two atoms of masses `m₁`, `m₂` with relative momenta `ħκ i`: any two modes with
different relative momenta of the same length, so any two points of the halo, form a Bell state.

```lean
theorem PhyslibColdAtoms.Scattering.IsCollidingPair.bell_of_norm_eq.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {ħ G : ℝ} {i₀ : ι} {c : ι → ℝ → ℂ} {m₁ m₂ : ℝ}
  {κ : ι → PhyslibColdAtoms.Scattering.Space3}
  (h :
    PhyslibColdAtoms.Scattering.IsCollidingPair ħ G
      (fun i => ħ ^ 2 * ‖κ i‖ ^ 2 / (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)) i₀ c)
  {a b : ι} (ha : a ≠ i₀) (hb : b ≠ i₀) (hκ : κ a ≠ κ b) (hab : ‖κ a‖ = ‖κ b‖) {t : ℝ}
  (h0 : c a t ≠ 0) (φA φB : ℝ) :
  PhyslibColdAtoms.Scattering.selectedCorr (PhyslibQuantumMechanics.Bragg.splitter φA)
      (PhyslibQuantumMechanics.Bragg.splitter φB)
      (PhyslibColdAtoms.Scattering.selectedPair (c a t) (c b t)) =
    -Real.cos (φA + φB)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsCollidingPair ħ G (fun i => ħ ^ 2 * ‖κ i‖ ^ 2 / (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)) i₀ c`
- `ha : a ≠ i₀`
- `hb : b ≠ i₀`
- `hκ : κ a ≠ κ b`
- `hab : ‖κ a‖ = ‖κ b‖`
- `h0 : c a t ≠ 0`

## D. How entangled the whole halo is

### `PhyslibColdAtoms.Scattering.pairTable`

The state of the two atoms as a table: atom one in the momentum of mode `x`, atom two in the
partner of mode `y`. The total momentum is sharp, so only `x = y` occurs.

```lean
def PhyslibColdAtoms.Scattering.pairTable.{u_1} {ι : Type u_1} [DecidableEq ι] (c : ι → ℂ) (x y : ι) : ℂ
```

Definition:

```lean
def pairTable (c : ι → ℂ) (x y : ι) : ℂ := if x = y then c x else 0
```

### `PhyslibColdAtoms.Scattering.reducedState`

The state of atom one when atom two is ignored.

```lean
def PhyslibColdAtoms.Scattering.reducedState.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (c : ι → ℂ) (x x' : ι) : ℂ
```

Definition:

```lean
noncomputable def reducedState (c : ι → ℂ) (x x' : ι) : ℂ :=
  ∑ y, pairTable c x y * conj (pairTable c x' y)
```

### `PhyslibColdAtoms.Scattering.reducedState_eq`

**One atom alone is a mixture of its momenta**, without any coherence between them: its partner
carries the information where it went.

```lean
theorem PhyslibColdAtoms.Scattering.reducedState_eq.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (c : ι → ℂ) (x x' : ι) :
  PhyslibColdAtoms.Scattering.reducedState c x x' = if x = x' then ↑(‖c x‖ ^ 2) else 0
```

### `PhyslibColdAtoms.Scattering.purity`

The purity `tr ρ₁²` of atom one. It is `1` for a product state and smaller for an entangled
one.

```lean
def PhyslibColdAtoms.Scattering.purity.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (c : ι → ℂ) : ℝ
```

Definition:

```lean
noncomputable def purity (c : ι → ℂ) : ℝ := ∑ x, ∑ x', ‖reducedState c x x'‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.purity_eq`

`tr ρ₁² = ∑ |c_x|⁴`.

```lean
theorem PhyslibColdAtoms.Scattering.purity_eq.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (c : ι → ℂ) :
  PhyslibColdAtoms.Scattering.purity c = ∑ x, (‖c x‖ ^ 2) ^ 2
```

### `PhyslibColdAtoms.Scattering.purity_eq_inv_card`

**`n` directions with equal probability are `n`-fold entangled**: the purity of one atom is
`1/n`.

```lean
theorem PhyslibColdAtoms.Scattering.purity_eq_inv_card.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {c : ι → ℂ} {s : Finset ι} {w : ℝ} (hs : ∀ x ∈ s, ‖c x‖ ^ 2 = w) (hs' : ∀ x ∉ s, c x = 0)
  (h1 : ∑ x, ‖c x‖ ^ 2 = 1) : PhyslibColdAtoms.Scattering.purity c = 1 / ↑s.card
```

Hypotheses:

- `hs : ∀ x ∈ s, ‖c x‖ ^ 2 = w`
- `hs' : ∀ x ∉ s, c x = 0`
- `h1 : ∑ x, ‖c x‖ ^ 2 = 1`
