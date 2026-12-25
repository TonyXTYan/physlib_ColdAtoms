# The wave of a colliding pair before its pulses

Module `PhyslibColdAtoms.Scattering.DerivedCounts`, source [`PhyslibColdAtoms/Scattering/DerivedCounts.lean`](../../../PhyslibColdAtoms/Scattering/DerivedCounts.lean).

## Overview

Long after a collision the momenta of the pair are fixed and its four amplitudes only get phases. This file proves it for the wave of all total momenta together, and that the counts of
the model don't mind a small error of the wave.

## Key results

* `modelWave` : the four outcomes of the model for a wave.
* `abs_modelWave_sub_le` : **a small error of the wave makes a small error of the counts.**
* `flight_phase` : the free phases of two atoms are those of the centre of mass and of the relative motion.
* `nearSelected` : the four amplitudes near the selected momenta.
* `LongTail.IsFinal`, `LongTail.exists_isFinal` : the final momenta of the pair, as one function of the momenta of its two atoms.
* `LongTail.tendsto_waveGap` : **the whole wave settles to them**, in the mean square.

## Hypotheses

Those of `TwoGaussianBell`: the pair starts with a square-integrable wave that is continuous in the total momentum, and the potential has a hard core and a `1/r⁶` tail.

## A. The counts of the model for waves that change with time

### `PhyslibColdAtoms.Scattering.abs_countIn_sub_le`

Close packets have close counts.

```lean
theorem PhyslibColdAtoms.Scattering.abs_countIn_sub_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  (mD : MeasurableSet D) (f g : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  |PhyslibColdAtoms.Scattering.countIn D f - PhyslibColdAtoms.Scattering.countIn D g| ≤
    ‖f - g‖ * (‖f‖ + ‖g‖)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.ofReal_norm_sq_packet`

The norm of a packet as an integral of extended numbers.

```lean
theorem PhyslibColdAtoms.Scattering.ofReal_norm_sq_packet.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ (x : S), ‖↑↑f x‖ₑ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.modelWave`

The outcome `(i, j)` for the four amplitudes `ψ`, when the mirror pulses come at the time `t`.

```lean
def PhyslibColdAtoms.Scattering.modelWave (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (φ₁ φ₂ t : ℝ)
  (ψ :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℂ)
  (i j : Fin 2)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ℝ
```

Definition:

```lean
noncomputable def modelWave (φ₁ φ₂ t : ℝ) (ψ : Fin 2 × Fin 2 → Both Space3 Space3 → ℂ) (i j : Fin 2) (κ : Both Space3 Space3) : ℝ :=
  branchProb (A₁.branches t φ₁ κ.fst) (A₂.branches t φ₂ κ.snd) (fun n => ψ n κ) i j
```

### `PhyslibColdAtoms.Scattering.modelCount_eq`

```lean
theorem PhyslibColdAtoms.Scattering.modelCount_eq (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ t : ℝ)
  (f :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℂ)
  (i j : Fin 2) :
  PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ f t i j =
    PhyslibColdAtoms.Scattering.modelWave A₁ A₂ φ₁ φ₂ t
      (fun n κ => PhyslibColdAtoms.Scattering.pairAt A₁ A₂ f t κ n) i j
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.branches_complete`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.branches_complete
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (t φ : ℝ) (κ : PhyslibColdAtoms.Scattering.Space3) :
  (A.branches t φ κ).Complete
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.continuous_detuning`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.continuous_detuning
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) : Continuous A.detuning
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.tame_branches`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.tame_branches (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (t φ : ℝ) (k : Fin 3) (i j : Fin 2) :
  PhyslibColdAtoms.Scattering.Tame fun κ => A.branches t φ κ k i j
```

### `PhyslibColdAtoms.Scattering.placeWave`

The amplitude of the outcome `(i, j)` for the places `k` and `l`.

```lean
def PhyslibColdAtoms.Scattering.placeWave (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (φ₁ φ₂ t : ℝ)
  (ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i j : Fin 2) (k l : Fin 3) :
  ↥(PhyslibColdAtoms.Scattering.Packet
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
```

Definition:

```lean
noncomputable def placeWave (φ₁ φ₂ t : ℝ) (ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (i j : Fin 2) (k l : Fin 3) : Packet (Both Space3 Space3) :=
  ∑ n, mult (fun κ => A₁.branches t φ₁ κ.fst k i n.1 * A₂.branches t φ₂ κ.snd l j n.2) (ψ n)
```

### `PhyslibColdAtoms.Scattering.tame_place`

```lean
theorem PhyslibColdAtoms.Scattering.tame_place (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ t : ℝ) (i j : Fin 2) (k l : Fin 3) (n : Fin 2 × Fin 2) :
  PhyslibColdAtoms.Scattering.Tame fun κ =>
    A₁.branches t φ₁ (WithLp.fst κ) k i n.1 * A₂.branches t φ₂ (WithLp.snd κ) l j n.2
```

### `PhyslibColdAtoms.Scattering.norm_placeWave_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_placeWave_le (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ t : ℝ)
  (ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i j : Fin 2) (k l : Fin 3) :
  ‖PhyslibColdAtoms.Scattering.placeWave A₁ A₂ φ₁ φ₂ t ψ i j k l‖ ≤ 4 * ‖ψ‖
```

### `PhyslibColdAtoms.Scattering.placeWave_sub`

```lean
theorem PhyslibColdAtoms.Scattering.placeWave_sub (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ t : ℝ)
  (ψ ψ' :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i j : Fin 2) (k l : Fin 3) :
  PhyslibColdAtoms.Scattering.placeWave A₁ A₂ φ₁ φ₂ t ψ i j k l -
      PhyslibColdAtoms.Scattering.placeWave A₁ A₂ φ₁ φ₂ t ψ' i j k l =
    PhyslibColdAtoms.Scattering.placeWave A₁ A₂ φ₁ φ₂ t (ψ - ψ') i j k l
```

### `PhyslibColdAtoms.Scattering.modelWave_ae`

```lean
theorem PhyslibColdAtoms.Scattering.modelWave_ae (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ t : ℝ)
  (ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i j : Fin 2) :
  ∀ᵐ (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3),
    PhyslibColdAtoms.Scattering.modelWave A₁ A₂ φ₁ φ₂ t (fun n => ↑↑(ψ n)) i j κ =
      ∑ k, ∑ l, ‖↑↑(PhyslibColdAtoms.Scattering.placeWave A₁ A₂ φ₁ φ₂ t ψ i j k l) κ‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.integrable_modelWave`

The counts of the model are finite.

```lean
theorem PhyslibColdAtoms.Scattering.integrable_modelWave (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ t : ℝ)
  (ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i j : Fin 2) :
  MeasureTheory.Integrable
    (PhyslibColdAtoms.Scattering.modelWave A₁ A₂ φ₁ φ₂ t (fun n => ↑↑(ψ n)) i j)
    MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.integral_modelWave`

```lean
theorem PhyslibColdAtoms.Scattering.integral_modelWave (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ t : ℝ)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i j : Fin 2) :
  ∫ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3) in
      D, PhyslibColdAtoms.Scattering.modelWave A₁ A₂ φ₁ φ₂ t (fun n => ↑↑(ψ n)) i j κ =
    ∑ k,
      ∑ l,
        PhyslibColdAtoms.Scattering.countIn D
          (PhyslibColdAtoms.Scattering.placeWave A₁ A₂ φ₁ φ₂ t ψ i j k l)
```

### `PhyslibColdAtoms.Scattering.abs_modelWave_sub_le`

**The counts of the model don't mind a small error of the wave.**

```lean
theorem PhyslibColdAtoms.Scattering.abs_modelWave_sub_le (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ t : ℝ)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  (ψ ψ' :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i j : Fin 2) :
  |(∫ (κ :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3) in
          D, PhyslibColdAtoms.Scattering.modelWave A₁ A₂ φ₁ φ₂ t (fun n => ↑↑(ψ n)) i j κ) -
        ∫ (κ :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3) in
          D, PhyslibColdAtoms.Scattering.modelWave A₁ A₂ φ₁ φ₂ t (fun n => ↑↑(ψ' n)) i j κ| ≤
    144 * (‖ψ - ψ'‖ * (‖ψ‖ + ‖ψ'‖))
```

Hypotheses:

- `mD : MeasurableSet D`

## B. The waves of the two atoms long after the collision

### `PhyslibColdAtoms.Scattering.flight_phase`

The energies of the two atoms are those of the centre of mass and of the relative motion.

```lean
theorem PhyslibColdAtoms.Scattering.flight_phase (M : PhyslibColdAtoms.Scattering.TwoMasses) (t : ℝ)
  (k₁ k₂ : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibQuantumMechanics.Bragg.ph (-(t * (M.ħ / (2 * M.m₁) * ‖k₁‖ ^ 2))) *
      PhyslibQuantumMechanics.Bragg.ph (-(t * (M.ħ / (2 * M.m₂) * ‖k₂‖ ^ 2))) =
    PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.total)) t ‖k₁ + k₂‖ *
      PhyslibColdAtoms.Scattering.energyPhase M.c t ‖M.μ₂ • k₁ - M.μ₁ • k₂‖
```

### `PhyslibColdAtoms.Scattering.nearSelected`

The four waves of a pair near the selected momenta `±p`, `±p'`, as functions of the momenta `κ` in `D` up to these.

```lean
def PhyslibColdAtoms.Scattering.nearSelected (p p' : PhyslibColdAtoms.Scattering.Space3)
  (D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3))
  (Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (n : Fin 2 × Fin 2)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ℂ
```

Definition:

```lean
noncomputable def nearSelected (p p' : Space3) (D : Set (Space3 × Space3)) (Φ : Space3 → Space3 → ℂ) (n : Fin 2 × Fin 2) (κ : Both Space3 Space3) : ℂ :=
  open Classical in if (κ.fst, κ.snd) ∈ D then Φ (site p p' n.1 + κ.fst) (-site p p' n.2 + κ.snd) else 0
```

### `PhyslibColdAtoms.Scattering.lintegral_both`

The momenta of two atoms, each up to a fixed one.

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_both (a b : PhyslibColdAtoms.Scattering.Space3)
  {g : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3 → ENNReal}
  (mg : Measurable g) :
  ∫⁻ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3),
      g (a + WithLp.fst κ, b + WithLp.snd κ) =
    ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3), g y
```

Hypotheses:

- `mg : Measurable g`

### `PhyslibColdAtoms.Scattering.lintegral_near_le`

Its integral is at most the one over all momenta.

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_near_le (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (p p' : PhyslibColdAtoms.Scattering.Space3)
  (D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3))
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (mG : Measurable (Function.uncurry G)) (n : Fin 2 × Fin 2) :
  ∫⁻ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3),
      ‖PhyslibColdAtoms.Scattering.nearSelected p p' D G n κ‖ₑ ^ 2 ≤
    ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
      ‖G (M.split y).1 (M.split y).2‖ₑ ^ 2
```

Hypotheses:

- `mG : Measurable (Function.uncurry G)`

### `PhyslibColdAtoms.Scattering.measurable_near`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_near (p p' : PhyslibColdAtoms.Scattering.Space3)
  {D : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (mG : Measurable (Function.uncurry G)) (n : Fin 2 × Fin 2) :
  Measurable (PhyslibColdAtoms.Scattering.nearSelected p p' D G n)
```

Hypotheses:

- `mD : MeasurableSet D`
- `mG : Measurable (Function.uncurry G)`

### `PhyslibColdAtoms.Scattering.LongTail.IsFinal`

The momenta of a pair long after the collision, as one function of the momenta of its two atoms.

```lean
structure PhyslibColdAtoms.Scattering.LongTail.IsFinal {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ}
  (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable)
  (G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ) : Prop
```

Definition:

```lean
structure IsFinal (F : Space3 → SquareIntegrable) (G : Space3 → Space3 → ℂ) : Prop where
  measurable : Measurable (Function.uncurry G)
  ae : ∀ P, ∀ᵐ K : Space3, G (M.μ₁ • P + K) (M.μ₂ • P - K) = scatteringOperator hR hD (F P) K
```

### `PhyslibColdAtoms.Scattering.LongTail.exists_isFinal`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_isFinal {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) : ∃ G, PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`

### `PhyslibColdAtoms.Scattering.LongTail.waveGap`

How far the wave is from its final momenta with the free phases.

```lean
def PhyslibColdAtoms.Scattering.LongTail.waveGap (M : PhyslibColdAtoms.Scattering.TwoMasses) (t : ℝ)
  (Φ G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (k₁ k₂ : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def waveGap (t : ℝ) (Φ G : Space3 → Space3 → ℂ) (k₁ k₂ : Space3) : ℂ :=
  Φ k₁ k₂ - ph (-(t * (M.ħ / (2 * M.m₁) * ‖k₁‖ ^ 2))) * ph (-(t * (M.ħ / (2 * M.m₂) * ‖k₂‖ ^ 2))) * G k₁ k₂
```

### `PhyslibColdAtoms.Scattering.LongTail.lintegral_waveGap`

Its size, one total momentum after the other.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.lintegral_waveGap {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {t : ℝ}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    PhyslibColdAtoms.Scattering.IsWaveOfPair M t
      (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ) :
  ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
      ‖PhyslibColdAtoms.Scattering.LongTail.waveGap M t Φ G (M.split y).1 (M.split y).2‖ₑ ^ 2 =
    ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3),
      ENNReal.ofReal
        (‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P) -
              (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)‖ ^
          2)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hΦ : PhyslibColdAtoms.Scattering.IsWaveOfPair M t (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_waveGap`

**The whole wave settles**, all total momenta together.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_waveGap {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {Φ : ℕ → PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    ∀ (n : ℕ),
      PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n)
        (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)) :
  Filter.Tendsto
    (fun n =>
      ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
        ‖PhyslibColdAtoms.Scattering.LongTail.waveGap M (t n) (Φ n) G (M.split y).1
              (M.split y).2‖ₑ ^
          2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
