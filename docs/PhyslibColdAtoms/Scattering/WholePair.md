# The whole pair at the start of the pulses

Module `PhyslibColdAtoms.Scattering.WholePair`, source [`PhyslibColdAtoms/Scattering/WholePair.lean`](../../../PhyslibColdAtoms/Scattering/WholePair.lean).

## Overview

A pulse sees a pair as amplitudes on the states `p`, `p'` of the first atom and `-p`, `-p'` of the second, with an offset for each atom. A colliding pair has all momenta. Here each momentum is written with the state that is nearer. So the
start of the pulses holds the whole pair, the selected atoms and all others, with nothing left out and nothing counted twice.

The momenta after the collision then give the two numbers that the accidental coincidences need: how large the whole pair is, and how often two atoms of different pairs fit together.

## Key results

* `cell` : the offsets with which each momentum of a pair is written once.
* `LongTail.whole_settles` : **the whole pair settles to fixed momenta, up to phases**, with its selected part and its rest.
* `LongTail.wholeFinal_size` : the whole pair is as large as before the collision.
* `LongTail.wholeFinal_accidental` : **the accidental coincidences from the density of the momenta** of each atom alone.

## A. Each momentum once

### `PhyslibColdAtoms.Scattering.nearer`

The offsets for which the momentum is nearer to its own state than to the other one. `c` is the offset at the middle of the selection.

```lean
def PhyslibColdAtoms.Scattering.nearer (c p p' : PhyslibColdAtoms.Scattering.Space3) :
  Fin 2 → Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def nearer (c p p' : Space3) : Fin 2 → Set Space3 := ![{κ | ‖κ - c‖ < ‖κ - c + (p - p')‖}, {κ | ‖κ - c‖ ≤ ‖κ - c + (p' - p)‖}]
```

### `PhyslibColdAtoms.Scattering.measurableSet_nearer`

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_nearer (c p p' : PhyslibColdAtoms.Scattering.Space3)
  (i : Fin 2) : MeasurableSet (PhyslibColdAtoms.Scattering.nearer c p p' i)
```

### `PhyslibColdAtoms.Scattering.exists_nearer`

Every momentum has a state.

```lean
theorem PhyslibColdAtoms.Scattering.exists_nearer (c p p' q : PhyslibColdAtoms.Scattering.Space3) :
  ∃ i, q - PhyslibColdAtoms.Scattering.site p p' i ∈ PhyslibColdAtoms.Scattering.nearer c p p' i
```

### `PhyslibColdAtoms.Scattering.mem_nearer`

Offsets near the middle of the selection belong to both states.

```lean
theorem PhyslibColdAtoms.Scattering.mem_nearer {c p p' κ : PhyslibColdAtoms.Scattering.Space3} {r : ℝ}
  (hκ : ‖κ - c‖ ≤ r) (h : 2 * r < ‖p' - p‖) (i : Fin 2) :
  κ ∈ PhyslibColdAtoms.Scattering.nearer c p p' i
```

Hypotheses:

- `hκ : ‖κ - c‖ ≤ r`
- `h : 2 * r < ‖p' - p‖`

### `PhyslibColdAtoms.Scattering.cell`

**The offsets of the two atoms with which every pair of momenta is written once.**

```lean
def PhyslibColdAtoms.Scattering.cell (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) (i : Fin 2 × Fin 2) :
  Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)
```

Definition:

```lean
noncomputable def cell (M : TwoMasses) (P₀ p p' : Space3) (i : Fin 2 × Fin 2) : Set (Space3 × Space3) := nearer (M.μ₁ • P₀) p p' i.1 ×ˢ nearer (M.μ₂ • P₀) (-p) (-p') i.2
```

### `PhyslibColdAtoms.Scattering.measurableSet_cell`

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_cell (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) (i : Fin 2 × Fin 2) :
  MeasurableSet (PhyslibColdAtoms.Scattering.cell M P₀ p p' i)
```

### `PhyslibColdAtoms.Scattering.closed_selected_subset`

The offsets of each atom alone in the closed selection.

```lean
theorem PhyslibColdAtoms.Scattering.closed_selected_subset (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (w η : ℝ) :
  M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η) ⊆
    Metric.closedBall (M.μ₁ • P₀) (M.μ₁ * w + η) ×ˢ Metric.closedBall (M.μ₂ • P₀) (M.μ₂ * w + η)
```

### `PhyslibColdAtoms.Scattering.selected_subset_cell`

The closed selection is in every cell.

```lean
theorem PhyslibColdAtoms.Scattering.selected_subset_cell (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {P₀ p p' : PhyslibColdAtoms.Scattering.Space3} {w η : ℝ} (hw : 0 < w)
  (hη : 2 * (w + η) ≤ ‖p' - p‖) (i : Fin 2 × Fin 2) :
  M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η) ⊆
    PhyslibColdAtoms.Scattering.cell M P₀ p p' i
```

Hypotheses:

- `hw : 0 < w`
- `hη : 2 * (w + η) ≤ ‖p' - p‖`

### `PhyslibColdAtoms.Scattering.volume_selected`

The closed selection is hardly larger than the open one.

```lean
theorem PhyslibColdAtoms.Scattering.volume_selected (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (w η : ℝ) :
  MeasureTheory.volume (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)) =
    MeasureTheory.volume (Metric.closedBall P₀ w) * MeasureTheory.volume (Metric.closedBall 0 η)
```

### `PhyslibColdAtoms.Scattering.ae_selected`

```lean
theorem PhyslibColdAtoms.Scattering.ae_selected (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) {w η : ℝ} :
  ∀ᵐ (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3),
    κ ∈
        PhyslibColdAtoms.Scattering.bothIn
          (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)) →
      κ ∈ PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))
```

### `PhyslibColdAtoms.Scattering.LongTail.wholeFinal`

**The whole pair long after the collision**, as amplitudes on the four states.

```lean
def PhyslibColdAtoms.Scattering.LongTail.wholeFinal {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ}
  (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) (i : Fin 2 × Fin 2) :
  ↥(PhyslibColdAtoms.Scattering.Packet
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
```

Definition:

```lean
noncomputable def wholeFinal (P₀ p p' : Space3) (i : Fin 2 × Fin 2) : Packet (Both Space3 Space3) := (memLp_near_final hR hD M hF2 hG p p' (measurableSet_cell M P₀ p p' i) i).toLp _
```

### `PhyslibColdAtoms.Scattering.LongTail.whole_settles`

**The whole pair settles to fixed momenta, up to phases.** `χ` is the start of the pulses: the whole wave of the pair, with every momentum written once. It has a selected part `ψ`, which comes from the wave as before, and a rest,
which settles outside the closed selection.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.whole_settles {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {ρ₁ ρ₂ : Type} [Fintype ρ₁]
  [Fintype ρ₂] (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) (T₁ T₂ : ℝ) {w η : ℝ} (hw : 0 < w)
  (hη2 : 2 * (w + η) ≤ ‖p' - p‖)
  (mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    f = fun i =>
      MeasureTheory.MemLp.toLp
        (PhyslibColdAtoms.Scattering.nearSelected p p'
          (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) G i)
        ⋯)
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {Φ : ℕ → PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    ∀ (n : ℕ),
      PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n)
        (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n))
  {χ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (start :
    ∀ (m : ℕ) (i : Fin 2 × Fin 2),
      ↑↑(χ m i) =ᵐ[MeasureTheory.volume] fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
            (t m *
              (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
          PhyslibColdAtoms.Scattering.nearSelected p p'
            (PhyslibColdAtoms.Scattering.cell M P₀ p p' i) (Φ m) i κ) :
  ∃ ψ rest Q,
    (∀ (m : ℕ),
        PhyslibColdAtoms.Scattering.extend (χ m) =
          PhyslibColdAtoms.Scattering.extend (ψ m) + rest m) ∧
      (∀ (m : ℕ) (i : Fin 2 × Fin 2),
          ↑↑(ψ m i) =ᵐ[MeasureTheory.volume] fun κ =>
            PhyslibQuantumMechanics.Bragg.ph
                (t m *
                  (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 +
                    ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
              PhyslibColdAtoms.Scattering.nearSelected p p'
                (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) ∧
        PhyslibColdAtoms.Scattering.Settles rest Q
            (PhyslibColdAtoms.Scattering.bothIn
              (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η))) ∧
          PhyslibColdAtoms.Scattering.extend f + Q =
            PhyslibColdAtoms.Scattering.extend
              (PhyslibColdAtoms.Scattering.LongTail.wholeFinal hR hD M hF2 hG P₀ p p')
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hw : 0 < w`
- `hη2 : 2 * (w + η) ≤ ‖p' - p‖`
- `mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))`
- `hf : f = fun i => MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) G i) ⋯`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
- `start : ∀ (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(χ m i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (PhyslibColdAtoms.Scattering.cell M P₀ p p' i) (Φ m) i κ`

## C. How much there is

### `PhyslibColdAtoms.Scattering.LongTail.ofReal_integral_le`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.ofReal_integral_le.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {g : X → ℝ} (h0 : ∀ (x : X), 0 ≤ g x) :
  ENNReal.ofReal (∫ (x : X), g x ∂μ) ≤ ∫⁻ (x : X), ENNReal.ofReal (g x) ∂μ
```

Hypotheses:

- `h0 : ∀ (x : X), 0 ≤ g x`

### `PhyslibColdAtoms.Scattering.LongTail.sizeOf₂_sq_ofReal`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.sizeOf₂_sq_ofReal.{u_1} {ι : Type u_1} [Fintype ι]
  (x :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ENNReal.ofReal (PhyslibColdAtoms.Scattering.sizeOf₂ x ^ 2) =
    ∑ j,
      ∫⁻ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        ‖↑↑(x j) κ‖ₑ ^ 2
```

### `PhyslibColdAtoms.Scattering.LongTail.sum_extend`

A sum over all rungs of amplitudes on the four states.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.sum_extend {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  (W :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {c :
    ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)) →
      ENNReal}
  (h0 : c 0 = 0) : ∑ j, c (PhyslibColdAtoms.Scattering.extend W j) = ∑ i, c (W i)
```

Hypotheses:

- `h0 : c 0 = 0`

### `PhyslibColdAtoms.Scattering.LongTail.wholeFinal_size`

**The whole pair is as large as before the collision**: no momentum is left out.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.wholeFinal_size {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {ρ₁ ρ₂ : Type} [Fintype ρ₁]
  [Fintype ρ₂] (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (P : PhyslibColdAtoms.Scattering.Space3), ‖F P‖ ^ 2 ≤
    PhyslibColdAtoms.Scattering.sizeOf₂
        (PhyslibColdAtoms.Scattering.extend
          (PhyslibColdAtoms.Scattering.LongTail.wholeFinal hR hD M hF2 hG P₀ p p')) ^
      2
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`

### `PhyslibColdAtoms.Scattering.LongTail.selected_size`

**The selected part** holds at least the pairs in the two states of the Bell pair.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.selected_size {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) {w η : ℝ}
  (mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    f = fun i =>
      MeasureTheory.MemLp.toLp
        (PhyslibColdAtoms.Scattering.nearSelected p p'
          (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) G i)
        ⋯) :
  ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w,
      PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η)
        ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))`
- `hf : f = fun i => MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) G i) ⋯`

## D. How often two atoms of different pairs fit together

### `PhyslibColdAtoms.Scattering.LongTail.offsets₁_le`

**The offsets of the first atom, from the density of its momentum.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.offsets₁_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  {b : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3 → ENNReal}
  (mb : Measurable b)
  (hb :
    ∀ (P : PhyslibColdAtoms.Scattering.Space3),
      ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3),
        ‖↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) K‖ₑ ≤ b (P, K))
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  {A : Set PhyslibColdAtoms.Scattering.Space3} (mA : MeasurableSet A) {D₁ : ENNReal}
  (h :
    ∀ (a : Fin 2),
      ∀ κ ∈ A,
        ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3),
            b (P, PhyslibColdAtoms.Scattering.site p p' a + κ - M.μ₁ • P) ^ 2 ≤
          D₁) :
  (PhyslibColdAtoms.Scattering.offsets₁
        (PhyslibColdAtoms.Scattering.extend
          (PhyslibColdAtoms.Scattering.LongTail.wholeFinal hR hD M hF2 hG P₀ p p')))
      A ≤
    4 * D₁ * MeasureTheory.volume A
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `mb : Measurable b`
- `hb : ∀ (P : PhyslibColdAtoms.Scattering.Space3), ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3), ‖↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) K‖ₑ ≤ b (P, K)`
- `mA : MeasurableSet A`
- `h : ∀ (a : Fin 2), ∀ κ ∈ A, ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), b (P, PhyslibColdAtoms.Scattering.site p p' a + κ - M.μ₁ • P) ^ 2 ≤ D₁`

### `PhyslibColdAtoms.Scattering.LongTail.offsets₂_le`

**The offsets of the second atom, from the density of its momentum.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.offsets₂_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  {b : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3 → ENNReal}
  (mb : Measurable b)
  (hb :
    ∀ (P : PhyslibColdAtoms.Scattering.Space3),
      ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3),
        ‖↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) K‖ₑ ≤ b (P, K))
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  {A : Set PhyslibColdAtoms.Scattering.Space3} (mA : MeasurableSet A) {D₂ : ENNReal}
  (h :
    ∀ (a : Fin 2),
      ∀ κ ∈ A,
        ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3),
            b (P, PhyslibColdAtoms.Scattering.site p p' a - κ + M.μ₂ • P) ^ 2 ≤
          D₂) :
  (PhyslibColdAtoms.Scattering.offsets₂
        (PhyslibColdAtoms.Scattering.extend
          (PhyslibColdAtoms.Scattering.LongTail.wholeFinal hR hD M hF2 hG P₀ p p')))
      A ≤
    4 * D₂ * MeasureTheory.volume A
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `mb : Measurable b`
- `hb : ∀ (P : PhyslibColdAtoms.Scattering.Space3), ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3), ‖↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) K‖ₑ ≤ b (P, K)`
- `mA : MeasurableSet A`
- `h : ∀ (a : Fin 2), ∀ κ ∈ A, ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), b (P, PhyslibColdAtoms.Scattering.site p p' a - κ + M.μ₂ • P) ^ 2 ≤ D₂`

### `PhyslibColdAtoms.Scattering.LongTail.wholeFinal_accidental`

**The accidental coincidences from the density of the momenta.** `D₁` and `D₂` bound how dense the momenta of each atom alone are near the selected ones. The chance that two atoms of different pairs fit together is at most
16 times their product with the volume of the selection.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.wholeFinal_accidental
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  {b : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3 → ENNReal}
  (mb : Measurable b)
  (hb :
    ∀ (P : PhyslibColdAtoms.Scattering.Space3),
      ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3),
        ‖↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) K‖ₑ ≤ b (P, K))
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  {K₁ K₂ : Set PhyslibColdAtoms.Scattering.Space3} (mK₁ : MeasurableSet K₁) (mK₂ : MeasurableSet K₂)
  {k : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mk : MeasurableSet k) (sub : k ⊆ K₁ ×ˢ K₂) {D₁ D₂ : ENNReal}
  (h₁ :
    ∀ (a : Fin 2),
      ∀ κ ∈ K₁,
        ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3),
            b (P, PhyslibColdAtoms.Scattering.site p p' a + κ - M.μ₁ • P) ^ 2 ≤
          D₁)
  (h₂ :
    ∀ (a : Fin 2),
      ∀ κ ∈ K₂,
        ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3),
            b (P, PhyslibColdAtoms.Scattering.site p p' a - κ + M.μ₂ • P) ^ 2 ≤
          D₂) :
  ENNReal.ofReal
      (PhyslibColdAtoms.Scattering.accidental
        (PhyslibColdAtoms.Scattering.extend
          (PhyslibColdAtoms.Scattering.LongTail.wholeFinal hR hD M hF2 hG P₀ p p'))
        k) ≤
    16 * D₁ * D₂ * MeasureTheory.volume k
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `mb : Measurable b`
- `hb : ∀ (P : PhyslibColdAtoms.Scattering.Space3), ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3), ‖↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) K‖ₑ ≤ b (P, K)`
- `mK₁ : MeasurableSet K₁`
- `mK₂ : MeasurableSet K₂`
- `mk : MeasurableSet k`
- `sub : k ⊆ K₁ ×ˢ K₂`
- `h₁ : ∀ (a : Fin 2), ∀ κ ∈ K₁, ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), b (P, PhyslibColdAtoms.Scattering.site p p' a + κ - M.μ₁ • P) ^ 2 ≤ D₁`
- `h₂ : ∀ (a : Fin 2), ∀ κ ∈ K₂, ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), b (P, PhyslibColdAtoms.Scattering.site p p' a - κ + M.μ₂ • P) ^ 2 ≤ D₂`
