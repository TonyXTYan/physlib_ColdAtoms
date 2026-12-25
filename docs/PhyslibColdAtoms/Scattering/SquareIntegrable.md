# Packets come close to every square-integrable amplitude

Module `PhyslibColdAtoms.Scattering.SquareIntegrable`, source [`PhyslibColdAtoms/Scattering/SquareIntegrable.lean`](../../../PhyslibColdAtoms/Scattering/SquareIntegrable.lean).

## Overview

The packets of `PacketParts` have continuous amplitudes on a range of wave numbers away from zero. A Gaussian is
not one of them. But cut down to the wave numbers from `1/(n+1)` to `n+2` it is, and the cut amplitudes approach
the whole one in the mean square. So a linear map of packets that multiplies the norm by a constant continues to
all square-integrable amplitudes.

## Key results

* `SquareIntegrable` : the square-integrable functions of a wave vector, or of a place.
* `tendsto_cutPacket` : the cut amplitudes come as close as you like.
* `dense_packets` : **packets come as close as you like to every square-integrable function**.
* `IsPacketMap`, `IsPacketMap.extend`, `IsPacketMap.norm_extend` : from packets to all of them.
* `tendsto_zero_of_packets` : a limit that holds for packets holds for all of them.

### `PhyslibColdAtoms.Scattering.SquareIntegrable`

The square-integrable functions of a wave vector, or of a place.

```lean
abbrev PhyslibColdAtoms.Scattering.SquareIntegrable : Type
```

Definition:

```lean
abbrev SquareIntegrable : Type := Lp ℂ 2 (volume : Measure Space3)
```

### `PhyslibColdAtoms.Scattering.norm_toLp_sq`

```lean
theorem PhyslibColdAtoms.Scattering.norm_toLp_sq {f : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : MeasureTheory.MemLp f 2 MeasureTheory.volume) :
  ‖MeasureTheory.MemLp.toLp f hf‖ ^ 2 = ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖f x‖ ^ 2
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.norm_sq_eq_integral`

```lean
theorem PhyslibColdAtoms.Scattering.norm_sq_eq_integral (f : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  ‖f‖ ^ 2 = ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖↑↑f x‖ ^ 2
```

## A. Cutting an amplitude down to a range of wave numbers

### `PhyslibColdAtoms.Scattering.cutRange`

One for wave numbers from `2/(n+1)` to `n+1`, zero below `1/(n+1)` and beyond `n+2`, and continuous.

```lean
def PhyslibColdAtoms.Scattering.cutRange (n : ℕ) (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def cutRange (n : ℕ) (k : ℝ) : ℝ := max 0 (min 1 (min ((n + 1) * k - 1) (n + 2 - k)))
```

### `PhyslibColdAtoms.Scattering.continuous_cutRange`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_cutRange (n : ℕ) :
  Continuous (PhyslibColdAtoms.Scattering.cutRange n)
```

### `PhyslibColdAtoms.Scattering.cutRange_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.cutRange_nonneg (n : ℕ) (k : ℝ) :
  0 ≤ PhyslibColdAtoms.Scattering.cutRange n k
```

### `PhyslibColdAtoms.Scattering.cutRange_le_one`

```lean
theorem PhyslibColdAtoms.Scattering.cutRange_le_one (n : ℕ) (k : ℝ) :
  PhyslibColdAtoms.Scattering.cutRange n k ≤ 1
```

### `PhyslibColdAtoms.Scattering.cutRange_eq_zero`

```lean
theorem PhyslibColdAtoms.Scattering.cutRange_eq_zero {n : ℕ} {k : ℝ}
  (hk : k ∉ Set.Icc (1 / (↑n + 1)) (↑n + 2)) : PhyslibColdAtoms.Scattering.cutRange n k = 0
```

Hypotheses:

- `hk : k ∉ Set.Icc (1 / (↑n + 1)) (↑n + 2)`

### `PhyslibColdAtoms.Scattering.tendsto_cutRange`

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_cutRange {k : ℝ} (hk : 0 < k) :
  Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.cutRange n k) Filter.atTop (nhds 1)
```

Hypotheses:

- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.cutPacket`

An amplitude cut down to a range of wave numbers.

```lean
def PhyslibColdAtoms.Scattering.cutPacket (n : ℕ) (θ : PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (K : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def cutPacket (n : ℕ) (θ : Space3 → ℂ) (K : Space3) : ℂ := cutRange n ‖K‖ * θ K
```

### `PhyslibColdAtoms.Scattering.isPacket_cutPacket`

```lean
theorem PhyslibColdAtoms.Scattering.isPacket_cutPacket (n : ℕ) {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hθ : Continuous θ) :
  PhyslibColdAtoms.Scattering.IsPacket (1 / (↑n + 1)) (↑n + 2)
    (PhyslibColdAtoms.Scattering.cutPacket n θ)
```

Hypotheses:

- `hθ : Continuous θ`

### `PhyslibColdAtoms.Scattering.IsPacket.memLp`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.memLp {k₁ k₂ : ℝ} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) : MeasureTheory.MemLp φ 2 MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.tendsto_cutPacket`

**The cut amplitudes come as close as you like**, in the mean square.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_cutPacket {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hθ : Continuous θ) (h2 : MeasureTheory.MemLp θ 2 MeasureTheory.volume) :
  Filter.Tendsto (fun n => MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.cutPacket n θ) ⋯)
    Filter.atTop (nhds (MeasureTheory.MemLp.toLp θ h2))
```

Hypotheses:

- `hθ : Continuous θ`
- `h2 : MeasureTheory.MemLp θ 2 MeasureTheory.volume`

## B. The packets among all square-integrable functions

### `PhyslibColdAtoms.Scattering.packets`

**The packets**: continuous amplitudes that are zero except for wave numbers from some `k₁ > 0` to some `k₂`.

```lean
def PhyslibColdAtoms.Scattering.packets : Submodule ℂ PhyslibColdAtoms.Scattering.SquareIntegrable
```

Definition:

```lean
noncomputable def packets : Submodule ℂ SquareIntegrable where
  carrier := {f | ∃ φ k₁ k₂, IsPacket k₁ k₂ φ ∧ f =ᵐ[volume] φ}
  zero_mem' := ⟨fun _ => 0, 1, 1, ⟨one_pos, le_rfl, continuous_const, fun _ _ => rfl⟩, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro f g ⟨φ, k₁, k₂, h, e⟩ ⟨χ, p₁, p₂, h', e'⟩
    refine ⟨fun K => φ K + χ K, min k₁ p₁, max k₂ p₂, ?_, ?_⟩
    · have a := h.mono (lt_min h.pos h'.pos) (min_le_left _ p₁) (le_max_left _ p₂)
      have b := h'.mono (lt_min h.pos h'.pos) (min_le_right k₁ _) (le_max_right k₂ _)
      exact ⟨a.pos, a.le, a.continuous.add b.continuous, fun K hK => by rw [a.range K hK, b.range K hK, add_zero]⟩
    · filter_upwards [Lp.coeFn_add f g, e, e'] with K h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
  smul_mem' := by
    rintro a f ⟨φ, k₁, k₂, h, e⟩
    refine ⟨fun K => a * φ K, k₁, k₂, ⟨h.pos, h.le, continuous_const.mul h.continuous, fun K hK => by
      rw [h.range K hK, mul_zero]⟩, ?_⟩
    filter_upwards [Lp.coeFn_smul a f, e] with K h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
```

### `PhyslibColdAtoms.Scattering.IsPacket.toLp_mem`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.toLp_mem {k₁ k₂ : ℝ}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  MeasureTheory.MemLp.toLp φ ⋯ ∈ PhyslibColdAtoms.Scattering.packets
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.dense_packets`

**Packets come as close as you like to every square-integrable function.**

```lean
theorem PhyslibColdAtoms.Scattering.dense_packets : Dense ↑PhyslibColdAtoms.Scattering.packets
```

## C. From packets to all square-integrable functions

### `PhyslibColdAtoms.Scattering.IsPacketMap`

A linear map of packets that multiplies the mean square by `A²`.

```lean
structure PhyslibColdAtoms.Scattering.IsPacketMap (A : ℝ)
  (T : (PhyslibColdAtoms.Scattering.Space3 → ℂ) → PhyslibColdAtoms.Scattering.Space3 → ℂ) : Prop
```

Definition:

```lean
structure IsPacketMap (A : ℝ) (T : (Space3 → ℂ) → Space3 → ℂ) : Prop where
  nonneg : 0 ≤ A
  memLp : ∀ {k₁ k₂ φ}, IsPacket k₁ k₂ φ → MemLp (T φ) 2
  add : ∀ {k₁ k₂ φ χ}, IsPacket k₁ k₂ φ → IsPacket k₁ k₂ χ → ∀ x, T (fun K => φ K + χ K) x = T φ x + T χ x
  smul : ∀ {k₁ k₂ φ}, IsPacket k₁ k₂ φ → ∀ (a : ℂ) x, T (fun K => a * φ K) x = a * T φ x
  sq : ∀ {k₁ k₂ φ}, IsPacket k₁ k₂ φ → ∫ x, ‖T φ x‖ ^ 2 = A ^ 2 * ∫ K, ‖φ K‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.IsPacketMap.extend`

**The map on all square-integrable functions** that continues a map of packets.

```lean
def PhyslibColdAtoms.Scattering.IsPacketMap.extend {A : ℝ}
  {T : (PhyslibColdAtoms.Scattering.Space3 → ℂ) → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hT : PhyslibColdAtoms.Scattering.IsPacketMap A T) :
  PhyslibColdAtoms.Scattering.SquareIntegrable →L[ℂ] PhyslibColdAtoms.Scattering.SquareIntegrable
```

Definition:

```lean
noncomputable def IsPacketMap.extend (hT : IsPacketMap A T) : SquareIntegrable →L[ℂ] SquareIntegrable :=
  (onPackets hT).extendOfNorm packets.subtype
```

### `PhyslibColdAtoms.Scattering.IsPacketMap.extend_toLp`

On a packet it is the map given.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacketMap.extend_toLp {A : ℝ}
  {T : (PhyslibColdAtoms.Scattering.Space3 → ℂ) → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hT : PhyslibColdAtoms.Scattering.IsPacketMap A T) {k₁ k₂ : ℝ}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  hT.extend (MeasureTheory.MemLp.toLp φ ⋯) = MeasureTheory.MemLp.toLp (T φ) ⋯
```

Hypotheses:

- `hT : PhyslibColdAtoms.Scattering.IsPacketMap A T`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.packets_induction`

What holds for every packet and for limits holds for every square-integrable function.

```lean
theorem PhyslibColdAtoms.Scattering.packets_induction
  {p : PhyslibColdAtoms.Scattering.SquareIntegrable → Prop} (hp : IsClosed {f | p f})
  (h :
    ∀ {k₁ k₂ : ℝ} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
      (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ), p (MeasureTheory.MemLp.toLp φ ⋯))
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) : p f
```

Hypotheses:

- `hp : IsClosed {f | p f}`
- `h : ∀ {k₁ k₂ : ℝ} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ), p (MeasureTheory.MemLp.toLp φ ⋯)`

### `PhyslibColdAtoms.Scattering.IsPacketMap.norm_extend`

**It multiplies the norm by `A`.**

```lean
theorem PhyslibColdAtoms.Scattering.IsPacketMap.norm_extend {A : ℝ}
  {T : (PhyslibColdAtoms.Scattering.Space3 → ℂ) → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hT : PhyslibColdAtoms.Scattering.IsPacketMap A T)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) : ‖hT.extend f‖ = A * ‖f‖
```

Hypotheses:

- `hT : PhyslibColdAtoms.Scattering.IsPacketMap A T`

### `PhyslibColdAtoms.Scattering.tendsto_zero_of_packets`

**Maps with one bound that vanish on every packet in a limit vanish on every function in that limit.**

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_zero_of_packets.{u_1} {ι : Type u_1} {l : Filter ι}
  {B :
    ι →
      PhyslibColdAtoms.Scattering.SquareIntegrable →L[ℂ]
        PhyslibColdAtoms.Scattering.SquareIntegrable}
  {M : ℝ} (hM : ∀ (i : ι) (f : PhyslibColdAtoms.Scattering.SquareIntegrable), ‖(B i) f‖ ≤ M * ‖f‖)
  (h :
    ∀ {k₁ k₂ : ℝ} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
      (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ),
      Filter.Tendsto (fun i => (B i) (MeasureTheory.MemLp.toLp φ ⋯)) l (nhds 0))
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) : Filter.Tendsto (fun i => (B i) f) l (nhds 0)
```

Hypotheses:

- `hM : ∀ (i : ι) (f : PhyslibColdAtoms.Scattering.SquareIntegrable), ‖(B i) f‖ ≤ M * ‖f‖`
- `h : ∀ {k₁ k₂ : ℝ} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ), Filter.Tendsto (fun i => (B i) (MeasureTheory.MemLp.toLp φ ⋯)) l (nhds 0)`
