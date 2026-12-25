# The start of a collision fixes the whole flight

Module `PhyslibColdAtoms.Scattering.OnlySolution`, source [`PhyslibColdAtoms/Scattering/OnlySolution.lean`](../../../PhyslibColdAtoms/Scattering/OnlySolution.lean).

## Overview

`IsFlight` says what a solution of the equation of motion of two atoms is, without any reference to the
exact scattering waves. Each partial wave of a solution solves its own radial equation in time, and
`RadialFlight` shows that it is fixed by its start. So two solutions that agree at one time agree at all
times, and it is enough that they approach each other long before the collision or long after it. The packet
of exact waves is a solution, so it is the only one with its start.

## Key results

* `LongTail.IsFlight` : a solution of the equation of motion.
* `LongTail.IsFlight.isRadialFlight` : its partial waves in time.
* `LongTail.IsFlight.eq_of_start` : **two solutions that agree at one time agree at all times**.
* `LongTail.IsFlight.eq_of_tendsto_atBot`, `eq_of_tendsto_atTop` : the same for long before and long after.
* `LongTail.isFlight_packet` : the packet of exact waves is a solution.
* `LongTail.IsFlight.eq_packet` : **no other solution has the same start as the packet**.
* `LongTail.IsFlight.eq_packet_of_free` : **the free packet long before the collision fixes the whole
  flight**.

## Hypotheses

The potential is bounded beyond the core. For the packet, `|U| ≤ D/r⁶` from some distance on, and its momenta
lie in a bounded range away from zero. A solution is continuous beyond the core, `|x| Ψ` vanishes at the core
evenly over any stretch of time, and it holds a bounded number of atoms over any stretch of time. It needs no
derivative in space, and no bound on its energy. That every start has a solution is shown in
`MeanFlight`, in the mean square. Not every solution is a packet of exact waves: two bound atoms are not.

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight`

**A solution of the equation of motion** of the two atoms, `i ∂Ψ/∂t = c (-Δ + U) Ψ` beyond the core,
with `c = ħ/2m_r`. It is continuous there, `|x| Ψ` vanishes at the core, it holds a bounded number of atoms
over any stretch of time, and the equation holds on average over smooth functions `ζ`.

```lean
structure PhyslibColdAtoms.Scattering.LongTail.IsFlight (L : PhyslibColdAtoms.Scattering.LongTail) (c : ℝ)
  (Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ) : Prop
```

Definition:

```lean
structure LongTail.IsFlight (L : LongTail) (c : ℝ) (Ψ : ℝ → Space3 → ℂ) : Prop where
  continuousOn : ContinuousOn (fun p : ℝ × Space3 => Ψ p.1 p.2) (univ ×ˢ {x | L.core < ‖x‖})
  core : ∀ s T ε, 0 < ε → ∀ᶠ x : Space3 in comap norm (𝓝[>] L.core), ∀ t ∈ Icc s T, ‖x‖ * ‖Ψ t x‖ ≤ ε
  atoms : ∀ s T, ∃ M, ∀ t ∈ Icc s T, IntegrableOn (fun x => ‖Ψ t x‖ ^ 2) {x | L.core < ‖x‖} ∧
    ∫ x in {x | L.core < ‖x‖}, ‖Ψ t x‖ ^ 2 ≤ M
  equation : ∀ ζ, IsTestInSpace L.core ζ → ∀ t, HasDerivAt (fun t => ∫ x, ζ x • Ψ t x)
    (-(Complex.I * c) * ∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • Ψ t x) t
```

### `PhyslibColdAtoms.Scattering.partOf`

The part of a wave along `P_l` about the axis `m`, times the distance.

```lean
def PhyslibColdAtoms.Scattering.partOf (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (r : ℝ) : ℂ
```

Definition:

```lean
noncomputable def partOf (l : ℕ) (m : Direction) (φ : Space3 → ℂ) (r : ℝ) : ℂ :=
  r * ∫ n : Direction, φ (r • (n : Space3)) * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) ∂solidAngle
```

### `PhyslibColdAtoms.Scattering.sq_norm_integral_le`

The mean of a square is at least the square of the mean.

```lean
theorem PhyslibColdAtoms.Scattering.sq_norm_integral_le.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] {f : α → ℂ}
  (hf : MeasureTheory.Integrable f μ) (hf2 : MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) μ) :
  ‖∫ (x : α), f x ∂μ‖ ^ 2 ≤ μ.real Set.univ * ∫ (x : α), ‖f x‖ ^ 2 ∂μ
```

Hypotheses:

- `[MeasureTheory.IsFiniteMeasure μ]`
- `hf : MeasureTheory.Integrable f μ`
- `hf2 : MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) μ`

### `PhyslibColdAtoms.Scattering.continuous_legendre_axis`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_legendre_axis (l : ℕ)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  Continuous fun n => ↑(PhyslibColdAtoms.Scattering.legendre l (inner ℝ ↑n ↑m))
```

### `PhyslibColdAtoms.Scattering.norm_legendre_axis_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_legendre_axis_le (l : ℕ)
  (m n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖↑(PhyslibColdAtoms.Scattering.legendre l (inner ℝ ↑n ↑m))‖ ≤ 1
```

### `PhyslibColdAtoms.Scattering.integral_shape`

An average against `κ(r)/r P_l` is an average of the partial wave against `κ`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_shape {c : ℝ} (hc : 0 ≤ c)
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction)
  {κ : ℝ → ℝ} (hκ : ∀ r ≤ c, κ r = 0)
  (hi :
    MeasureTheory.Integrable
      (fun x =>
        (κ ‖x‖ * ‖x‖⁻¹ *
            PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle (↑m) x)) •
          φ x)
      MeasureTheory.volume) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3),
      (κ ‖x‖ * ‖x‖⁻¹ *
          PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle (↑m) x)) •
        φ x =
    ∫ (r : ℝ), κ r • PhyslibColdAtoms.Scattering.partOf l m φ r
```

Hypotheses:

- `hc : 0 ≤ c`
- `hκ : ∀ r ≤ c, κ r = 0`
- `hi : MeasureTheory.Integrable (fun x => (κ ‖x‖ * ‖x‖⁻¹ * PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle (↑m) x)) • φ x) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.sq_norm_partOf_le`

The size of a partial wave.

```lean
theorem PhyslibColdAtoms.Scattering.sq_norm_partOf_le {c : ℝ} (hc : 0 ≤ c)
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (hφ : ContinuousOn φ {x | c < ‖x‖}) (l : ℕ)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) {r : ℝ} (hr : c < r) :
  ‖PhyslibColdAtoms.Scattering.partOf l m φ r‖ ^ 2 ≤
    4 * Real.pi *
      (r ^ 2 *
        ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          ‖φ (r • ↑n)‖ ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle)
```

Hypotheses:

- `hc : 0 ≤ c`
- `hφ : ContinuousOn φ {x | c < ‖x‖}`
- `hr : c < r`

### `PhyslibColdAtoms.Scattering.integrable_test`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_test {c : ℝ} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ} (hζ : PhyslibColdAtoms.Scattering.IsTestInSpace c ζ)
  (hφ : ContinuousOn φ {x | c < ‖x‖}) :
  MeasureTheory.Integrable (fun x => ζ x • φ x) MeasureTheory.volume
```

Hypotheses:

- `hζ : PhyslibColdAtoms.Scattering.IsTestInSpace c ζ`
- `hφ : ContinuousOn φ {x | c < ‖x‖}`

### `PhyslibColdAtoms.Scattering.integral_beyond`

An integral beyond the core, over the directions and the distance.

```lean
theorem PhyslibColdAtoms.Scattering.integral_beyond {c : ℝ} (hc : 0 ≤ c)
  {g : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hg : MeasureTheory.IntegrableOn g {x | c < ‖x‖} MeasureTheory.volume) :
  MeasureTheory.IntegrableOn
      (fun r =>
        r ^ 2 *
          ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
            g (r • ↑n) ∂PhyslibColdAtoms.Scattering.solidAngle)
      (Set.Ioi c) MeasureTheory.volume ∧
    ∫ (r : ℝ) in Set.Ioi c,
        r ^ 2 *
          ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
            g (r • ↑n) ∂PhyslibColdAtoms.Scattering.solidAngle =
      ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | c < ‖x‖}, g x
```

Hypotheses:

- `hc : 0 ≤ c`
- `hg : MeasureTheory.IntegrableOn g {x | c < ‖x‖} MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.integral_sq_partOf_le`

A partial wave holds at most `4π` times the atoms of the whole wave.

```lean
theorem PhyslibColdAtoms.Scattering.integral_sq_partOf_le {c : ℝ} (hc : 0 ≤ c)
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (hφ : ContinuousOn φ {x | c < ‖x‖})
  (hφ2 : MeasureTheory.IntegrableOn (fun x => ‖φ x‖ ^ 2) {x | c < ‖x‖} MeasureTheory.volume) (l : ℕ)
  (m : ↑PhyslibColdAtoms.Scattering.Direction)
  (hcont : ContinuousOn (PhyslibColdAtoms.Scattering.partOf l m φ) (Set.Ioi c)) :
  MeasureTheory.IntegrableOn (fun r => ‖PhyslibColdAtoms.Scattering.partOf l m φ r‖ ^ 2) (Set.Ioi c)
      MeasureTheory.volume ∧
    ∫ (r : ℝ) in Set.Ioi c, ‖PhyslibColdAtoms.Scattering.partOf l m φ r‖ ^ 2 ≤
      4 * Real.pi * ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | c < ‖x‖}, ‖φ x‖ ^ 2
```

Hypotheses:

- `hc : 0 ≤ c`
- `hφ : ContinuousOn φ {x | c < ‖x‖}`
- `hφ2 : MeasureTheory.IntegrableOn (fun x => ‖φ x‖ ^ 2) {x | c < ‖x‖} MeasureTheory.volume`
- `hcont : ContinuousOn (PhyslibColdAtoms.Scattering.partOf l m φ) (Set.Ioi c)`

### `PhyslibColdAtoms.Scattering.LongTail.locallyIntegrableOn_radial`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.locallyIntegrableOn_radial
  {L : PhyslibColdAtoms.Scattering.LongTail} (l : ℕ) :
  MeasureTheory.LocallyIntegrableOn (fun r => ↑l * (↑l + 1) / r ^ 2 + L.U r) (Set.Ioi L.core)
    MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.LongTail.radial_lower`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.radial_lower {L : PhyslibColdAtoms.Scattering.LongTail} (l : ℕ)
  (r : ℝ) : -L.bound ≤ ↑l * (↑l + 1) / r ^ 2 + L.U r
```

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.continuousOn_place`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.continuousOn_place
  {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ}
  {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) (t : ℝ) :
  ContinuousOn (Ψ t) {x | L.core < ‖x‖}
```

Hypotheses:

- `h : L.IsFlight c Ψ`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.sub`

The difference of two solutions is a solution.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.sub {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ}
  {Ψ Ψ' : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) (h' : L.IsFlight c Ψ') :
  L.IsFlight c fun t x => Ψ t x - Ψ' t x
```

Hypotheses:

- `h : L.IsFlight c Ψ`
- `h' : L.IsFlight c Ψ'`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.isRadialFlight`

**Each partial wave of a solution is a solution of its radial equation in time.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.isRadialFlight
  {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ}
  {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) (l : ℕ)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  PhyslibColdAtoms.Scattering.IsRadialFlight (fun r => ↑l * (↑l + 1) / r ^ 2 + L.U r) L.core c
    fun t => PhyslibColdAtoms.Scattering.partOf l m (Ψ t)
```

Hypotheses:

- `h : L.IsFlight c Ψ`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_of_start`

**Two solutions that agree at one time agree at all times.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_of_start {L : PhyslibColdAtoms.Scattering.LongTail}
  {c : ℝ} {Ψ Ψ' : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ)
  (h' : L.IsFlight c Ψ') (hc : c ≠ 0) {a : ℝ}
  (h0 : ∀ (x : PhyslibColdAtoms.Scattering.Space3), L.core < ‖x‖ → Ψ a x = Ψ' a x) (t : ℝ)
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : L.core < ‖x‖) : Ψ t x = Ψ' t x
```

Hypotheses:

- `h : L.IsFlight c Ψ`
- `h' : L.IsFlight c Ψ'`
- `hc : c ≠ 0`
- `h0 : ∀ (x : PhyslibColdAtoms.Scattering.Space3), L.core < ‖x‖ → Ψ a x = Ψ' a x`
- `hx : L.core < ‖x‖`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_of_close`

**Two solutions that come as close as you like at some times agree at all times.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_of_close {L : PhyslibColdAtoms.Scattering.LongTail}
  {c : ℝ} {Ψ Ψ' : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ)
  (h' : L.IsFlight c Ψ') (hc : c ≠ 0)
  (hs :
    ∀ (η : ℝ),
      0 < η →
        ∃ s,
          ∀ t ∈ Set.Icc s (s + 1),
            ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ t x - Ψ' t x‖ ^ 2 ≤
              η)
  (t : ℝ) {x : PhyslibColdAtoms.Scattering.Space3} (hx : L.core < ‖x‖) : Ψ t x = Ψ' t x
```

Hypotheses:

- `h : L.IsFlight c Ψ`
- `h' : L.IsFlight c Ψ'`
- `hc : c ≠ 0`
- `hs : ∀ (η : ℝ), 0 < η → ∃ s, ∀ t ∈ Set.Icc s (s + 1), ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ t x - Ψ' t x‖ ^ 2 ≤ η`
- `hx : L.core < ‖x‖`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_of_tendsto_atBot`

**Two solutions that approach each other long before the collision agree at all times.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_of_tendsto_atBot
  {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ}
  {Ψ Ψ' : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) (h' : L.IsFlight c Ψ')
  (hc : c ≠ 0)
  (hs :
    Filter.Tendsto
      (fun t =>
        ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ t x - Ψ' t x‖ ^ 2)
      Filter.atBot (nhds 0))
  (t : ℝ) {x : PhyslibColdAtoms.Scattering.Space3} (hx : L.core < ‖x‖) : Ψ t x = Ψ' t x
```

Hypotheses:

- `h : L.IsFlight c Ψ`
- `h' : L.IsFlight c Ψ'`
- `hc : c ≠ 0`
- `hs : Filter.Tendsto (fun t => ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ t x - Ψ' t x‖ ^ 2) Filter.atBot (nhds 0)`
- `hx : L.core < ‖x‖`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_of_tendsto_atTop`

**Two solutions that approach each other long after the collision agree at all times.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_of_tendsto_atTop
  {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ}
  {Ψ Ψ' : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) (h' : L.IsFlight c Ψ')
  (hc : c ≠ 0)
  (hs :
    Filter.Tendsto
      (fun t =>
        ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ t x - Ψ' t x‖ ^ 2)
      Filter.atTop (nhds 0))
  (t : ℝ) {x : PhyslibColdAtoms.Scattering.Space3} (hx : L.core < ‖x‖) : Ψ t x = Ψ' t x
```

Hypotheses:

- `h : L.IsFlight c Ψ`
- `h' : L.IsFlight c Ψ'`
- `hc : c ≠ 0`
- `hs : Filter.Tendsto (fun t => ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ t x - Ψ' t x‖ ^ 2) Filter.atTop (nhds 0)`
- `hx : L.core < ‖x‖`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_packet_time`

The packet is continuous in the time and the place together.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_packet_time
  {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  ContinuousOn (fun p => L.packet φ c p.1 p.2) (Set.univ ×ˢ {x | L.core < ‖x‖})
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.isFlight_packet`

**The packet of exact waves is a solution of the equation of motion.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.isFlight_packet {L : PhyslibColdAtoms.Scattering.LongTail}
  {c : ℝ} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) : L.IsFlight c (L.packet φ c)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_packet`

**No other solution has the same start**: a solution that agrees with the packet at one time is the
packet at all times.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_packet {L : PhyslibColdAtoms.Scattering.LongTail}
  {c : ℝ} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (hΨ : L.IsFlight c Ψ) {a : ℝ}
  (h0 : ∀ (x : PhyslibColdAtoms.Scattering.Space3), L.core < ‖x‖ → Ψ a x = L.packet φ c a x) (t : ℝ)
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : L.core < ‖x‖) : Ψ t x = L.packet φ c t x
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
- `hΨ : L.IsFlight c Ψ`
- `h0 : ∀ (x : PhyslibColdAtoms.Scattering.Space3), L.core < ‖x‖ → Ψ a x = L.packet φ c a x`
- `hx : L.core < ‖x‖`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_packet_of_free`

**The free packet long before the collision fixes the whole flight**: a solution that starts as the
free packet with the amplitudes `φ` is the packet of exact waves with these amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_packet_of_free
  {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (hc : 0 < c)
  {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (hΨ : L.IsFlight c Ψ)
  (h0 :
    Filter.Tendsto
      (fun t =>
        ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖},
          ‖Ψ t x - PhyslibColdAtoms.Scattering.freePacket φ c t x‖ ^ 2)
      Filter.atBot (nhds 0))
  (t : ℝ) {x : PhyslibColdAtoms.Scattering.Space3} (hx : L.core < ‖x‖) : Ψ t x = L.packet φ c t x
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
- `hΨ : L.IsFlight c Ψ`
- `h0 : Filter.Tendsto (fun t => ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ t x - PhyslibColdAtoms.Scattering.freePacket φ c t x‖ ^ 2) Filter.atBot (nhds 0)`
- `hx : L.core < ‖x‖`
