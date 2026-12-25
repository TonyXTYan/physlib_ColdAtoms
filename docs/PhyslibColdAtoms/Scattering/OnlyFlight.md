# The start fixes the whole flight, for every square-integrable packet

Module `PhyslibColdAtoms.Scattering.OnlyFlight`, source [`PhyslibColdAtoms/Scattering/OnlyFlight.lean`](../../../PhyslibColdAtoms/Scattering/OnlyFlight.lean).

## Overview

A solution that starts as a square-integrable free packet stays close to the packets on a range of energies that
come close to it. Each partial wave of the difference holds, at any time, no more atoms than over some stretch of
time long before. So the solution is the limit of these packets.

## Key results

* `lintegral_space` : an integral over space, first over the directions and then over the distance.
* `ae_eq_zero_of_partOf` : a square-integrable function without partial waves is zero.
* `LongTail.IsFlight.ae_eq_of_approx` : a solution is the limit of the solutions that come close to it.
* `LongTail.IsFlight.ae_eq_flight_of_start` : **no other solution starts as the same free packet**.
* `LongTail.IsFlight.ae_eq_flight_of_end` : **no other solution ends as the same free packet**.

## Hypotheses

Those of `AllPackets` for the potential, and those of `IsFlight` for the solution: it is continuous beyond the
core, vanishes at the core and holds a bounded number of atoms over any stretch of time. That the colliding
packet itself is continuous is not shown for every square-integrable amplitude.

## A. Squares over the directions and the distance

### `PhyslibColdAtoms.Scattering.lintegral_space`

**An integral over space**, first over the directions and then over the distance.

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_space {G : PhyslibColdAtoms.Scattering.Space3 → ENNReal}
  (hG : Measurable G) :
  ∫⁻ (x : PhyslibColdAtoms.Scattering.Space3), G x =
    ∫⁻ (r : ℝ) in Set.Ioi 0,
      ENNReal.ofReal (r ^ 2) *
        ∫⁻ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          G (r • ↑n) ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hG : Measurable G`

### `PhyslibColdAtoms.Scattering.lintegral_sq_eq`

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_sq_eq.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {f : α → ℂ} (hi : MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) μ) :
  ∫⁻ (x : α), ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ (x : α), ‖f x‖ ^ 2 ∂μ)
```

Hypotheses:

- `hi : MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) μ`

### `PhyslibColdAtoms.Scattering.memLp_two_of_lintegral`

```lean
theorem PhyslibColdAtoms.Scattering.memLp_two_of_lintegral.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {f : α → ℂ} (hf : MeasureTheory.AEStronglyMeasurable f μ)
  (h : ∫⁻ (x : α), ‖f x‖ₑ ^ 2 ∂μ < ⊤) : MeasureTheory.MemLp f 2 μ
```

Hypotheses:

- `hf : MeasureTheory.AEStronglyMeasurable f μ`
- `h : ∫⁻ (x : α), ‖f x‖ₑ ^ 2 ∂μ < ⊤`

### `PhyslibColdAtoms.Scattering.measurable_onSphere`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_onSphere {H : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hH : Measurable H) (r : ℝ) : Measurable fun n => H (r • ↑n)
```

Hypotheses:

- `hH : Measurable H`

### `PhyslibColdAtoms.Scattering.enorm_partOf_sq_le`

The size of a partial wave of any measurable function.

```lean
theorem PhyslibColdAtoms.Scattering.enorm_partOf_sq_le {H : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hH : Measurable H) (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction) {r : ℝ} (hr : 0 < r) :
  ‖PhyslibColdAtoms.Scattering.partOf l m H r‖ₑ ^ 2 ≤
    ENNReal.ofReal (4 * Real.pi) *
      (ENNReal.ofReal (r ^ 2) *
        ∫⁻ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          ‖H (r • ↑n)‖ₑ ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle)
```

Hypotheses:

- `hH : Measurable H`
- `hr : 0 < r`

### `PhyslibColdAtoms.Scattering.lintegral_sq_partOf_le`

A partial wave holds at most `4π` times the mean square of the whole function.

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_sq_partOf_le {H : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hH : Measurable H) (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫⁻ (r : ℝ) in Set.Ioi 0, ‖PhyslibColdAtoms.Scattering.partOf l m H r‖ₑ ^ 2 ≤
    ENNReal.ofReal (4 * Real.pi) * ∫⁻ (x : PhyslibColdAtoms.Scattering.Space3), ‖H x‖ₑ ^ 2
```

Hypotheses:

- `hH : Measurable H`

### `PhyslibColdAtoms.Scattering.ae_memLp_onSphere`

A square-integrable function is square integrable on nearly every sphere.

```lean
theorem PhyslibColdAtoms.Scattering.ae_memLp_onSphere {H : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hH : Measurable H) (h2 : ∫⁻ (x : PhyslibColdAtoms.Scattering.Space3), ‖H x‖ₑ ^ 2 < ⊤) :
  ∀ᵐ (r : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioi 0),
    MeasureTheory.MemLp (fun n => H (r • ↑n)) 2 PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hH : Measurable H`
- `h2 : ∫⁻ (x : PhyslibColdAtoms.Scattering.Space3), ‖H x‖ₑ ^ 2 < ⊤`

### `PhyslibColdAtoms.Scattering.ae_eq_zero_of_partOf`

**A square-integrable function without partial waves is zero.**

```lean
theorem PhyslibColdAtoms.Scattering.ae_eq_zero_of_partOf {H : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hH : Measurable H) (h2 : ∫⁻ (x : PhyslibColdAtoms.Scattering.Space3), ‖H x‖ₑ ^ 2 < ⊤)
  (h0 :
    ∀ (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction),
      ∀ᵐ (r : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioi 0),
        PhyslibColdAtoms.Scattering.partOf l m H r = 0) :
  H =ᵐ[MeasureTheory.volume] 0
```

Hypotheses:

- `hH : Measurable H`
- `h2 : ∫⁻ (x : PhyslibColdAtoms.Scattering.Space3), ‖H x‖ₑ ^ 2 < ⊤`
- `h0 : ∀ (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction), ∀ᵐ (r : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioi 0), PhyslibColdAtoms.Scattering.partOf l m H r = 0`

### `PhyslibColdAtoms.Scattering.measurable_partOf`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_partOf {H : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hH : Measurable H) (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  Measurable (PhyslibColdAtoms.Scattering.partOf l m H)
```

Hypotheses:

- `hH : Measurable H`

### `PhyslibColdAtoms.Scattering.enorm_add_sq_le`

```lean
theorem PhyslibColdAtoms.Scattering.enorm_add_sq_le (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2
```

## B. Solutions that come close to one function

### `PhyslibColdAtoms.Scattering.LongTail.wholeOf`

A solution, continued by zero in the core.

```lean
def PhyslibColdAtoms.Scattering.LongTail.wholeOf (L : PhyslibColdAtoms.Scattering.LongTail)
  (Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ) (t : ℝ) : PhyslibColdAtoms.Scattering.Space3 → ℂ
```

Definition:

```lean
noncomputable def wholeOf (L : LongTail) (Ψ : ℝ → Space3 → ℂ) (t : ℝ) : Space3 → ℂ := {x : Space3 | L.core < ‖x‖}.indicator (Ψ t)
```

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.measurable_wholeOf`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.measurable_wholeOf
  {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ}
  {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) (t : ℝ) :
  Measurable (L.wholeOf Ψ t)
```

Hypotheses:

- `h : L.IsFlight c Ψ`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.lintegral_sq_partOf_le`

Each partial wave of a solution holds at most `4π` times the atoms of the solution over some stretch of time.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.lintegral_sq_partOf_le
  {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ}
  {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) (hc : c ≠ 0) {η : ℝ}
  (hs :
    ∃ s,
      ∀ t ∈ Set.Icc s (s + 1),
        ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ t x‖ ^ 2 ≤ η)
  (t : ℝ) (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫⁻ (r : ℝ) in Set.Ioi L.core, ‖PhyslibColdAtoms.Scattering.partOf l m (Ψ t) r‖ₑ ^ 2 ≤
    ENNReal.ofReal (4 * Real.pi * η)
```

Hypotheses:

- `h : L.IsFlight c Ψ`
- `hc : c ≠ 0`
- `hs : ∃ s, ∀ t ∈ Set.Icc s (s + 1), ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ t x‖ ^ 2 ≤ η`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.lintegral_wholeOf_lt_top`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.lintegral_wholeOf_lt_top
  {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ}
  {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) (t : ℝ) :
  ∫⁻ (x : PhyslibColdAtoms.Scattering.Space3), ‖L.wholeOf Ψ t x‖ₑ ^ 2 < ⊤
```

Hypotheses:

- `h : L.IsFlight c Ψ`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.ae_eq_of_approx`

**A solution is the limit of solutions that come close to it at some times.** If for every `ε` some
solution comes within `ε` of `Ψ` over a stretch of time, and within `ε` of `G` at the time `t`, then `Ψ` is `G`
at the time `t`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.ae_eq_of_approx
  {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ}
  {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) (hc : c ≠ 0) {t : ℝ}
  {G : PhyslibColdAtoms.Scattering.Space3 → ℂ} (hG : Measurable G)
  (hap :
    ∀ (ε : ℝ),
      0 < ε →
        ∃ Φ,
          L.IsFlight c Φ ∧
            ∫⁻ (x : PhyslibColdAtoms.Scattering.Space3), ‖L.wholeOf Φ t x - G x‖ₑ ^ 2 ≤
                ENNReal.ofReal ε ∧
              ∃ s,
                ∀ τ ∈ Set.Icc s (s + 1),
                  ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖},
                      ‖Ψ τ x - Φ τ x‖ ^ 2 ≤
                    ε) :
  L.wholeOf Ψ t =ᵐ[MeasureTheory.volume] G
```

Hypotheses:

- `h : L.IsFlight c Ψ`
- `hc : c ≠ 0`
- `hG : Measurable G`
- `hap : ∀ (ε : ℝ), 0 < ε → ∃ Φ, L.IsFlight c Φ ∧ ∫⁻ (x : PhyslibColdAtoms.Scattering.Space3), ‖L.wholeOf Φ t x - G x‖ₑ ^ 2 ≤ ENNReal.ofReal ε ∧ ∃ s, ∀ τ ∈ Set.Icc s (s + 1), ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ τ x - Φ τ x‖ ^ 2 ≤ ε`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.memLp_wholeOf`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.memLp_wholeOf
  {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ}
  {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) (t : ℝ) :
  MeasureTheory.MemLp (L.wholeOf Ψ t) 2 MeasureTheory.volume
```

Hypotheses:

- `h : L.IsFlight c Ψ`

## C. The start and the end fix the whole flight

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.ae_eq_flight_of_start`

**No other solution starts as the same free packet**, for every square-integrable amplitude `f`, a
Gaussian among them: a solution that approaches the free packet `f` long before the collision is the colliding
packet with the amplitudes `f` at every time.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.ae_eq_flight_of_start
  {L : PhyslibColdAtoms.Scattering.LongTail} {c D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΨ : L.IsFlight c Ψ) (hc : 0 < c) (f : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (h0 :
    Filter.Tendsto
      (fun t =>
        ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖},
          ‖Ψ t x - ↑↑((PhyslibColdAtoms.Scattering.freeFlight c t) f) x‖ ^ 2)
      Filter.atBot (nhds 0))
  (t : ℝ) :
  ∀ᵐ (x : PhyslibColdAtoms.Scattering.Space3),
    L.core < ‖x‖ → Ψ t x = ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f) x
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hΨ : L.IsFlight c Ψ`
- `hc : 0 < c`
- `h0 : Filter.Tendsto (fun t => ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ t x - ↑↑((PhyslibColdAtoms.Scattering.freeFlight c t) f) x‖ ^ 2) Filter.atBot (nhds 0)`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.ae_eq_flight_of_end`

**No other solution ends as the same free packet**: a solution that approaches the free packet `f` long
after the collision is the colliding packet with the amplitudes that the scattering operator turns into `f`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.ae_eq_flight_of_end
  {L : PhyslibColdAtoms.Scattering.LongTail} {c D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΨ : L.IsFlight c Ψ) (hc : 0 < c) (f : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (h0 :
    Filter.Tendsto
      (fun t =>
        ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖},
          ‖Ψ t x - ↑↑((PhyslibColdAtoms.Scattering.freeFlight c t) f) x‖ ^ 2)
      Filter.atTop (nhds 0))
  (t : ℝ) :
  ∀ᵐ (x : PhyslibColdAtoms.Scattering.Space3),
    L.core < ‖x‖ →
      Ψ t x =
        ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t)
                ((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD).symm f))
          x
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hΨ : L.IsFlight c Ψ`
- `hc : 0 < c`
- `h0 : Filter.Tendsto (fun t => ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ t x - ↑↑((PhyslibColdAtoms.Scattering.freeFlight c t) f) x‖ ^ 2) Filter.atTop (nhds 0)`
