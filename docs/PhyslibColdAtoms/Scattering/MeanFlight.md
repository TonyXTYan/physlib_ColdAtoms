# Every start of a collision has exactly one solution

Module `PhyslibColdAtoms.Scattering.MeanFlight`, source [`PhyslibColdAtoms/Scattering/MeanFlight.lean`](../../../PhyslibColdAtoms/Scattering/MeanFlight.lean).

## Overview

`IsMeanFlight` says what a solution `Φ(t)` of the equation of motion `i ∂Φ/∂t = c (-Δ + U) Φ` is for a wave function
that is only square integrable. It is continuous in time in the mean square, the equation holds on average over smooth
functions beyond the core, and the mean over any stretch of time vanishes at the core: it is a limit of smooth
functions that are zero near the core, together with their slopes. For every potential with a hard core and a tail,
every start has exactly one solution.

## Key results

* `VanishesAtCore` : a wave function that vanishes at the core in the mean.
* `LongTail.IsMeanFlight` : a solution in the mean square.
* `LongTail.existsUnique_meanFlight` : **every start has exactly one solution**.
* `LongTail.exists_flow` : the solutions form a unitary flow: linear in the start, no atoms are lost, and times add up.

## Hypotheses

The potential is bounded beyond the core and depends on the distance alone. The solution is one in the mean square:
that it is continuous in space for a given start is not shown. `FlightsInFlow` compares it with the solutions that
are known point by point.

### `PhyslibColdAtoms.Scattering.VanishesAtCore`

A wave function that **vanishes at the core in the mean**: it is a limit of test functions beyond the core, and
their slopes converge in the mean square too.

```lean
def PhyslibColdAtoms.Scattering.VanishesAtCore {c : ℝ} (X : PhyslibColdAtoms.Scattering.Waves c) : Prop
```

Definition:

```lean
def VanishesAtCore {c : ℝ} (X : Waves c) : Prop :=
  ∃ ζ : ℕ → testFunctions c, Tendsto (fun n => ((memLp_test (ζ n)).toLp _ : Waves c)) atTop (𝓝 X) ∧
    ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → ∀ m, N ≤ m → slopeSq (ζ n - ζ m : testFunctions c) ≤ ε
```

### `PhyslibColdAtoms.Scattering.LongTail.IsMeanFlight`

**A solution of the equation of motion in the mean square**, `i ∂Φ/∂t = c (-Δ + U) Φ` beyond the core, with
`c = ħ/2m_r`. It is continuous in time, the equation holds on average over smooth functions `ζ`, and its mean over
any stretch of time vanishes at the core.

```lean
structure PhyslibColdAtoms.Scattering.LongTail.IsMeanFlight (L : PhyslibColdAtoms.Scattering.LongTail) (c : ℝ)
  (Φ : ℝ → PhyslibColdAtoms.Scattering.Waves L.core) : Prop
```

Definition:

```lean
structure LongTail.IsMeanFlight (L : LongTail) (c : ℝ) (Φ : ℝ → Waves L.core) : Prop where
  continuous : Continuous Φ
  equation : ∀ ζ, IsTestInSpace L.core ζ → ∀ t, HasDerivAt (fun t => ∫ x, ζ x • Φ t x ∂(beyondCore L.core))
    (-(Complex.I * c) * ∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • Φ t x ∂(beyondCore L.core)) t
  core : ∀ a b, VanishesAtCore (∫ s in a..b, Φ s)
```

### `PhyslibColdAtoms.Scattering.LongTail.energy_eq_slope`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.energy_eq_slope {L : PhyslibColdAtoms.Scattering.LongTail}
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions L.core)) :
  L.energyOn.energy ζ =
    PhyslibColdAtoms.Scattering.slopeSq ↑ζ +
      ∫ (x : PhyslibColdAtoms.Scattering.Space3), L.lifted ‖x‖ * ‖↑ζ x‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.LongTail.slope_le_energy`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.slope_le_energy {L : PhyslibColdAtoms.Scattering.LongTail}
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions L.core)) :
  PhyslibColdAtoms.Scattering.slopeSq ↑ζ ≤ L.energyOn.energy ζ
```

### `PhyslibColdAtoms.Scattering.LongTail.energy_le_slope`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.energy_le_slope {L : PhyslibColdAtoms.Scattering.LongTail}
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions L.core)) :
  L.energyOn.energy ζ ≤
    PhyslibColdAtoms.Scattering.slopeSq ↑ζ + (2 * L.bound + 1) * ‖MeasureTheory.MemLp.toLp ↑ζ ⋯‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.LongTail.isLimit_iff_vanishes`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.isLimit_iff_vanishes {L : PhyslibColdAtoms.Scattering.LongTail}
  (X : PhyslibColdAtoms.Scattering.Waves L.core) :
  L.energyOn.IsLimit X ↔ PhyslibColdAtoms.Scattering.VanishesAtCore X
```

### `PhyslibColdAtoms.Scattering.LongTail.realTest`

A real test function as a complex one.

```lean
def PhyslibColdAtoms.Scattering.LongTail.realTest {c : ℝ} {ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsTestInSpace c ζ) :
  ↥(PhyslibColdAtoms.Scattering.testFunctions c)
```

Definition:

```lean
def realTest {c : ℝ} {ζ : Space3 → ℝ} (h : IsTestInSpace c ζ) : testFunctions c :=
  ⟨fun x => (ζ x : ℂ), Complex.ofRealCLM.contDiff.comp h.smooth, h.compact.comp_left (g := ((↑) : ℝ → ℂ)) (by simp),
    (closure_mono (Function.support_comp_subset (g := ((↑) : ℝ → ℂ)) (by simp) ζ)).trans h.beyond⟩
```

### `PhyslibColdAtoms.Scattering.LongTail.inner_test`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.inner_test {L : PhyslibColdAtoms.Scattering.LongTail}
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions L.core))
  (X : PhyslibColdAtoms.Scattering.Waves L.core) :
  inner ℂ (L.energyOn.ι ζ) X =
    ∫ (x : PhyslibColdAtoms.Scattering.Space3),
      (starRingEnd ℂ) (↑ζ x) * ↑↑X x ∂PhyslibColdAtoms.Scattering.beyondCore L.core
```

### `PhyslibColdAtoms.Scattering.LongTail.inner_energy`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.inner_energy {L : PhyslibColdAtoms.Scattering.LongTail}
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions L.core))
  (X : PhyslibColdAtoms.Scattering.Waves L.core) :
  inner ℂ (L.energyOn.T ζ) X =
    ∫ (x : PhyslibColdAtoms.Scattering.Space3),
      (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyOf L.lifted (↑ζ) x) *
        ↑↑X x ∂PhyslibColdAtoms.Scattering.beyondCore L.core
```

### `PhyslibColdAtoms.Scattering.LongTail.inner_realTest`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.inner_realTest {L : PhyslibColdAtoms.Scattering.LongTail}
  {ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsTestInSpace L.core ζ)
  (X : PhyslibColdAtoms.Scattering.Waves L.core) :
  inner ℂ (L.energyOn.ι (PhyslibColdAtoms.Scattering.LongTail.realTest h)) X =
    ∫ (x : PhyslibColdAtoms.Scattering.Space3),
      ζ x • ↑↑X x ∂PhyslibColdAtoms.Scattering.beyondCore L.core
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsTestInSpace L.core ζ`

### `PhyslibColdAtoms.Scattering.LongTail.integrable_conj_mul`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integrable_conj_mul {L : PhyslibColdAtoms.Scattering.LongTail}
  {f : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : MeasureTheory.MemLp f 2 (PhyslibColdAtoms.Scattering.beyondCore L.core))
  (X : PhyslibColdAtoms.Scattering.Waves L.core) :
  MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (f x) * ↑↑X x)
    (PhyslibColdAtoms.Scattering.beyondCore L.core)
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 (PhyslibColdAtoms.Scattering.beyondCore L.core)`

### `PhyslibColdAtoms.Scattering.LongTail.inner_energy_realTest`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.inner_energy_realTest
  {L : PhyslibColdAtoms.Scattering.LongTail} {ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsTestInSpace L.core ζ)
  (X : PhyslibColdAtoms.Scattering.Waves L.core) :
  inner ℂ
      (L.energyOn.T (PhyslibColdAtoms.Scattering.LongTail.realTest h) -
        ↑(L.bound + 1) • L.energyOn.ι (PhyslibColdAtoms.Scattering.LongTail.realTest h))
      X =
    ∫ (x : PhyslibColdAtoms.Scattering.Space3),
      (L.U ‖x‖ * ζ x - Laplacian.laplacian ζ x) •
        ↑↑X x ∂PhyslibColdAtoms.Scattering.beyondCore L.core
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsTestInSpace L.core ζ`

### `PhyslibColdAtoms.Scattering.LongTail.exists_real_parts`

Every test function is made of two real ones.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_real_parts {c : ℝ}
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions c)) :
  ∃ a b,
    ∃ (ha : PhyslibColdAtoms.Scattering.IsTestInSpace c a) (hb :
      PhyslibColdAtoms.Scattering.IsTestInSpace c b),
      ζ =
        PhyslibColdAtoms.Scattering.LongTail.realTest ha +
          Complex.I • PhyslibColdAtoms.Scattering.LongTail.realTest hb
```

### `PhyslibColdAtoms.Scattering.LongTail.equation_of_real`

The equation on average over real functions gives the one over complex functions.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.equation_of_real {L : PhyslibColdAtoms.Scattering.LongTail}
  {c : ℝ} {Φ : ℝ → PhyslibColdAtoms.Scattering.Waves L.core} {t : ℝ}
  (h :
    ∀ (ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ),
      PhyslibColdAtoms.Scattering.IsTestInSpace L.core ζ →
        HasDerivAt
          (fun t =>
            ∫ (x : PhyslibColdAtoms.Scattering.Space3),
              ζ x • ↑↑(Φ t) x ∂PhyslibColdAtoms.Scattering.beyondCore L.core)
          (-(Complex.I * ↑c) *
            ∫ (x : PhyslibColdAtoms.Scattering.Space3),
              (L.U ‖x‖ * ζ x - Laplacian.laplacian ζ x) •
                ↑↑(Φ t) x ∂PhyslibColdAtoms.Scattering.beyondCore L.core)
          t)
  (z : ↥(PhyslibColdAtoms.Scattering.testFunctions L.core)) :
  HasDerivAt (fun t => inner ℂ (L.energyOn.ι z) (Φ t))
    (-(Complex.I * ↑c) * inner ℂ (L.energyOn.T z - ↑(L.bound + 1) • L.energyOn.ι z) (Φ t)) t
```

Hypotheses:

- `h : ∀ (ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ), PhyslibColdAtoms.Scattering.IsTestInSpace L.core ζ → HasDerivAt (fun t => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ζ x • ↑↑(Φ t) x ∂PhyslibColdAtoms.Scattering.beyondCore L.core) (-(Complex.I * ↑c) * ∫ (x : PhyslibColdAtoms.Scattering.Space3), (L.U ‖x‖ * ζ x - Laplacian.laplacian ζ x) • ↑↑(Φ t) x ∂PhyslibColdAtoms.Scattering.beyondCore L.core) t`

### `PhyslibColdAtoms.Scattering.LongTail.isMeanFlight_iff`

A solution in the mean square is a motion with the energy of the two atoms.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.isMeanFlight_iff {L : PhyslibColdAtoms.Scattering.LongTail}
  {c : ℝ} {Φ : ℝ → PhyslibColdAtoms.Scattering.Waves L.core} :
  L.IsMeanFlight c Φ ↔ L.energyOn.IsMotion (L.bound + 1) c Φ
```

### `PhyslibColdAtoms.Scattering.LongTail.existsUnique_meanFlight`

**Every start has exactly one solution.** For every potential with a hard core and a tail, and every
square-integrable wave function `φ`, one solution of the equation of motion in the mean square starts as `φ`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.existsUnique_meanFlight {c : ℝ}
  (L : PhyslibColdAtoms.Scattering.LongTail) (hc : c ≠ 0)
  (φ : PhyslibColdAtoms.Scattering.Waves L.core) : ∃! Φ, L.IsMeanFlight c Φ ∧ Φ 0 = φ
```

Hypotheses:

- `hc : c ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.exists_flow`

**The flow of all solutions**: one linear map for each time, which keeps the number of atoms.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_flow {c : ℝ} (L : PhyslibColdAtoms.Scattering.LongTail)
  (hc : c ≠ 0) :
  ∃ U,
    (∀ (φ : PhyslibColdAtoms.Scattering.Waves L.core), (U 0) φ = φ) ∧
      (∀ (s t : ℝ) (φ : PhyslibColdAtoms.Scattering.Waves L.core),
          (U s) ((U t) φ) = (U (s + t)) φ) ∧
        (∀ (t : ℝ) (φ : PhyslibColdAtoms.Scattering.Waves L.core), ‖(U t) φ‖ = ‖φ‖) ∧
          ∀ (φ : PhyslibColdAtoms.Scattering.Waves L.core), L.IsMeanFlight c fun t => (U t) φ
```

Hypotheses:

- `hc : c ≠ 0`
