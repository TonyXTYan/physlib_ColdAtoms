# A step that loses energy while keeping the atoms

Module `PhyslibColdAtoms.Simulation.DissipativeStep`, source [`PhyslibColdAtoms/Simulation/DissipativeStep.lean`](../../../PhyslibColdAtoms/Simulation/DissipativeStep.lean).

## Overview

A real potential can remove energy from a lattice gas without removing any atoms. The work done
against the potential is its product with the change of density. Feed the density rate back through
a kernel with nonnegative quadratic form and the sign of the total work is fixed.

Here `i ψ̇ = Hψ + (g n + K ṅ)ψ`, with `ħ = 1`, density `n = |ψ|²` at each site and a real
symmetric matrix `H` for hopping and the trap. Take the mean of the two fields in a step and,
in the interaction potential, the mean of the two densities. These averages generally differ. Using the
density of the mean field instead would spoil the exact change of the quartic energy.

## Key results

* `continuity`, `number_eq` give the site currents and conservation of the number of atoms.
* `uniform_offset` proves that a uniform potential does no work on these currents.
* `energy_change`, `energy_account` give the exact loss over one or many steps.
* `energy_defect`, `energy_account_error` bound the drift in the balance for inexact solves.
* `filtered_work` writes the power as a weighted sum of squares for a filter and its transpose.
* `mode_loss`, `mode_stable`, `mode_error` give stability throughout the closed left half-plane
  and a second-order global error bound for the midpoint rule on a scalar linear test equation.

## What is assumed

The conservation laws assume an exact solution of `IsStep`. The defect bounds apply to any two
fields or any finite sequence. Existence and uniqueness of nonlinear solutions and the error
in the trajectory are left open. The scalar test equation is a separate check of the time
integrator. All arithmetic is exact.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, second edition,
  Springer (2006), Chapter IV.
* R. I. McLachlan, G. R. W. Quispel and N. Robidoux, *Geometric integration using discrete
  gradients*, Philosophical Transactions of the Royal Society A 357 (1999), 1021–1045.

### `PhyslibColdAtoms.Simulation.DissipativeStep.SiteField`

A complex field written as two real arrays.

```lean
structure PhyslibColdAtoms.Simulation.DissipativeStep.SiteField.{u_3} (ι : Type u_3) : Type u_3
```

Definition:

```lean
structure SiteField (ι : Type*) where
  u : ι → ℝ
  v : ι → ℝ
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.density`

Atoms on site `i` in units of one cell.

```lean
def PhyslibColdAtoms.Simulation.DissipativeStep.density.{u_1} {ι : Type u_1}
  (x : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) (i : ι) : ℝ
```

Definition:

```lean
def density (x : SiteField ι) (i : ι) : ℝ := x.u i ^ 2 + x.v i ^ 2
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.mid`

Mean of one component across a step.

```lean
def PhyslibColdAtoms.Simulation.DissipativeStep.mid.{u_1} {ι : Type u_1} (u v : ι → ℝ) (i : ι) : ℝ
```

Definition:

```lean
def mid (u v : ι → ℝ) (i : ι) : ℝ := (u i + v i) / 2
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.act`

Matrix action. The source and target may have different sizes.

```lean
def PhyslibColdAtoms.Simulation.DissipativeStep.act.{u_1, u_2} {ι : Type u_1} {σ : Type u_2} [Fintype ι]
  (H : σ → ι → ℝ) (u : ι → ℝ) (i : σ) : ℝ
```

Definition:

```lean
def act (H : σ → ι → ℝ) (u : ι → ℝ) (i : σ) : ℝ := ∑ j, H i j * u j
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.number`

Number of atoms.

```lean
def PhyslibColdAtoms.Simulation.DissipativeStep.number.{u_1} {ι : Type u_1} [Fintype ι]
  (x : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) : ℝ
```

Definition:

```lean
def number (x : SiteField ι) : ℝ := ∑ i, density x i
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.energy`

Energy of the field itself, with no energy assigned to the feedback potential.

```lean
def PhyslibColdAtoms.Simulation.DissipativeStep.energy.{u_1} {ι : Type u_1} [Fintype ι] (H : ι → ι → ℝ)
  (g : ℝ) (x : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) : ℝ
```

Definition:

```lean
def energy (H : ι → ι → ℝ) (g : ℝ) (x : SiteField ι) : ℝ :=
  (∑ i, x.u i * act H x.u i) + (∑ i, x.v i * act H x.v i) +
    ∑ i, g / 2 * density x i ^ 2
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.rate`

Net current into a site, computed at the mean field.

```lean
def PhyslibColdAtoms.Simulation.DissipativeStep.rate.{u_1} {ι : Type u_1} [Fintype ι] (H : ι → ι → ℝ)
  (x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) (i : ι) : ℝ
```

Definition:

```lean
def rate (H : ι → ι → ℝ) (x y : SiteField ι) (i : ι) : ℝ :=
  2 * (mid x.u y.u i * act H (mid x.v y.v) i - mid x.v y.v i * act H (mid x.u y.u) i)
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.potential`

Interaction and feedback potential on each site.

```lean
def PhyslibColdAtoms.Simulation.DissipativeStep.potential.{u_1} {ι : Type u_1} [Fintype ι]
  (H : ι → ι → ℝ) (K : (ι → ℝ) → ι → ℝ) (g : ℝ)
  (x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) (i : ι) : ℝ
```

Definition:

```lean
def potential (H : ι → ι → ℝ) (K : (ι → ℝ) → ι → ℝ) (g : ℝ) (x y : SiteField ι) (i : ι) : ℝ :=
  g * mid (density x) (density y) i + K (rate H x y) i
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.IsStep`

A step of length `h` from `x` to `y`. There is no division by the time or the density.

```lean
structure PhyslibColdAtoms.Simulation.DissipativeStep.IsStep.{u_1} {ι : Type u_1} [Fintype ι] (H : ι → ι → ℝ)
  (K : (ι → ℝ) → ι → ℝ) (g h : ℝ) (x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) :
  Prop
```

Definition:

```lean
structure IsStep (H : ι → ι → ℝ) (K : (ι → ℝ) → ι → ℝ) (g h : ℝ)
    (x y : SiteField ι) : Prop where
  realPart (i : ι) : y.u i - x.u i =
    h * (act H (mid x.v y.v) i + potential H K g x y i * mid x.v y.v i)
  imagPart (i : ι) : y.v i - x.v i =
    -h * (act H (mid x.u y.u) i + potential H K g x y i * mid x.u y.u i)
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.work`

Power taken from the field by a real response `K` to a density rate `q`.

```lean
def PhyslibColdAtoms.Simulation.DissipativeStep.work.{u_1} {ι : Type u_1} [Fintype ι]
  (K : (ι → ℝ) → ι → ℝ) (q : ι → ℝ) : ℝ
```

Definition:

```lean
def work (K : (ι → ℝ) → ι → ℝ) (q : ι → ℝ) : ℝ := ∑ i, q i * K q i
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.continuity`

**Continuity.** The potential drops out of the change of the density at each site.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.continuity.{u_1} {ι : Type u_1} [Fintype ι]
  {H : ι → ι → ℝ} {K : (ι → ℝ) → ι → ℝ} {g h : ℝ}
  {x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι}
  (s : PhyslibColdAtoms.Simulation.DissipativeStep.IsStep H K g h x y) (i : ι) :
  PhyslibColdAtoms.Simulation.DissipativeStep.density y i -
      PhyslibColdAtoms.Simulation.DissipativeStep.density x i =
    h * PhyslibColdAtoms.Simulation.DissipativeStep.rate H x y i
```

Hypotheses:

- `s : PhyslibColdAtoms.Simulation.DissipativeStep.IsStep H K g h x y`

### `PhyslibColdAtoms.Simulation.DissipativeStep.sum_rate`

**Net current is zero.** Symmetry cancels the transfers in pairs for any two fields,
even before the equations are solved.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.sum_rate.{u_1} {ι : Type u_1} [Fintype ι]
  {H : ι → ι → ℝ} (symm : ∀ (i j : ι), H i j = H j i)
  (x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) :
  ∑ i, PhyslibColdAtoms.Simulation.DissipativeStep.rate H x y i = 0
```

Hypotheses:

- `symm : ∀ (i j : ι), H i j = H j i`

### `PhyslibColdAtoms.Simulation.DissipativeStep.uniform_offset`

A spatially constant offset does no work on these currents. The offset may depend
on the input. This compares powers at fixed fields, without assuming the fields themselves
would stay unchanged under the shift.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.uniform_offset.{u_1} {ι : Type u_1} [Fintype ι]
  {H : ι → ι → ℝ} (symm : ∀ (i j : ι), H i j = H j i) (K : (ι → ℝ) → ι → ℝ) (c : (ι → ℝ) → ℝ)
  (x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) :
  PhyslibColdAtoms.Simulation.DissipativeStep.work (fun q i => K q i + c q)
      (PhyslibColdAtoms.Simulation.DissipativeStep.rate H x y) =
    PhyslibColdAtoms.Simulation.DissipativeStep.work K
      (PhyslibColdAtoms.Simulation.DissipativeStep.rate H x y)
```

Hypotheses:

- `symm : ∀ (i j : ι), H i j = H j i`

### `PhyslibColdAtoms.Simulation.DissipativeStep.number_eq`

**Conservation of atoms.** No sign conditions on the interaction or the response.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.number_eq.{u_1} {ι : Type u_1} [Fintype ι]
  {H : ι → ι → ℝ} {K : (ι → ℝ) → ι → ℝ} {g h : ℝ}
  {x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι}
  (symm : ∀ (i j : ι), H i j = H j i)
  (s : PhyslibColdAtoms.Simulation.DissipativeStep.IsStep H K g h x y) :
  PhyslibColdAtoms.Simulation.DissipativeStep.number y =
    PhyslibColdAtoms.Simulation.DissipativeStep.number x
```

Hypotheses:

- `symm : ∀ (i j : ι), H i j = H j i`
- `s : PhyslibColdAtoms.Simulation.DissipativeStep.IsStep H K g h x y`

### `PhyslibColdAtoms.Simulation.DissipativeStep.defect`

Real and imaginary defects of the implicit equations, in units of the field.

```lean
def PhyslibColdAtoms.Simulation.DissipativeStep.defect.{u_1} {ι : Type u_1} [Fintype ι] (H : ι → ι → ℝ)
  (K : (ι → ℝ) → ι → ℝ) (g h : ℝ) (x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) :
  PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι
```

Definition:

```lean
def defect (H : ι → ι → ℝ) (K : (ι → ℝ) → ι → ℝ) (g h : ℝ) (x y : SiteField ι) : SiteField ι where
  u i := y.u i - x.u i -
    h * (act H (mid x.v y.v) i + potential H K g x y i * mid x.v y.v i)
  v i := y.v i - x.v i +
    h * (act H (mid x.u y.u) i + potential H K g x y i * mid x.u y.u i)
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.slope`

Half the discrete gradient of the energy, evaluated on one real component.

```lean
def PhyslibColdAtoms.Simulation.DissipativeStep.slope.{u_1} {ι : Type u_1} [Fintype ι] (H : ι → ι → ℝ)
  (g : ℝ) (x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) (a : ι → ℝ) (i : ι) : ℝ
```

Definition:

```lean
def slope (H : ι → ι → ℝ) (g : ℝ) (x y : SiteField ι) (a : ι → ℝ) (i : ι) : ℝ :=
  act H a i + g * mid (density x) (density y) i * a i
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.sensitivity`

Sum of the absolute values of the discrete energy gradient.

```lean
def PhyslibColdAtoms.Simulation.DissipativeStep.sensitivity.{u_1} {ι : Type u_1} [Fintype ι]
  (H : ι → ι → ℝ) (g : ℝ) (x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) : ℝ
```

Definition:

```lean
def sensitivity (H : ι → ι → ℝ) (g : ℝ) (x y : SiteField ι) : ℝ :=
  2 * ∑ i, (|slope H g x y (mid x.u y.u) i| + |slope H g x y (mid x.v y.v) i|)
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.energy_defect`

**Defect identity.** For any two fields the mismatch in the energy account is the
discrete gradient dotted with the defects. This uses the current computed from the fields
even when the implicit equations have not been solved accurately.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.energy_defect.{u_1} {ι : Type u_1} [Fintype ι]
  {H : ι → ι → ℝ} (symm : ∀ (i j : ι), H i j = H j i) (K : (ι → ℝ) → ι → ℝ) (g h : ℝ)
  (x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) :
  PhyslibColdAtoms.Simulation.DissipativeStep.energy H g y -
        PhyslibColdAtoms.Simulation.DissipativeStep.energy H g x +
      h *
        PhyslibColdAtoms.Simulation.DissipativeStep.work K
          (PhyslibColdAtoms.Simulation.DissipativeStep.rate H x y) =
    2 *
      ∑ i,
        ((PhyslibColdAtoms.Simulation.DissipativeStep.defect H K g h x y).u i *
            PhyslibColdAtoms.Simulation.DissipativeStep.slope H g x y
              (PhyslibColdAtoms.Simulation.DissipativeStep.mid x.u y.u) i +
          (PhyslibColdAtoms.Simulation.DissipativeStep.defect H K g h x y).v i *
            PhyslibColdAtoms.Simulation.DissipativeStep.slope H g x y
              (PhyslibColdAtoms.Simulation.DissipativeStep.mid x.v y.v) i)
```

Hypotheses:

- `symm : ∀ (i j : ι), H i j = H j i`

### `PhyslibColdAtoms.Simulation.DissipativeStep.energy_error`

An a posteriori bound for an inexact solve. Given a uniform tolerance on the two
components of each defect, a single sum over sites converts it to an energy tolerance.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.energy_error.{u_1} {ι : Type u_1} [Fintype ι]
  {H : ι → ι → ℝ} {K : (ι → ℝ) → ι → ℝ} {g h : ℝ}
  {x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι}
  (symm : ∀ (i j : ι), H i j = H j i) {«δ» : ℝ}
  (hu : ∀ (i : ι), |(PhyslibColdAtoms.Simulation.DissipativeStep.defect H K g h x y).u i| ≤ «δ»)
  (hv : ∀ (i : ι), |(PhyslibColdAtoms.Simulation.DissipativeStep.defect H K g h x y).v i| ≤ «δ») :
  |PhyslibColdAtoms.Simulation.DissipativeStep.energy H g y -
          PhyslibColdAtoms.Simulation.DissipativeStep.energy H g x +
        h *
          PhyslibColdAtoms.Simulation.DissipativeStep.work K
            (PhyslibColdAtoms.Simulation.DissipativeStep.rate H x y)| ≤
    «δ» * PhyslibColdAtoms.Simulation.DissipativeStep.sensitivity H g x y
```

Hypotheses:

- `symm : ∀ (i j : ι), H i j = H j i`
- `hu : ∀ (i : ι), |(PhyslibColdAtoms.Simulation.DissipativeStep.defect H K g h x y).u i| ≤ «δ»`
- `hv : ∀ (i : ι), |(PhyslibColdAtoms.Simulation.DissipativeStep.defect H K g h x y).v i| ≤ «δ»`

### `PhyslibColdAtoms.Simulation.DissipativeStep.energy_change`

**Exact dissipation.** The decrease in energy equals the step length times the power.
This holds even for a nonlinear response or an attractive interaction.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.energy_change.{u_1} {ι : Type u_1} [Fintype ι]
  {H : ι → ι → ℝ} {K : (ι → ℝ) → ι → ℝ} {g h : ℝ}
  {x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι}
  (symm : ∀ (i j : ι), H i j = H j i)
  (s : PhyslibColdAtoms.Simulation.DissipativeStep.IsStep H K g h x y) :
  PhyslibColdAtoms.Simulation.DissipativeStep.energy H g y -
      PhyslibColdAtoms.Simulation.DissipativeStep.energy H g x =
    -h *
      PhyslibColdAtoms.Simulation.DissipativeStep.work K
        (PhyslibColdAtoms.Simulation.DissipativeStep.rate H x y)
```

Hypotheses:

- `symm : ∀ (i j : ι), H i j = H j i`
- `s : PhyslibColdAtoms.Simulation.DissipativeStep.IsStep H K g h x y`

### `PhyslibColdAtoms.Simulation.DissipativeStep.energy_le`

**No energy growth for a positive response.** There is no upper bound on the step
length in this implication. It presupposes a solution of the step.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.energy_le.{u_1} {ι : Type u_1} [Fintype ι]
  {H : ι → ι → ℝ} {K : (ι → ℝ) → ι → ℝ} {g h : ℝ}
  {x y : PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι}
  (symm : ∀ (i j : ι), H i j = H j i)
  (pos : ∀ (q : ι → ℝ), 0 ≤ PhyslibColdAtoms.Simulation.DissipativeStep.work K q) (hh : 0 ≤ h)
  (s : PhyslibColdAtoms.Simulation.DissipativeStep.IsStep H K g h x y) :
  PhyslibColdAtoms.Simulation.DissipativeStep.energy H g y ≤
    PhyslibColdAtoms.Simulation.DissipativeStep.energy H g x
```

Hypotheses:

- `symm : ∀ (i j : ι), H i j = H j i`
- `pos : ∀ (q : ι → ℝ), 0 ≤ PhyslibColdAtoms.Simulation.DissipativeStep.work K q`
- `hh : 0 ≤ h`
- `s : PhyslibColdAtoms.Simulation.DissipativeStep.IsStep H K g h x y`

### `PhyslibColdAtoms.Simulation.DissipativeStep.energy_account`

**Account over an arbitrary sequence of step lengths**, including steps where the power
vanishes.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.energy_account.{u_1} {ι : Type u_1} [Fintype ι]
  {H : ι → ι → ℝ} {K : (ι → ℝ) → ι → ℝ} {g : ℝ} (symm : ∀ (i j : ι), H i j = H j i)
  (a : ℕ → PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) (dt : ℕ → ℝ) (N : ℕ)
  (steps :
    ∀ j < N, PhyslibColdAtoms.Simulation.DissipativeStep.IsStep H K g (dt j) (a j) (a (j + 1))) :
  PhyslibColdAtoms.Simulation.DissipativeStep.energy H g (a N) +
      ∑ j ∈ Finset.range N,
        dt j *
          PhyslibColdAtoms.Simulation.DissipativeStep.work K
            (PhyslibColdAtoms.Simulation.DissipativeStep.rate H (a j) (a (j + 1))) =
    PhyslibColdAtoms.Simulation.DissipativeStep.energy H g (a 0)
```

Hypotheses:

- `symm : ∀ (i j : ι), H i j = H j i`
- `steps : ∀ j < N, PhyslibColdAtoms.Simulation.DissipativeStep.IsStep H K g (dt j) (a j) (a (j + 1))`

### `PhyslibColdAtoms.Simulation.DissipativeStep.energy_account_error`

**Cumulative error in the energy account.** Each step may have a different length and
solve tolerance. The sum weights that tolerance by the energy sensitivity of the actual step.
This bounds the error in the balance, not the distance from an exact trajectory.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.energy_account_error.{u_1} {ι : Type u_1} [Fintype ι]
  {H : ι → ι → ℝ} {K : (ι → ℝ) → ι → ℝ} {g : ℝ} (symm : ∀ (i j : ι), H i j = H j i)
  (a : ℕ → PhyslibColdAtoms.Simulation.DissipativeStep.SiteField ι) (dt «δ» : ℕ → ℝ) (N : ℕ)
  (hu :
    ∀ j < N,
      ∀ (i : ι),
        |(PhyslibColdAtoms.Simulation.DissipativeStep.defect H K g (dt j) (a j) (a (j + 1))).u i| ≤
          «δ» j)
  (hv :
    ∀ j < N,
      ∀ (i : ι),
        |(PhyslibColdAtoms.Simulation.DissipativeStep.defect H K g (dt j) (a j) (a (j + 1))).v i| ≤
          «δ» j) :
  |PhyslibColdAtoms.Simulation.DissipativeStep.energy H g (a N) -
          PhyslibColdAtoms.Simulation.DissipativeStep.energy H g (a 0) +
        ∑ j ∈ Finset.range N,
          dt j *
            PhyslibColdAtoms.Simulation.DissipativeStep.work K
              (PhyslibColdAtoms.Simulation.DissipativeStep.rate H (a j) (a (j + 1)))| ≤
    ∑ j ∈ Finset.range N,
      «δ» j * PhyslibColdAtoms.Simulation.DissipativeStep.sensitivity H g (a j) (a (j + 1))
```

Hypotheses:

- `symm : ∀ (i j : ι), H i j = H j i`
- `hu : ∀ j < N, ∀ (i : ι), |(PhyslibColdAtoms.Simulation.DissipativeStep.defect H K g (dt j) (a j) (a (j + 1))).u i| ≤ «δ» j`
- `hv : ∀ j < N, ∀ (i : ι), |(PhyslibColdAtoms.Simulation.DissipativeStep.defect H K g (dt j) (a j) (a (j + 1))).v i| ≤ «δ» j`

### `PhyslibColdAtoms.Simulation.DissipativeStep.local_work`

A response with independent nonnegative strengths at each site dissipates energy.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.local_work.{u_1} {ι : Type u_1} [Fintype ι] (k : ι → ℝ)
  (hk : ∀ (i : ι), 0 ≤ k i) (q : ι → ℝ) :
  0 ≤ PhyslibColdAtoms.Simulation.DissipativeStep.work (fun v i => k i * v i) q
```

Hypotheses:

- `hk : ∀ (i : ι), 0 ≤ k i`

### `PhyslibColdAtoms.Simulation.DissipativeStep.filtered`

First project onto channels `B`, multiply by strengths `d` and apply the transpose.
The filters need not be square or orthogonal.

```lean
def PhyslibColdAtoms.Simulation.DissipativeStep.filtered.{u_1, u_2} {ι : Type u_1} {σ : Type u_2}
  [Fintype ι] [Fintype σ] (B : σ → ι → ℝ) (d : σ → ℝ) (q : ι → ℝ) (i : ι) : ℝ
```

Definition:

```lean
def filtered (B : σ → ι → ℝ) (d : σ → ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  ∑ k, B k i * (d k * act B q k)
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.filtered_work`

A nonlocal kernel `Bᵀ diag(d) B` loses power in the measured channels alone.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.filtered_work.{u_1, u_2} {ι : Type u_1} {σ : Type u_2}
  [Fintype ι] [Fintype σ] (B : σ → ι → ℝ) (d : σ → ℝ) (q : ι → ℝ) :
  PhyslibColdAtoms.Simulation.DissipativeStep.work
      (PhyslibColdAtoms.Simulation.DissipativeStep.filtered B d) q =
    ∑ k, d k * PhyslibColdAtoms.Simulation.DissipativeStep.act B q k ^ 2
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.filtered_nonneg`

Positivity for filtered responses, including filters with mixed signs.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.filtered_nonneg.{u_1, u_2} {ι : Type u_1} {σ : Type u_2}
  [Fintype ι] [Fintype σ] (B : σ → ι → ℝ) (d : σ → ℝ) (hd : ∀ (k : σ), 0 ≤ d k) (q : ι → ℝ) :
  0 ≤
    PhyslibColdAtoms.Simulation.DissipativeStep.work
      (PhyslibColdAtoms.Simulation.DissipativeStep.filtered B d) q
```

Hypotheses:

- `hd : ∀ (k : σ), 0 ≤ d k`

## A two-site example with genuine dissipation

### `PhyslibColdAtoms.Simulation.DissipativeStep.two_sites`

A repulsive cubic interaction, a nonconstant trap and a unit step.
One site gains two atoms, the other loses two, and the field loses eight units of energy.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.two_sites :
  ∃ H x y,
    (∀ (i j : Bool), H i j = H j i) ∧
      PhyslibColdAtoms.Simulation.DissipativeStep.IsStep H id 4 1 x y ∧
        PhyslibColdAtoms.Simulation.DissipativeStep.density y false -
              PhyslibColdAtoms.Simulation.DissipativeStep.density x false =
            2 ∧
          PhyslibColdAtoms.Simulation.DissipativeStep.density y true -
                PhyslibColdAtoms.Simulation.DissipativeStep.density x true =
              -2 ∧
            PhyslibColdAtoms.Simulation.DissipativeStep.energy H 4 y -
                PhyslibColdAtoms.Simulation.DissipativeStep.energy H 4 x =
              -8
```

## Accuracy on one damped mode

For `c' = λ c` write `z = h λ` for the change in the exponent in a step. The midpoint
equation is `c₁ - c₀ = z (c₀ + c₁)/2`. A nonpositive real part gives stability even for
very long steps, but the error can be large.

### `PhyslibColdAtoms.Simulation.DissipativeStep.mode`

Amplification factor of the implicit midpoint rule on a linear mode.

```lean
def PhyslibColdAtoms.Simulation.DissipativeStep.mode (z : ℂ) : ℂ
```

Definition:

```lean
def mode (z : ℂ) : ℂ := (2 + z) / (2 - z)
```

### `PhyslibColdAtoms.Simulation.DissipativeStep.mode_iff`

On a damped or oscillating mode the implicit equation has exactly this solution.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.mode_iff {z : ℂ} (hz : z.re ≤ 0) (a b : ℂ) :
  b - a = z * (a + b) / 2 ↔ b = PhyslibColdAtoms.Simulation.DissipativeStep.mode z * a
```

Hypotheses:

- `hz : z.re ≤ 0`

### `PhyslibColdAtoms.Simulation.DissipativeStep.mode_loss`

Fraction of squared amplitude lost per step. It is zero for a pure oscillation,
and can also be very small when a damping rate is poorly resolved by the step.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.mode_loss {z : ℂ} (hz : z.re ≤ 0) :
  1 - ‖PhyslibColdAtoms.Simulation.DissipativeStep.mode z‖ ^ 2 = -8 * z.re / ‖2 - z‖ ^ 2
```

Hypotheses:

- `hz : z.re ≤ 0`

### `PhyslibColdAtoms.Simulation.DissipativeStep.mode_stable`

**Stability in the closed left half-plane.**

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.mode_stable {z : ℂ} (hz : z.re ≤ 0) :
  ‖PhyslibColdAtoms.Simulation.DissipativeStep.mode z‖ ≤ 1
```

Hypotheses:

- `hz : z.re ≤ 0`

### `PhyslibColdAtoms.Simulation.DissipativeStep.mode_local_error`

A cubic one-step error bound. The two terms come from the remainders of the
rational step and the exponential after the quadratic term.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.mode_local_error {z : ℂ} (hz : z.re ≤ 0) :
  ‖PhyslibColdAtoms.Simulation.DissipativeStep.mode z - Complex.exp z‖ ≤
    ‖z‖ ^ 3 * (1 / 4 + Real.exp ‖z‖ / 6)
```

Hypotheses:

- `hz : z.re ≤ 0`

### `PhyslibColdAtoms.Simulation.DissipativeStep.mode_error`

**Global error for fixed total exponent** `z = λ T`. The bound is proportional to
`1/n²` for `n` equal steps and includes undamped oscillations.

```lean
theorem PhyslibColdAtoms.Simulation.DissipativeStep.mode_error {z : ℂ} (hz : z.re ≤ 0) {n : ℕ}
  (hn : n ≠ 0) :
  ‖PhyslibColdAtoms.Simulation.DissipativeStep.mode (z / ↑n) ^ n - Complex.exp z‖ ≤
    ‖z‖ ^ 3 / ↑n ^ 2 * (1 / 4 + Real.exp ‖z‖ / 6)
```

Hypotheses:

- `hz : z.re ≤ 0`
- `hn : n ≠ 0`
