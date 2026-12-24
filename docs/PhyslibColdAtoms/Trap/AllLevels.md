# The product waves are all the levels of the trap

Module `PhyslibColdAtoms.Trap.AllLevels`, source [`PhyslibColdAtoms/Trap/AllLevels.lean`](../../../PhyslibColdAtoms/Trap/AllLevels.lean).

## Overview

`Trap/Levels` shows that products of one-dimensional levels are stationary states of an anisotropic
harmonic trap. Here it is shown that there are no others.

The only condition on a stationary state `ψ` is that it is square integrable. Nothing is asked of its
slope, and the equation is only needed against smooth test functions `φ` that vanish outside a
bounded region: `∫ (Hφ) ψ = E ∫ φ ψ`. For this the test functions are product waves cut off at a
distance `k → ∞`.

## Key results

* `integral_wave_eq_zero` : a square-integrable weak solution with energy `E` is orthogonal to every
  product wave with another energy.
* `weak_solution_eq`, `exists_energy_eq` : so it is a finite sum of the product waves with energy
  `E`, and if it is not zero then `E = ∑ (nᵢ + 1/2) ħωᵢ` for some `n`.
* `isWeakSolution_of_tise` : a twice differentiable solution of `Hψ = Eψ` is a weak solution.
* `stationary`, `finrank_stationary` : the twice differentiable square-integrable solutions of
  `Hψ = Eψ` form a space whose dimension is the number of `n` with energy `E`.
* `numLevels_eq_sum_finrank` : so `numLevels E` counts every level up to `E` with its multiplicity.

## A. Cutting off a wave at a large distance

### `PhyslibColdAtoms.cutoff`

The cut-off at distance about `k`.

```lean
def PhyslibColdAtoms.cutoff (k : ℕ) (y : ℝ) : ℂ
```

Definition:

```lean
noncomputable def cutoff (k : ℕ) (y : ℝ) : ℂ := bumpC (((k : ℝ) + 1)⁻¹ * y)
```

### `PhyslibColdAtoms.contDiff_cutoff`

```lean
theorem PhyslibColdAtoms.contDiff_cutoff (k : ℕ) : ContDiff ℝ (↑⊤) (PhyslibColdAtoms.cutoff k)
```

### `PhyslibColdAtoms.hasCompactSupport_cutoff`

```lean
theorem PhyslibColdAtoms.hasCompactSupport_cutoff (k : ℕ) : HasCompactSupport (PhyslibColdAtoms.cutoff k)
```

### `PhyslibColdAtoms.norm_cutoff_le`

```lean
theorem PhyslibColdAtoms.norm_cutoff_le (k : ℕ) (y : ℝ) : ‖PhyslibColdAtoms.cutoff k y‖ ≤ 1
```

### `PhyslibColdAtoms.tendsto_cutoff`

```lean
theorem PhyslibColdAtoms.tendsto_cutoff (y : ℝ) :
  Filter.Tendsto (fun k => PhyslibColdAtoms.cutoff k y) Filter.atTop (nhds 1)
```

### `PhyslibColdAtoms.exists_cutoff_bound`

The slope and curvature of the cut-off are at most `C / (k + 1)`.

```lean
theorem PhyslibColdAtoms.exists_cutoff_bound :
  ∃ C,
    0 ≤ C ∧
      ∀ (k : ℕ) (y : ℝ),
        ‖deriv (PhyslibColdAtoms.cutoff k) y‖ ≤ (↑k + 1)⁻¹ * C ∧
          ‖deriv (deriv (PhyslibColdAtoms.cutoff k)) y‖ ≤ (↑k + 1)⁻¹ * C
```

## B. The one-dimensional levels

### `PhyslibColdAtoms.contDiff_eigenfunction`

```lean
theorem PhyslibColdAtoms.contDiff_eigenfunction (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
  (n : ℕ) : ContDiff ℝ (↑⊤) (Q.eigenfunction n)
```

### `PhyslibColdAtoms.memLp_deriv_eigenfunction`

```lean
theorem PhyslibColdAtoms.memLp_deriv_eigenfunction (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
  (n : ℕ) : MeasureTheory.MemLp (deriv (Q.eigenfunction n)) 2 MeasureTheory.volume
```

### `PhyslibColdAtoms.leftover`

What is left over when the Hamiltonian acts on a level that has been cut off.

```lean
def PhyslibColdAtoms.leftover (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (k n : ℕ) (y : ℝ) :
  ℂ
```

Definition:

```lean
noncomputable def leftover (k n : ℕ) (y : ℝ) : ℂ :=
  (ℏ : ℂ) ^ 2 / (2 * Q.m) * (2 * deriv (cutoff k) y * deriv (Q.eigenfunction n) y +
    deriv (deriv (cutoff k)) y * Q.eigenfunction n y)
```

### `PhyslibColdAtoms.schrodinger_cutoff`

```lean
theorem PhyslibColdAtoms.schrodinger_cutoff (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (k n : ℕ)
  (y : ℝ) :
  Q.schrodingerOperator (fun y => PhyslibColdAtoms.cutoff k y * Q.eigenfunction n y) y =
    ↑(Q.eigenValue n) * (PhyslibColdAtoms.cutoff k y * Q.eigenfunction n y) -
      PhyslibColdAtoms.leftover Q k n y
```

### `PhyslibColdAtoms.continuous_leftover`

```lean
theorem PhyslibColdAtoms.continuous_leftover (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
  (k n : ℕ) : Continuous (PhyslibColdAtoms.leftover Q k n)
```

### `PhyslibColdAtoms.hasCompactSupport_leftover`

```lean
theorem PhyslibColdAtoms.hasCompactSupport_leftover (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
  (k n : ℕ) : HasCompactSupport (PhyslibColdAtoms.leftover Q k n)
```

### `PhyslibColdAtoms.leftoverBound`

A square-integrable function above every `(k + 1) · leftover`.

```lean
def PhyslibColdAtoms.leftoverBound (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (C : ℝ)
  (n : ℕ) (y : ℝ) : ℂ
```

Definition:

```lean
noncomputable def leftoverBound (C : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  ((ℏ ^ 2 / (2 * Q.m) * C : ℝ) : ℂ) *
    (2 * (‖deriv (Q.eigenfunction n) y‖ : ℂ) + (‖Q.eigenfunction n y‖ : ℂ))
```

### `PhyslibColdAtoms.memLp_leftoverBound`

```lean
theorem PhyslibColdAtoms.memLp_leftoverBound (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (C : ℝ)
  (n : ℕ) : MeasureTheory.MemLp (PhyslibColdAtoms.leftoverBound Q C n) 2 MeasureTheory.volume
```

### `PhyslibColdAtoms.norm_leftoverBound`

```lean
theorem PhyslibColdAtoms.norm_leftoverBound (Q : QuantumMechanics.OneDimension.HarmonicOscillator) {C : ℝ}
  (hC : 0 ≤ C) (n : ℕ) (y : ℝ) :
  ‖PhyslibColdAtoms.leftoverBound Q C n y‖ =
    ↑Constants.ℏ ^ 2 / (2 * Q.m) * C * (2 * ‖deriv (Q.eigenfunction n) y‖ + ‖Q.eigenfunction n y‖)
```

Hypotheses:

- `hC : 0 ≤ C`

### `PhyslibColdAtoms.norm_leftover_le`

```lean
theorem PhyslibColdAtoms.norm_leftover_le (Q : QuantumMechanics.OneDimension.HarmonicOscillator) {C : ℝ}
  (hC : 0 ≤ C)
  (hb :
    ∀ (k : ℕ) (y : ℝ),
      ‖deriv (PhyslibColdAtoms.cutoff k) y‖ ≤ (↑k + 1)⁻¹ * C ∧
        ‖deriv (deriv (PhyslibColdAtoms.cutoff k)) y‖ ≤ (↑k + 1)⁻¹ * C)
  (k n : ℕ) (y : ℝ) :
  ‖PhyslibColdAtoms.leftover Q k n y‖ ≤ (↑k + 1)⁻¹ * ‖PhyslibColdAtoms.leftoverBound Q C n y‖
```

Hypotheses:

- `hC : 0 ≤ C`
- `hb : ∀ (k : ℕ) (y : ℝ), ‖deriv (PhyslibColdAtoms.cutoff k) y‖ ≤ (↑k + 1)⁻¹ * C ∧ ‖deriv (deriv (PhyslibColdAtoms.cutoff k)) y‖ ≤ (↑k + 1)⁻¹ * C`

## C. Weak solutions

### `PhyslibColdAtoms.HarmonicTrap.hamiltonian_prod`

The Hamiltonian acts on a product axis by axis.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.hamiltonian_prod {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (u : Fin d → ℝ → ℂ) (x : Fin d → ℝ) :
  T.hamiltonian (fun x => ∏ i, u i (x i)) x =
    ∑ i, (∏ j ∈ Finset.univ.erase i, u j (x j)) * (T.axis i).schrodingerOperator (u i) (x i)
```

### `PhyslibColdAtoms.HarmonicTrap.IsWeakSolution`

`Hψ = Eψ` tested against smooth functions of compact support, with `H` moved onto the test
function. Nothing is assumed about derivatives of `ψ`.

```lean
def PhyslibColdAtoms.HarmonicTrap.IsWeakSolution {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (E : ℝ)
  (ψ : (Fin d → ℝ) → ℂ) : Prop
```

Definition:

```lean
def IsWeakSolution (E : ℝ) (ψ : (Fin d → ℝ) → ℂ) : Prop :=
  ∀ φ : (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, T.hamiltonian φ x * ψ x = E * ∫ x, φ x * ψ x
```

### `PhyslibColdAtoms.HarmonicTrap.memLp_wave`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.memLp_wave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) : MeasureTheory.MemLp (T.wave n) 2 MeasureTheory.volume
```

### `PhyslibColdAtoms.HarmonicTrap.cutWave`

The product wave cut off at distance about `k`.

```lean
def PhyslibColdAtoms.HarmonicTrap.cutWave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (n : Fin d → ℕ)
  (k : ℕ) (x : Fin d → ℝ) : ℂ
```

Definition:

```lean
noncomputable def cutWave (n : Fin d → ℕ) (k : ℕ) (x : Fin d → ℝ) : ℂ :=
  ∏ i, (cutoff k (x i) * (T.axis i).eigenfunction (n i) (x i))
```

### `PhyslibColdAtoms.HarmonicTrap.rest`

What is left over from `(H - E) ` on the cut-off product wave, from axis `i`.

```lean
def PhyslibColdAtoms.HarmonicTrap.rest {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (n : Fin d → ℕ)
  (k : ℕ) (i : Fin d) (x : Fin d → ℝ) : ℂ
```

Definition:

```lean
noncomputable def rest (n : Fin d → ℕ) (k : ℕ) (i : Fin d) (x : Fin d → ℝ) : ℂ :=
  (∏ j ∈ univ.erase i, (cutoff k (x j) * (T.axis j).eigenfunction (n j) (x j))) *
    leftover (T.axis i) k (n i) (x i)
```

### `PhyslibColdAtoms.HarmonicTrap.hamiltonian_cutWave`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.hamiltonian_cutWave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (k : ℕ) (x : Fin d → ℝ) :
  T.hamiltonian (T.cutWave n k) x = ↑(T.energy n) * T.cutWave n k x - ∑ i, T.rest n k i x
```

### `PhyslibColdAtoms.HarmonicTrap.contDiff_cutWave`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.contDiff_cutWave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (k : ℕ) : ContDiff ℝ (↑⊤) (T.cutWave n k)
```

### `PhyslibColdAtoms.HarmonicTrap.hasCompactSupport_cutWave`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.hasCompactSupport_cutWave {d : ℕ}
  (T : PhyslibColdAtoms.HarmonicTrap d) (n : Fin d → ℕ) (k : ℕ) : HasCompactSupport (T.cutWave n k)
```

### `PhyslibColdAtoms.HarmonicTrap.norm_cutWave_le`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.norm_cutWave_le {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (k : ℕ) (x : Fin d → ℝ) : ‖T.cutWave n k x‖ ≤ ‖T.wave n x‖
```

### `PhyslibColdAtoms.HarmonicTrap.integral_wave_eq_zero`

**Different energies are orthogonal.** A square-integrable weak solution with energy `E` has no
overlap with a product wave of another energy.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.integral_wave_eq_zero {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {E : ℝ} {ψ : (Fin d → ℝ) → ℂ} (hψ : MeasureTheory.MemLp ψ 2 MeasureTheory.volume)
  (hw : T.IsWeakSolution E ψ) {n : Fin d → ℕ} (hE : E ≠ T.energy n) :
  ∫ (x : Fin d → ℝ), T.wave n x * ψ x = 0
```

Hypotheses:

- `hψ : MeasureTheory.MemLp ψ 2 MeasureTheory.volume`
- `hw : T.IsWeakSolution E ψ`
- `hE : E ≠ T.energy n`

### `PhyslibColdAtoms.HarmonicTrap.finite_energy_le`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.finite_energy_le {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (E : ℝ) : {n | T.energy n ≤ E}.Finite
```

### `PhyslibColdAtoms.HarmonicTrap.finite_energy_eq`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.finite_energy_eq {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (E : ℝ) : {n | T.energy n = E}.Finite
```

### `PhyslibColdAtoms.HarmonicTrap.shell`

The labels `n` with energy exactly `E`.

```lean
def PhyslibColdAtoms.HarmonicTrap.shell {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (E : ℝ) :
  Finset (Fin d → ℕ)
```

Definition:

```lean
noncomputable def shell : Finset (Fin d → ℕ) := (T.finite_energy_eq E).toFinset
```

### `PhyslibColdAtoms.HarmonicTrap.mem_shell`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.mem_shell {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (E : ℝ)
  {n : Fin d → ℕ} : n ∈ T.shell E ↔ T.energy n = E
```

### `PhyslibColdAtoms.HarmonicTrap.integral_wave_mul_wave`

The product waves are orthonormal.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.integral_wave_mul_wave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n p : Fin d → ℕ) : ∫ (x : Fin d → ℝ), T.wave n x * T.wave p x = if n = p then 1 else 0
```

### `PhyslibColdAtoms.HarmonicTrap.integral_wave_mul_sum`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.integral_wave_mul_sum {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (c : (Fin d → ℕ) → ℂ) (s : Finset (Fin d → ℕ)) (k : Fin d → ℕ) :
  ∫ (x : Fin d → ℝ), T.wave k x * ∑ n ∈ s, c n * T.wave n x = if k ∈ s then c k else 0
```

### `PhyslibColdAtoms.HarmonicTrap.memLp_sum`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.memLp_sum {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (c : (Fin d → ℕ) → ℂ) (s : Finset (Fin d → ℕ)) :
  MeasureTheory.MemLp (fun x => ∑ n ∈ s, c n * T.wave n x) 2 MeasureTheory.volume
```

### `PhyslibColdAtoms.HarmonicTrap.weak_solution_eq`

**The product waves are all the levels.** A square-integrable weak solution with energy `E` is
the sum of its components along the product waves with that energy.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.weak_solution_eq {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d} {E : ℝ}
  {ψ : (Fin d → ℝ) → ℂ} (hψ : MeasureTheory.MemLp ψ 2 MeasureTheory.volume)
  (hw : T.IsWeakSolution E ψ) :
  ψ =ᵐ[MeasureTheory.volume] fun x =>
    ∑ n ∈ T.shell E, (∫ (y : Fin d → ℝ), T.wave n y * ψ y) * T.wave n x
```

Hypotheses:

- `hψ : MeasureTheory.MemLp ψ 2 MeasureTheory.volume`
- `hw : T.IsWeakSolution E ψ`

### `PhyslibColdAtoms.HarmonicTrap.exists_energy_eq`

**No other energies**: a square-integrable weak solution that is not zero has
`E = ∑ (nᵢ + 1/2) ħωᵢ` for some `n`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.exists_energy_eq {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d} {E : ℝ}
  {ψ : (Fin d → ℝ) → ℂ} (hψ : MeasureTheory.MemLp ψ 2 MeasureTheory.volume)
  (hw : T.IsWeakSolution E ψ) (h0 : ¬ψ =ᵐ[MeasureTheory.volume] 0) : ∃ n, E = T.energy n
```

Hypotheses:

- `hψ : MeasureTheory.MemLp ψ 2 MeasureTheory.volume`
- `hw : T.IsWeakSolution E ψ`
- `h0 : ¬ψ =ᵐ[MeasureTheory.volume] 0`

## D. Twice differentiable solutions

### `PhyslibColdAtoms.HarmonicTrap.contDiff_partialD`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.contDiff_partialD {d : ℕ} {i : Fin d} {φ : (Fin d → ℝ) → ℂ}
  {m k : WithTop ℕ∞} (h : ContDiff ℝ k φ) (hm : m + 1 ≤ k) :
  ContDiff ℝ m (PhyslibColdAtoms.ManyAtoms.partialD i φ)
```

Hypotheses:

- `h : ContDiff ℝ k φ`
- `hm : m + 1 ≤ k`

### `PhyslibColdAtoms.HarmonicTrap.deriv_slice`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.deriv_slice {d : ℕ} {φ : (Fin d → ℝ) → ℂ} (h : Differentiable ℝ φ)
  (x : Fin d → ℝ) (i : Fin d) :
  (deriv fun y => φ (Function.update x i y)) = fun y =>
    PhyslibColdAtoms.ManyAtoms.partialD i φ (Function.update x i y)
```

Hypotheses:

- `h : Differentiable ℝ φ`

### `PhyslibColdAtoms.HarmonicTrap.hamiltonian_eq`

The Hamiltonian in terms of partial derivatives.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.hamiltonian_eq {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  {φ : (Fin d → ℝ) → ℂ} (h : ContDiff ℝ 2 φ) (x : Fin d → ℝ) :
  T.hamiltonian φ x =
    ∑ i,
      (-↑↑Constants.ℏ ^ 2 / (2 * ↑T.m) *
          PhyslibColdAtoms.ManyAtoms.partialD i (PhyslibColdAtoms.ManyAtoms.partialD i φ) x +
        1 / 2 * ↑T.m * ↑(T.ω i) ^ 2 * ↑(x i) ^ 2 * φ x)
```

Hypotheses:

- `h : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.HarmonicTrap.integral_hamiltonian_mul`

The Hamiltonian can be moved from a test function to a twice differentiable wave.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.integral_hamiltonian_mul {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  {ψ φ : (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hψ : ContDiff ℝ 2 ψ) :
  ∫ (x : Fin d → ℝ), T.hamiltonian φ x * ψ x = ∫ (x : Fin d → ℝ), φ x * T.hamiltonian ψ x
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`
- `hc : HasCompactSupport φ`
- `hψ : ContDiff ℝ 2 ψ`

### `PhyslibColdAtoms.HarmonicTrap.isWeakSolution_of_tise`

A twice differentiable solution of `Hψ = Eψ` is a weak solution.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.isWeakSolution_of_tise {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {E : ℝ} {ψ : (Fin d → ℝ) → ℂ} (hψ : ContDiff ℝ 2 ψ)
  (he : ∀ (x : Fin d → ℝ), T.hamiltonian ψ x = ↑E * ψ x) : T.IsWeakSolution E ψ
```

Hypotheses:

- `hψ : ContDiff ℝ 2 ψ`
- `he : ∀ (x : Fin d → ℝ), T.hamiltonian ψ x = ↑E * ψ x`

### `PhyslibColdAtoms.HarmonicTrap.stationary`

The stationary states with energy `E`: twice differentiable, square integrable, and
`Hψ = Eψ`.

```lean
def PhyslibColdAtoms.HarmonicTrap.stationary {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (E : ℝ) :
  Submodule ℂ ((Fin d → ℝ) → ℂ)
```

Definition:

```lean
noncomputable def stationary : Submodule ℂ ((Fin d → ℝ) → ℂ) where
  carrier := {ψ | ContDiff ℝ 2 ψ ∧ MemLp ψ 2 volume ∧ ∀ x, T.hamiltonian ψ x = E * ψ x}
  zero_mem' := by
    refine ⟨contDiff_const, MemLp.zero, fun x => ?_⟩
    rw [T.hamiltonian_eq (φ := 0) contDiff_const]
    have h : ∀ i, partialD i (0 : (Fin d → ℝ) → ℂ) = 0 := fun i => by
      funext y; simp [partialD]
    simp [h]
  add_mem' := by
    rintro f g ⟨f1, f2, f3⟩ ⟨g1, g2, g3⟩
    refine ⟨f1.add g1, f2.add g2, fun x => ?_⟩
    have h1 : ∀ i, partialD i (partialD i (f + g)) =
        partialD i (partialD i f) + partialD i (partialD i g) := fun i => by
      rw [partialD_add (f1.differentiable (by simp)) (g1.differentiable (by simp)),
        partialD_add ((contDiff_partialD (m := 1) f1 (by norm_num)).differentiable (by simp))
          ((contDiff_partialD (m := 1) g1 (by norm_num)).differentiable (by simp))]
    have h := congrArg₂ (· + ·) (f3 x) (g3 x)
    simp only [T.hamiltonian_eq f1, T.hamiltonian_eq g1, ← sum_add_distrib] at h
    rw [T.hamiltonian_eq (φ := f + g) (f1.add g1), Pi.add_apply, mul_add, ← h]
    refine sum_congr rfl fun i _ => ?_
    simp only [h1, Pi.add_apply]; ring
  smul_mem' := by
    rintro c f ⟨f1, f2, f3⟩
    refine ⟨f1.const_smul c, f2.const_smul c, fun x => ?_⟩
    have h1 : ∀ i, partialD i (partialD i (c • f)) = c • partialD i (partialD i f) := fun i => by
      rw [partialD_smul (f1.differentiable (by simp)),
        partialD_smul ((contDiff_partialD (m := 1) f1 (by norm_num)).differentiable (by simp))]
    have h := congrArg (c * ·) (f3 x)
    simp only [T.hamiltonian_eq f1, mul_sum] at h
    rw [T.hamiltonian_eq (φ := c • f) (f1.const_smul c), Pi.smul_apply, smul_eq_mul,
      mul_left_comm, ← h]
    refine sum_congr rfl fun i _ => ?_
    simp only [h1, Pi.smul_apply, smul_eq_mul]; ring
```

### `PhyslibColdAtoms.HarmonicTrap.mem_stationary`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.mem_stationary {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d} {E : ℝ}
  {ψ : (Fin d → ℝ) → ℂ} :
  ψ ∈ T.stationary E ↔
    ContDiff ℝ 2 ψ ∧
      MeasureTheory.MemLp ψ 2 MeasureTheory.volume ∧ ∀ (x : Fin d → ℝ), T.hamiltonian ψ x = ↑E * ψ x
```

### `PhyslibColdAtoms.HarmonicTrap.contDiff_wave`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.contDiff_wave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) : ContDiff ℝ (↑⊤) (T.wave n)
```

### `PhyslibColdAtoms.HarmonicTrap.wave_mem_stationary`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.wave_mem_stationary {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) : T.wave n ∈ T.stationary (T.energy n)
```

### `PhyslibColdAtoms.HarmonicTrap.stationary_eq`

**Every stationary state is a finite sum of product waves** of the same energy, at every
point.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.stationary_eq {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d} {E : ℝ}
  {ψ : (Fin d → ℝ) → ℂ} (h : ψ ∈ T.stationary E) :
  ψ = ∑ n ∈ T.shell E, (∫ (y : Fin d → ℝ), T.wave n y * ψ y) • T.wave n
```

Hypotheses:

- `h : ψ ∈ T.stationary E`

### `PhyslibColdAtoms.HarmonicTrap.linearIndependent_wave`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.linearIndependent_wave {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d} :
  LinearIndependent ℂ T.wave
```

### `PhyslibColdAtoms.HarmonicTrap.stationary_eq_span`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.stationary_eq_span {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {E : ℝ} : T.stationary E = Submodule.span ℂ (Set.range fun n => T.wave ↑n)
```

### `PhyslibColdAtoms.HarmonicTrap.finrank_stationary`

**Multiplicity**: the stationary states with energy `E` form a space whose dimension is the
number of labels `n` with `∑ (nᵢ + 1/2) ħωᵢ = E`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.finrank_stationary {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (E : ℝ) : Module.finrank ℂ ↥(T.stationary E) = {n | T.energy n = E}.ncard
```

### `PhyslibColdAtoms.HarmonicTrap.numLevels_eq_sum_finrank`

**`numLevels E` counts every level up to `E` with its multiplicity**: it is the sum over the
energies `e ≤ E` of the number of independent stationary states with energy `e`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.numLevels_eq_sum_finrank {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (E : ℝ) : T.numLevels E = ∑ᶠ (e : ℝ) (_ : e ∈ Set.Iic E), Module.finrank ℂ ↥(T.stationary e)
```
