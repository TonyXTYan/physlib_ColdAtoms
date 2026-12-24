# Quantum depletion: density, fraction and momentum tail

Module `PhyslibColdAtoms.Condensate.DepletedDensity`, source [`PhyslibColdAtoms/Condensate/DepletedDensity.lean`](../../../PhyslibColdAtoms/Condensate/DepletedDensity.lean).

## Overview

`Depletion` finds `v²` atoms with momentum `k` in a condensate at zero temperature. Here the wave number
is measured in units of `κ = √(m gn)/ħ`, `q = k/κ`. With `t = √(q² + 4) - q`,

  `v² = t²/(4q√(q² + 4))`, and `q²v²` is the derivative of `t³/24 - t/2`,

so `∫₀^∞ q²v² dq = 2/3`. The number of atoms outside the condensate per volume is therefore
`κ³/3π²`, which is `(8/3√π) √(na³)` times the density when `g = 4πħ²a/m`.

## Key results

* `vAmp_sq_eq` : `v²` in the variable `q`.
* `vAmp_sq_le`, `vAmp_sq_ge`, `tendsto_tail` : **the tail `v² → (κ/k)⁴`**, with error bounds that hold at
  every `k`.
* `tendsto_small` : `k v² → κ/2` for small `k`.
* `depletion_of_modes` : the sum over the momenta of a box, from the ground state of the Hamiltonian.
* `exists_state_depletion` : a state with these properties, for every finite set of momenta.
* `tendsto_partialDepletion`, `tendsto_boxDepletion` : first all momenta, then a large box: the density
  of atoms outside the condensate tends to `(m gn)^{3/2}/(3π²ħ³)`.
* `depletedDensity_eq`, `depletedFraction_le`, `le_depletedFraction`, `tendsto_depletedFraction` :
  **the depleted fraction `(8/3√π) √(na³)`**.

## What is assumed

The Hamiltonian of second order (`PairHamiltonian`), so the result is the first term for small `na³`. The
coupling `4πħ²a/m` is proved for two atoms in `Scattering`; that it may be used for the gas is a
hypothesis. In the Hamiltonian `n` is the density of the condensate; section D goes over to the density of
all atoms.

## A. The distribution in the variable `q = k/κ`

### `PhyslibColdAtoms.Depletion.root`

`√(q² + 4)`.

```lean
def PhyslibColdAtoms.Depletion.root (q : ℝ) : ℝ
```

Definition:

```lean
noncomputable def root (q : ℝ) : ℝ := √(q ^ 2 + 4)
```

### `PhyslibColdAtoms.Depletion.root_sq`

```lean
theorem PhyslibColdAtoms.Depletion.root_sq (q : ℝ) : PhyslibColdAtoms.Depletion.root q ^ 2 = q ^ 2 + 4
```

### `PhyslibColdAtoms.Depletion.root_pos`

```lean
theorem PhyslibColdAtoms.Depletion.root_pos (q : ℝ) : 0 < PhyslibColdAtoms.Depletion.root q
```

### `PhyslibColdAtoms.Depletion.lt_root`

```lean
theorem PhyslibColdAtoms.Depletion.lt_root (q : ℝ) : q < PhyslibColdAtoms.Depletion.root q
```

### `PhyslibColdAtoms.Depletion.shape`

`n(q) = t²/(4q√(q² + 4))`, `t = √(q² + 4) - q`.

```lean
def PhyslibColdAtoms.Depletion.shape (q : ℝ) : ℝ
```

Definition:

```lean
noncomputable def shape (q : ℝ) : ℝ := (root q - q) ^ 2 / (4 * q * root q)
```

### `PhyslibColdAtoms.Depletion.shape_nonneg`

```lean
theorem PhyslibColdAtoms.Depletion.shape_nonneg {q : ℝ} (hq : 0 < q) :
  0 ≤ PhyslibColdAtoms.Depletion.shape q
```

Hypotheses:

- `hq : 0 < q`

### `PhyslibColdAtoms.Depletion.shape_eq`

`n(q) = 4/(q s (q + s)²)`, `s = √(q² + 4)`: every factor below the line grows with `q`.

```lean
theorem PhyslibColdAtoms.Depletion.shape_eq {q : ℝ} (hq : 0 < q) :
  PhyslibColdAtoms.Depletion.shape q =
    4 / (q * PhyslibColdAtoms.Depletion.root q * (q + PhyslibColdAtoms.Depletion.root q) ^ 2)
```

Hypotheses:

- `hq : 0 < q`

### `PhyslibColdAtoms.Depletion.root_mono`

```lean
theorem PhyslibColdAtoms.Depletion.root_mono {p q : ℝ} (hp : 0 < p) (h : p ≤ q) :
  PhyslibColdAtoms.Depletion.root p ≤ PhyslibColdAtoms.Depletion.root q
```

Hypotheses:

- `hp : 0 < p`
- `h : p ≤ q`

### `PhyslibColdAtoms.Depletion.shape_antitone`

```lean
theorem PhyslibColdAtoms.Depletion.shape_antitone : AntitoneOn PhyslibColdAtoms.Depletion.shape (Set.Ioi 0)
```

### `PhyslibColdAtoms.Depletion.continuous_root`

```lean
theorem PhyslibColdAtoms.Depletion.continuous_root : Continuous PhyslibColdAtoms.Depletion.root
```

### `PhyslibColdAtoms.Depletion.continuousOn_shape`

```lean
theorem PhyslibColdAtoms.Depletion.continuousOn_shape :
  ContinuousOn PhyslibColdAtoms.Depletion.shape (Set.Ioi 0)
```

### `PhyslibColdAtoms.Depletion.shape_le`

`n(q) ≤ 1/q⁴`.

```lean
theorem PhyslibColdAtoms.Depletion.shape_le {q : ℝ} (hq : 0 < q) :
  PhyslibColdAtoms.Depletion.shape q ≤ 1 / q ^ 4
```

Hypotheses:

- `hq : 0 < q`

### `PhyslibColdAtoms.Depletion.shape_ge`

`1/q⁴ - 4/q⁶ ≤ n(q)`.

```lean
theorem PhyslibColdAtoms.Depletion.shape_ge {q : ℝ} (hq : 0 < q) :
  1 / q ^ 4 - 4 / q ^ 6 ≤ PhyslibColdAtoms.Depletion.shape q
```

Hypotheses:

- `hq : 0 < q`

### The integral

### `PhyslibColdAtoms.Depletion.primitive`

`t³/24 - t/2`.

```lean
def PhyslibColdAtoms.Depletion.primitive (q : ℝ) : ℝ
```

Definition:

```lean
noncomputable def primitive (q : ℝ) : ℝ := (root q - q) ^ 3 / 24 - (root q - q) / 2
```

### `PhyslibColdAtoms.Depletion.hasDerivAt_root`

```lean
theorem PhyslibColdAtoms.Depletion.hasDerivAt_root (q : ℝ) :
  HasDerivAt PhyslibColdAtoms.Depletion.root (q / PhyslibColdAtoms.Depletion.root q) q
```

### `PhyslibColdAtoms.Depletion.hasDerivAt_primitive`

```lean
theorem PhyslibColdAtoms.Depletion.hasDerivAt_primitive (q : ℝ) :
  HasDerivAt PhyslibColdAtoms.Depletion.primitive
    (q * (PhyslibColdAtoms.Depletion.root q - q) ^ 2 / (4 * PhyslibColdAtoms.Depletion.root q)) q
```

### `PhyslibColdAtoms.Depletion.tendsto_root_sub`

```lean
theorem PhyslibColdAtoms.Depletion.tendsto_root_sub :
  Filter.Tendsto (fun q => PhyslibColdAtoms.Depletion.root q - q) Filter.atTop (nhds 0)
```

### `PhyslibColdAtoms.Depletion.tendsto_primitive`

```lean
theorem PhyslibColdAtoms.Depletion.tendsto_primitive :
  Filter.Tendsto PhyslibColdAtoms.Depletion.primitive Filter.atTop (nhds 0)
```

### `PhyslibColdAtoms.Depletion.primitive_zero`

```lean
theorem PhyslibColdAtoms.Depletion.primitive_zero : PhyslibColdAtoms.Depletion.primitive 0 = -(2 / 3)
```

### `PhyslibColdAtoms.Depletion.sq_mul_shape`

```lean
theorem PhyslibColdAtoms.Depletion.sq_mul_shape {q : ℝ} (hq : 0 < q) :
  q ^ 2 * PhyslibColdAtoms.Depletion.shape q =
    q * (PhyslibColdAtoms.Depletion.root q - q) ^ 2 / (4 * PhyslibColdAtoms.Depletion.root q)
```

Hypotheses:

- `hq : 0 < q`

### `PhyslibColdAtoms.Depletion.integrableOn_sq_mul_shape`

```lean
theorem PhyslibColdAtoms.Depletion.integrableOn_sq_mul_shape :
  MeasureTheory.IntegrableOn (fun q => q ^ 2 * PhyslibColdAtoms.Depletion.shape q) (Set.Ioi 0)
    MeasureTheory.volume
```

### `PhyslibColdAtoms.Depletion.integral_sq_mul_shape`

`∫₀^∞ q² n(q) dq = 2/3`.

```lean
theorem PhyslibColdAtoms.Depletion.integral_sq_mul_shape :
  ∫ (q : ℝ) in Set.Ioi 0, q ^ 2 * PhyslibColdAtoms.Depletion.shape q = 2 / 3
```

## B. Back to the wave number

### `PhyslibColdAtoms.Depletion.kappa`

The wave number `κ = √(m gn)/ħ` at which kinetic and interaction energy are comparable.

```lean
def PhyslibColdAtoms.Depletion.kappa (m G : ℝ) : ℝ
```

Definition:

```lean
noncomputable def kappa (m G : ℝ) : ℝ := √(m * G) / ℏ
```

### `PhyslibColdAtoms.Depletion.kappa_pos`

```lean
theorem PhyslibColdAtoms.Depletion.kappa_pos {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  0 < PhyslibColdAtoms.Depletion.kappa m G
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Depletion.kappa_sq`

```lean
theorem PhyslibColdAtoms.Depletion.kappa_sq {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  PhyslibColdAtoms.Depletion.kappa m G ^ 2 = m * G / ↑Constants.ℏ ^ 2
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Depletion.kinetic_kappa`

```lean
theorem PhyslibColdAtoms.Depletion.kinetic_kappa {m G : ℝ} (hm : 0 < m) (hG : 0 < G) (q : ℝ) :
  PhyslibColdAtoms.Bogoliubov.kinetic m (PhyslibColdAtoms.Depletion.kappa m G * q) = G * q ^ 2 / 2
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Depletion.energy_kappa`

```lean
theorem PhyslibColdAtoms.Depletion.energy_kappa {m G : ℝ} (hm : 0 < m) (hG : 0 < G) {q : ℝ} (hq : 0 < q) :
  PhyslibColdAtoms.Bogoliubov.energy m G (PhyslibColdAtoms.Depletion.kappa m G * q) =
    G * q * PhyslibColdAtoms.Depletion.root q / 2
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`
- `hq : 0 < q`

### `PhyslibColdAtoms.Depletion.vAmp_sq_eq`

**The momentum distribution** in the variable `q = k/κ`.

```lean
theorem PhyslibColdAtoms.Depletion.vAmp_sq_eq {m G : ℝ} (hm : 0 < m) (hG : 0 < G) {k : ℝ} (hk : 0 < k) :
  PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2 =
    PhyslibColdAtoms.Depletion.shape (k / PhyslibColdAtoms.Depletion.kappa m G)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`
- `hk : 0 < k`

### `PhyslibColdAtoms.Depletion.vAmp_sq_le`

**Upper bound of the tail**: `v² ≤ (κ/k)⁴` at every `k`.

```lean
theorem PhyslibColdAtoms.Depletion.vAmp_sq_le {m G : ℝ} (hm : 0 < m) (hG : 0 < G) {k : ℝ} (hk : 0 < k) :
  PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2 ≤ PhyslibColdAtoms.Depletion.kappa m G ^ 4 / k ^ 4
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`
- `hk : 0 < k`

### `PhyslibColdAtoms.Depletion.vAmp_sq_ge`

**Lower bound of the tail**: `(κ/k)⁴(1 - 4(κ/k)²) ≤ v²`.

```lean
theorem PhyslibColdAtoms.Depletion.vAmp_sq_ge {m G : ℝ} (hm : 0 < m) (hG : 0 < G) {k : ℝ} (hk : 0 < k) :
  PhyslibColdAtoms.Depletion.kappa m G ^ 4 / k ^ 4 *
      (1 - 4 * (PhyslibColdAtoms.Depletion.kappa m G / k) ^ 2) ≤
    PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`
- `hk : 0 < k`

### `PhyslibColdAtoms.Depletion.tendsto_tail`

**The tail of the momentum distribution**: `k⁴v² → κ⁴ = (m gn/ħ²)²`.

```lean
theorem PhyslibColdAtoms.Depletion.tendsto_tail {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  Filter.Tendsto (fun k => k ^ 4 * PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2) Filter.atTop
    (nhds ((m * G / ↑Constants.ℏ ^ 2) ^ 2))
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Depletion.tendsto_small`

**Long waves** hold many atoms: `k v² → κ/2`, that is `v² ≈ mc/2ħk`.

```lean
theorem PhyslibColdAtoms.Depletion.tendsto_small {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  Filter.Tendsto (fun k => k * PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (PhyslibColdAtoms.Depletion.kappa m G / 2))
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Depletion.vAmp_sq_nonneg`

```lean
theorem PhyslibColdAtoms.Depletion.vAmp_sq_nonneg {m G : ℝ} (k : ℝ) :
  0 ≤ PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2
```

### `PhyslibColdAtoms.Depletion.vAmp_sq_antitone`

```lean
theorem PhyslibColdAtoms.Depletion.vAmp_sq_antitone {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  AntitoneOn (fun k => PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2) (Set.Ioi 0)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Depletion.vAmp_sq_continuousOn`

```lean
theorem PhyslibColdAtoms.Depletion.vAmp_sq_continuousOn {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  ContinuousOn (fun k => PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2) (Set.Ioi 0)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Depletion.integral_sq_mul_vAmp_sq`

```lean
theorem PhyslibColdAtoms.Depletion.integral_sq_mul_vAmp_sq {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  MeasureTheory.IntegrableOn (fun k => k ^ 2 * PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2)
      (Set.Ioi 0) MeasureTheory.volume ∧
    ∫ (k : ℝ) in Set.Ioi 0, k ^ 2 * PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2 =
      2 / 3 * PhyslibColdAtoms.Depletion.kappa m G ^ 3
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Depletion.integrable_vAmp_sq`

```lean
theorem PhyslibColdAtoms.Depletion.integrable_vAmp_sq {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  MeasureTheory.Integrable (fun x => PhyslibColdAtoms.Bogoliubov.vAmp m G ‖x‖ ^ 2)
    MeasureTheory.volume
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Depletion.integral_vAmp_sq`

`∫ v² d³k = (8π/3) κ³`.

```lean
theorem PhyslibColdAtoms.Depletion.integral_vAmp_sq {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  ∫ (x : EuclideanSpace ℝ (Fin 3)), PhyslibColdAtoms.Bogoliubov.vAmp m G ‖x‖ ^ 2 =
    8 * Real.pi / 3 * PhyslibColdAtoms.Depletion.kappa m G ^ 3
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

## C. A box with periodic walls

### `PhyslibColdAtoms.Depletion.boxWave`

The wave number `2π‖n‖/ℓ` of the integer point `n`, in a cube with sides `ℓ`.

```lean
def PhyslibColdAtoms.Depletion.boxWave (ℓ : ℝ) (n : Fin 3 → ℤ) : ℝ
```

Definition:

```lean
noncomputable def boxWave (ℓ : ℝ) (n : Fin 3 → ℤ) : ℝ := 2 * Real.pi / ℓ * lenInt n
```

### `PhyslibColdAtoms.Depletion.partialDepletion`

Atoms outside the condensate per volume, counted over the momenta in `S`.

```lean
def PhyslibColdAtoms.Depletion.partialDepletion (m G ℓ : ℝ) (S : Finset (Fin 3 → ℤ)) : ℝ
```

Definition:

```lean
noncomputable def partialDepletion (m G ℓ : ℝ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  (∑ n ∈ S, term (fun k => vAmp m G k ^ 2) (2 * Real.pi / ℓ) n) / ℓ ^ 3
```

### `PhyslibColdAtoms.Depletion.boxDepletion`

Atoms outside the condensate per volume, counted over all momenta `k ≠ 0` of the box.

```lean
def PhyslibColdAtoms.Depletion.boxDepletion (m G ℓ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def boxDepletion (m G ℓ : ℝ) : ℝ :=
  (∑' n : Fin 3 → ℤ, term (fun k => vAmp m G k ^ 2) (2 * Real.pi / ℓ) n) / ℓ ^ 3
```

### `PhyslibColdAtoms.Depletion.depletedDensity`

`κ³/3π² = (m gn)^{3/2}/(3π²ħ³)`.

```lean
def PhyslibColdAtoms.Depletion.depletedDensity (m G : ℝ) : ℝ
```

Definition:

```lean
noncomputable def depletedDensity (m G : ℝ) : ℝ := kappa m G ^ 3 / (3 * Real.pi ^ 2)
```

### `PhyslibColdAtoms.Depletion.neg_ne_self`

```lean
theorem PhyslibColdAtoms.Depletion.neg_ne_self {d : ℕ}
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta (Fin 3 → ℤ) d} {i : Fin d} (hi : i ≠ P.zero) :
  P.neg i ≠ i
```

Hypotheses:

- `hi : i ≠ P.zero`

### `PhyslibColdAtoms.Depletion.isWaveNumber_box`

```lean
theorem PhyslibColdAtoms.Depletion.isWaveNumber_box {d : ℕ}
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta (Fin 3 → ℤ) d) {ℓ : ℝ} (hℓ : 0 < ℓ) :
  PhyslibColdAtoms.Depletion.IsWaveNumber P fun i => PhyslibColdAtoms.Depletion.boxWave ℓ (P.p i)
```

Hypotheses:

- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.Depletion.depletion_of_modes`

**Depletion of a box, from the Hamiltonian.** In a state without quasiparticles, that is, a state in
which every pair `±k` has its lowest energy (`pair_energy_eq_iff`), the mean number of atoms outside the
condensate per volume is the sum of `v²`.

```lean
theorem PhyslibColdAtoms.Depletion.depletion_of_modes.{u_1} {m G : ℝ} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} {L : LadderSystem ℂ V d}
  (hL : PhyslibColdAtoms.Depletion.IsStar L)
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta (Fin 3 → ℤ) d} (hm : 0 < m) (hG : 0 ≤ G) {ℓ : ℝ}
  (hℓ : 0 < ℓ) {φ : V}
  (hφ :
    PhyslibColdAtoms.Depletion.NoQuasi L P m G
      (fun i => PhyslibColdAtoms.Depletion.boxWave ℓ (P.p i)) φ)
  (h0 : φ ≠ 0) (x : ℝ) :
  (∑ i ∈ Finset.univ.erase P.zero,
        PhyslibColdAtoms.Depletion.meanNumber (PhyslibColdAtoms.PairHamiltonian.displace L P.zero x)
          φ i) /
      ℓ ^ 3 =
    PhyslibColdAtoms.Depletion.partialDepletion m G ℓ
      (Finset.map { toFun := P.p, inj' := ⋯ } Finset.univ)
```

Hypotheses:

- `hL : PhyslibColdAtoms.Depletion.IsStar L`
- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hℓ : 0 < ℓ`
- `hφ : PhyslibColdAtoms.Depletion.NoQuasi L P m G (fun i => PhyslibColdAtoms.Depletion.boxWave ℓ (P.p i)) φ`
- `h0 : φ ≠ 0`

### `PhyslibColdAtoms.Depletion.exists_state_depletion`

**Such a state exists** for every finite set of momenta of the box. It has the lowest energy of every
pair `±k`, `n₀ℓ³` atoms in the condensate and `partialDepletion` atoms per volume outside.

```lean
theorem PhyslibColdAtoms.Depletion.exists_state_depletion {m G : ℝ} {d : ℕ}
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta (Fin 3 → ℤ) d) (hm : 0 < m) (hG : 0 ≤ G) {ℓ n₀ : ℝ}
  (hℓ : 0 < ℓ) (hn : 0 ≤ n₀) :
  have k := fun i => PhyslibColdAtoms.Depletion.boxWave ℓ (P.p i);
  have atoms :=
    PhyslibColdAtoms.PairHamiltonian.displace (PhyslibColdAtoms.PairedState.ladder d) P.zero
      √(n₀ * ℓ ^ 3);
  ∃ φ,
    φ ≠ 0 ∧
      (∀ (ψ : ↥(PhyslibColdAtoms.PairedState.Fock d)),
          ‖ψ‖ = ‖φ‖ →
            ∀ (i : Fin d),
              i ≠ P.zero →
                (inner ℂ φ
                      ((PhyslibColdAtoms.PairHamiltonian.pair P
                          (PhyslibColdAtoms.PairedState.ladder d)
                          (fun i => PhyslibColdAtoms.Bogoliubov.kinetic m (k i)) G i)
                        φ)).re ≤
                  (inner ℂ ψ
                      ((PhyslibColdAtoms.PairHamiltonian.pair P
                          (PhyslibColdAtoms.PairedState.ladder d)
                          (fun i => PhyslibColdAtoms.Bogoliubov.kinetic m (k i)) G i)
                        ψ)).re) ∧
        PhyslibColdAtoms.Depletion.meanNumber atoms φ P.zero = n₀ * ℓ ^ 3 ∧
          (∑ i ∈ Finset.univ.erase P.zero, PhyslibColdAtoms.Depletion.meanNumber atoms φ i) /
              ℓ ^ 3 =
            PhyslibColdAtoms.Depletion.partialDepletion m G ℓ
              (Finset.map { toFun := P.p, inj' := ⋯ } Finset.univ)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hℓ : 0 < ℓ`
- `hn : 0 ≤ n₀`

### `PhyslibColdAtoms.Depletion.summable_depletion`

```lean
theorem PhyslibColdAtoms.Depletion.summable_depletion {m G : ℝ} (hm : 0 < m) (hG : 0 < G) {ℓ : ℝ}
  (hℓ : 0 < ℓ) :
  Summable
    (PhyslibColdAtoms.BoxSum.term (fun k => PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2)
      (2 * Real.pi / ℓ))
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`
- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.Depletion.tendsto_partialDepletion`

**No cut-off is needed**: as more and more momenta are included the depletion tends to a finite
value.

```lean
theorem PhyslibColdAtoms.Depletion.tendsto_partialDepletion {m G : ℝ} (hm : 0 < m) (hG : 0 < G) {ℓ : ℝ}
  (hℓ : 0 < ℓ) :
  Filter.Tendsto (PhyslibColdAtoms.Depletion.partialDepletion m G ℓ) Filter.atTop
    (nhds (PhyslibColdAtoms.Depletion.boxDepletion m G ℓ))
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`
- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.Depletion.partialDepletion_le`

Any choice of momenta gives at most the full value.

```lean
theorem PhyslibColdAtoms.Depletion.partialDepletion_le {m G : ℝ} (hm : 0 < m) (hG : 0 < G) {ℓ : ℝ}
  (hℓ : 0 < ℓ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Depletion.partialDepletion m G ℓ S ≤
    PhyslibColdAtoms.Depletion.boxDepletion m G ℓ
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`
- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.Depletion.tendsto_boxDepletion`

**Quantum depletion.** In a large box the density of atoms outside the condensate at zero
temperature is `(m gn)^{3/2}/(3π²ħ³)`.

```lean
theorem PhyslibColdAtoms.Depletion.tendsto_boxDepletion {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  Filter.Tendsto (PhyslibColdAtoms.Depletion.boxDepletion m G) Filter.atTop
    (nhds (PhyslibColdAtoms.Depletion.depletedDensity m G))
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

## D. The depleted fraction and the scattering length

### `PhyslibColdAtoms.Depletion.gasFraction`

`x = (8/3√π) √(na³)`.

```lean
def PhyslibColdAtoms.Depletion.gasFraction (n a : ℝ) : ℝ
```

Definition:

```lean
noncomputable def gasFraction (n a : ℝ) : ℝ := 8 / (3 * √Real.pi) * √(n * a ^ 3)
```

### `PhyslibColdAtoms.Depletion.depletedDensity_eq`

**In terms of the scattering length**: with `g = 4πħ²a/m`, a condensate of density `n₀` has
`(8/3√π) √(n₀a³)` atoms outside it for each atom inside.

```lean
theorem PhyslibColdAtoms.Depletion.depletedDensity_eq {m : ℝ} (hm : 0 < m) {n₀ a : ℝ} (hn : 0 < n₀)
  (ha : 0 < a) :
  PhyslibColdAtoms.Depletion.depletedDensity m (4 * Real.pi * ↑Constants.ℏ ^ 2 * a / m * n₀) =
    n₀ * PhyslibColdAtoms.Depletion.gasFraction n₀ a
```

Hypotheses:

- `hm : 0 < m`
- `hn : 0 < n₀`
- `ha : 0 < a`

### `PhyslibColdAtoms.Depletion.depletedDensity_potential`

The same with the coupling as `∫ V ψ₀ d³x`, found for two atoms in `Scattering.Coupling`: the
range and shape of the potential drop out, only its scattering length stays.

```lean
theorem PhyslibColdAtoms.Depletion.depletedDensity_potential {m : ℝ}
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hc : S.core = 0) (hp : S.p 0 S.range ≠ 0)
  (hm : 0 < m) {n₀ : ℝ} (hn : 0 < n₀) (ha : 0 < S.scatteringLength) :
  PhyslibColdAtoms.Depletion.depletedDensity m
      ((∫ (x : PhyslibColdAtoms.Scattering.Space3), S.potential m ‖x‖ * S.pairWave ‖x‖) * n₀) =
    n₀ * PhyslibColdAtoms.Depletion.gasFraction n₀ S.scatteringLength
```

Hypotheses:

- `hc : S.core = 0`
- `hp : S.p 0 S.range ≠ 0`
- `hm : 0 < m`
- `hn : 0 < n₀`
- `ha : 0 < S.scatteringLength`

### `PhyslibColdAtoms.Depletion.depletedFraction`

The part of all atoms that is outside a condensate of density `n₀`, `n'/(n₀ + n')`.

```lean
def PhyslibColdAtoms.Depletion.depletedFraction (m n₀ a : ℝ) : ℝ
```

Definition:

```lean
noncomputable def depletedFraction (m n₀ a : ℝ) : ℝ :=
  depletedDensity m (4 * Real.pi * ℏ ^ 2 * a / m * n₀) /
    (n₀ + depletedDensity m (4 * Real.pi * ℏ ^ 2 * a / m * n₀))
```

### `PhyslibColdAtoms.Depletion.totalDensity`

The density of all atoms, `n = n₀ + n'`.

```lean
def PhyslibColdAtoms.Depletion.totalDensity (m n₀ a : ℝ) : ℝ
```

Definition:

```lean
noncomputable def totalDensity (m n₀ a : ℝ) : ℝ :=
  n₀ + depletedDensity m (4 * Real.pi * ℏ ^ 2 * a / m * n₀)
```

### `PhyslibColdAtoms.Depletion.gasFraction_pos`

```lean
theorem PhyslibColdAtoms.Depletion.gasFraction_pos {n a : ℝ} (hn : 0 < n) (ha : 0 < a) :
  0 < PhyslibColdAtoms.Depletion.gasFraction n a
```

Hypotheses:

- `hn : 0 < n`
- `ha : 0 < a`

### `PhyslibColdAtoms.Depletion.fraction_formulas`

`n'/n = x/(1 + x)`, and `(8/3√π) √(na³) = x √(1 + x)`, with `x` taken at the density `n₀`.

```lean
theorem PhyslibColdAtoms.Depletion.fraction_formulas {m : ℝ} (hm : 0 < m) {n₀ a : ℝ} (hn : 0 < n₀)
  (ha : 0 < a) :
  PhyslibColdAtoms.Depletion.depletedFraction m n₀ a =
      PhyslibColdAtoms.Depletion.gasFraction n₀ a /
        (1 + PhyslibColdAtoms.Depletion.gasFraction n₀ a) ∧
    PhyslibColdAtoms.Depletion.gasFraction (PhyslibColdAtoms.Depletion.totalDensity m n₀ a) a =
      PhyslibColdAtoms.Depletion.gasFraction n₀ a *
        √(1 + PhyslibColdAtoms.Depletion.gasFraction n₀ a)
```

Hypotheses:

- `hm : 0 < m`
- `hn : 0 < n₀`
- `ha : 0 < a`

### `PhyslibColdAtoms.Depletion.depletedFraction_le`

**The depleted fraction** is at most `(8/3√π) √(na³)`, `n` the density of all atoms.

```lean
theorem PhyslibColdAtoms.Depletion.depletedFraction_le {m : ℝ} (hm : 0 < m) {n₀ a : ℝ} (hn : 0 < n₀)
  (ha : 0 < a) :
  PhyslibColdAtoms.Depletion.depletedFraction m n₀ a ≤
    PhyslibColdAtoms.Depletion.gasFraction (PhyslibColdAtoms.Depletion.totalDensity m n₀ a) a
```

Hypotheses:

- `hm : 0 < m`
- `hn : 0 < n₀`
- `ha : 0 < a`

### `PhyslibColdAtoms.Depletion.le_depletedFraction`

... and it is at least that times `1 - 2(8/3√π) √(na³)`.

```lean
theorem PhyslibColdAtoms.Depletion.le_depletedFraction {m : ℝ} (hm : 0 < m) {n₀ a : ℝ} (hn : 0 < n₀)
  (ha : 0 < a) :
  PhyslibColdAtoms.Depletion.gasFraction (PhyslibColdAtoms.Depletion.totalDensity m n₀ a) a *
      (1 -
        2 *
          PhyslibColdAtoms.Depletion.gasFraction (PhyslibColdAtoms.Depletion.totalDensity m n₀ a)
            a) ≤
    PhyslibColdAtoms.Depletion.depletedFraction m n₀ a
```

Hypotheses:

- `hm : 0 < m`
- `hn : 0 < n₀`
- `ha : 0 < a`

### `PhyslibColdAtoms.Depletion.tendsto_depletedFraction`

**For a dilute gas the fraction is `(8/3√π) √(na³)`**: the ratio of the two tends to one as `a → 0`
at a fixed density of the condensate.

```lean
theorem PhyslibColdAtoms.Depletion.tendsto_depletedFraction {m : ℝ} (hm : 0 < m) {n₀ : ℝ} (hn : 0 < n₀) :
  Filter.Tendsto
    (fun a =>
      PhyslibColdAtoms.Depletion.depletedFraction m n₀ a /
        √(PhyslibColdAtoms.Depletion.totalDensity m n₀ a * a ^ 3))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (8 / (3 * √Real.pi)))
```

Hypotheses:

- `hm : 0 < m`
- `hn : 0 < n₀`

### `PhyslibColdAtoms.Depletion.tendsto_tail_scatteringLength`

**The tail in terms of the scattering length**: `k⁴v² → (4πna)²`.

```lean
theorem PhyslibColdAtoms.Depletion.tendsto_tail_scatteringLength {m : ℝ} (hm : 0 < m) {n₀ a : ℝ}
  (hn : 0 < n₀) (ha : 0 < a) :
  Filter.Tendsto
    (fun k =>
      k ^ 4 *
        PhyslibColdAtoms.Bogoliubov.vAmp m (4 * Real.pi * ↑Constants.ℏ ^ 2 * a / m * n₀) k ^ 2)
    Filter.atTop (nhds ((4 * Real.pi * n₀ * a) ^ 2))
```

Hypotheses:

- `hm : 0 < m`
- `hn : 0 < n₀`
- `ha : 0 < a`
