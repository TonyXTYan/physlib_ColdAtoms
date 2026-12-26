# Static structure factor of a uniform condensate at zero temperature

Module `PhyslibColdAtoms.Condensate.StaticStructureFactor`, source [`PhyslibColdAtoms/Condensate/StaticStructureFactor.lean`](../../../PhyslibColdAtoms/Condensate/StaticStructureFactor.lean).

A density fluctuation can remove an atom of momentum `k` or create one of momentum `-k`.
In the ground state of the Bogoliubov pair Hamiltonian the two amplitudes interfere.
Their difference gives the static structure factor `S(k) = (u - v)² = ε(k)/E(k)`.

* `densityMode_displace` separates the two terms proportional to the condensate amplitude
  `x = √N₀` in the Fourier component `ρₖ = ∑ₚ aₚ† aₚ₊ₖ`.
* `densityPower_eq` evaluates the mean square of their coefficient in a state without
  quasiparticles. Such states exist by `PairedState.exists_noQuasi`.
* `tendsto_densityPower` proves the result for the full `⟨ρₖ†ρₖ⟩/⟨N⟩` as `x → ∞` with the
  fluctuation state, the finitely many momenta and the interaction energy `G = gn₀` fixed.

The last limit justifies keeping the linear terms in the density for this model.
It leaves open the limit with a growing set of modes and the identification of the
many-atom ground state.

See D. M. Stamper-Kurn et al., [Excitation of Phonons in a Bose-Einstein Condensate by
Light Scattering](https://doi.org/10.1103/PhysRevLett.83.2876), Phys. Rev. Lett. 83, 2876 (1999).

## The two interfering amplitudes

### `PhyslibColdAtoms.Bogoliubov.structureFactor`

Static structure factor in the Bogoliubov approximation, for a non-zero wave number.

```lean
def PhyslibColdAtoms.Bogoliubov.structureFactor (m G q : ℝ) : ℝ
```

Definition:

```lean
noncomputable def structureFactor (m G q : ℝ) : ℝ := (uAmp m G q - vAmp m G q) ^ 2
```

### `PhyslibColdAtoms.Bogoliubov.structureFactor_eq`

**Feynman's relation** for the Bogoliubov mode, `S(k) = ε(k)/E(k)`.

```lean
theorem PhyslibColdAtoms.Bogoliubov.structureFactor_eq {m G q : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (hq : q ≠ 0) :
  PhyslibColdAtoms.Bogoliubov.structureFactor m G q =
    PhyslibColdAtoms.Bogoliubov.kinetic m q / PhyslibColdAtoms.Bogoliubov.energy m G q
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hq : q ≠ 0`

### `PhyslibColdAtoms.Bogoliubov.structureFactor_free`

Without interactions the mean square density fluctuation per atom is one.

```lean
theorem PhyslibColdAtoms.Bogoliubov.structureFactor_free {m q : ℝ} (hm : 0 < m) (hq : q ≠ 0) :
  PhyslibColdAtoms.Bogoliubov.structureFactor m 0 q = 1
```

Hypotheses:

- `hm : 0 < m`
- `hq : q ≠ 0`

### `PhyslibColdAtoms.Bogoliubov.structureFactor_bounds`

Repulsion suppresses density fluctuations below the free value of one.

```lean
theorem PhyslibColdAtoms.Bogoliubov.structureFactor_bounds {m G q : ℝ} (hm : 0 < m) (hG : 0 < G)
  (hq : q ≠ 0) :
  0 < PhyslibColdAtoms.Bogoliubov.structureFactor m G q ∧
    PhyslibColdAtoms.Bogoliubov.structureFactor m G q < 1
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`
- `hq : q ≠ 0`

### `PhyslibColdAtoms.Bogoliubov.tendsto_structureFactor_div`

Long waves have `S(k) ∼ ħk/(2mc)` for a repulsive gas.

```lean
theorem PhyslibColdAtoms.Bogoliubov.tendsto_structureFactor_div {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  Filter.Tendsto (fun q => PhyslibColdAtoms.Bogoliubov.structureFactor m G q / q)
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds (↑Constants.ℏ / (2 * m * PhyslibColdAtoms.Bogoliubov.soundSpeed m G)))
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Bogoliubov.tendsto_structureFactor`

Short waves recover the free-atom value `S(k) → 1`.

```lean
theorem PhyslibColdAtoms.Bogoliubov.tendsto_structureFactor {m G : ℝ} (hm : 0 < m) (hG : 0 ≤ G) :
  Filter.Tendsto (PhyslibColdAtoms.Bogoliubov.structureFactor m G) Filter.atTop (nhds 1)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`

## Density fluctuations in a state without quasiparticles

### `PhyslibColdAtoms.Bogoliubov.densityPower_eq`

Mean square of the linear density fluctuation per condensate atom. For two distinct
modes `k` and `-k` the operator `aₖ + a₋ₖ†` creates just one quasiparticle with amplitude `u - v`.

```lean
theorem PhyslibColdAtoms.Bogoliubov.densityPower_eq.{u_1, u_2} {m G : ℝ} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ} {M : Type u_2} [AddCommGroup M]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta M d} {L : LadderSystem ℂ V d} {k : Fin d → ℝ}
  {φ : V} {i : Fin d} (hL : PhyslibColdAtoms.Depletion.IsStar L) (hm : 0 < m) (hG : 0 ≤ G)
  (hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k)
  (hφ : PhyslibColdAtoms.Depletion.NoQuasi L P m G k φ) (h0 : φ ≠ 0) (hi : i ≠ P.zero)
  (hi' : P.neg i ≠ i) :
  ‖(L.a i + L.ac (P.neg i)) φ‖ ^ 2 / ‖φ‖ ^ 2 = PhyslibColdAtoms.Bogoliubov.structureFactor m G (k i)
```

Hypotheses:

- `hL : PhyslibColdAtoms.Depletion.IsStar L`
- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k`
- `hφ : PhyslibColdAtoms.Depletion.NoQuasi L P m G k φ`
- `h0 : φ ≠ 0`
- `hi : i ≠ P.zero`
- `hi' : P.neg i ≠ i`

### `PhyslibColdAtoms.Bogoliubov.densityMode`

Fourier component of the density, summing over all pairs of retained modes separated by `kᵢ`.

```lean
def PhyslibColdAtoms.Bogoliubov.densityMode.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} {M : Type u_2} [AddCommGroup M] [DecidableEq M]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta M d) (L : LadderSystem ℂ V d) (i : Fin d) :
  Module.End ℂ V
```

Definition:

```lean
noncomputable def densityMode (P : Momenta M d) (L : LadderSystem ℂ V d) (i : Fin d) :
    Module.End ℂ V :=
  ∑ j, ∑ l, if P.p i + P.p j = P.p l then L.ac j * L.a l else 0
```

### `PhyslibColdAtoms.Bogoliubov.densityMode_displace`

Exact expansion of the density for a displacement `x` of the condensate mode.
At non-zero momentum the term in `x²` vanishes.

```lean
theorem PhyslibColdAtoms.Bogoliubov.densityMode_displace.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} {M : Type u_2} [AddCommGroup M]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta M d} {i : Fin d} [DecidableEq M]
  (L : LadderSystem ℂ V d) (hi : i ≠ P.zero) (x : ℝ) :
  PhyslibColdAtoms.Bogoliubov.densityMode P (PhyslibColdAtoms.PairHamiltonian.displace L P.zero x)
      i =
    PhyslibColdAtoms.Bogoliubov.densityMode P L i + x • (L.a i + L.ac (P.neg i))
```

Hypotheses:

- `hi : i ≠ P.zero`

### `PhyslibColdAtoms.Bogoliubov.tendsto_densityPower`

**Static structure factor from the full density mode.** With fixed momenta and fixed
non-zero quasiparticle vacuum `φ`, the mean square per atom tends to `ε(k)/E(k)` as the
condensate amplitude grows. The denominator counts all atoms in the retained modes.
The common factor `1/‖φ‖²` in the two expectations cancels.

```lean
theorem PhyslibColdAtoms.Bogoliubov.tendsto_densityPower.{u_1, u_2} {m G : ℝ} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ} {M : Type u_2} [AddCommGroup M]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta M d} {L : LadderSystem ℂ V d} {k : Fin d → ℝ}
  {φ : V} {i : Fin d} [DecidableEq M] (hL : PhyslibColdAtoms.Depletion.IsStar L) (hm : 0 < m)
  (hG : 0 ≤ G) (hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k)
  (hφ : PhyslibColdAtoms.Depletion.NoQuasi L P m G k φ) (h0 : φ ≠ 0) (hi : i ≠ P.zero)
  (hi' : P.neg i ≠ i) :
  Filter.Tendsto
    (fun x =>
      ‖(PhyslibColdAtoms.Bogoliubov.densityMode P
                (PhyslibColdAtoms.PairHamiltonian.displace L P.zero x) i)
              φ‖ ^
          2 /
        ∑ j, ‖((PhyslibColdAtoms.PairHamiltonian.displace L P.zero x).a j) φ‖ ^ 2)
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.Bogoliubov.kinetic m (k i) / PhyslibColdAtoms.Bogoliubov.energy m G (k i)))
```

Hypotheses:

- `hL : PhyslibColdAtoms.Depletion.IsStar L`
- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k`
- `hφ : PhyslibColdAtoms.Depletion.NoQuasi L P m G k φ`
- `h0 : φ ≠ 0`
- `hi : i ≠ P.zero`
- `hi' : P.neg i ≠ i`
