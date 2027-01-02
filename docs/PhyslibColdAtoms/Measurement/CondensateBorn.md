# Count probabilities for two spatially separated spinor condensates

Module `PhyslibColdAtoms.Measurement.CondensateBorn`, source [`PhyslibColdAtoms/Measurement/CondensateBorn.lean`](../../../PhyslibColdAtoms/Measurement/CondensateBorn.lean).

## Overview

At Alice's site N atoms occupy one spatial mode. At Bob's site M atoms
occupy another. In each mode the spin state is symmetric. The source
superposes all spins up at both sites with all spins down at both sites,
with relative amplitude ±exp(−iφ). Mixing the two signs with weights
(1 ± V)/2 models dephasing for |V| ≤ 1.

## Key results

* `cat_normalised` and `cat_symmetric` check the supplied state.
* `amplitude_eq` gives the symmetric output of the two local pulses.
* `counts_eq` sums Born weights over each pair of measured populations.
* `counts_total` includes every count, even when an entire port is empty.

The state preparation and spatial separation are assumptions. Slot labels
are summed out. No ability to address individual atoms is required.

### `PhyslibColdAtoms.CondensateBell.cat`

The sign bit selects the plus or minus superposition.

```lean
def PhyslibColdAtoms.CondensateBell.cat (N M : ℕ) (σ : Bool) (φ : ℝ)
  (p : PhyslibColdAtoms.CondensateBell.StringAt N × PhyslibColdAtoms.CondensateBell.StringAt M) : ℂ
```

Definition:

```lean
def cat (N M : ℕ) (σ : Bool) (φ : ℝ) (p : StringAt N × StringAt M) : ℂ :=
  (if p = (∅, ∅) then Multipartite.coeff else 0) +
  (if p = (univ, univ) then Multipartite.coeff * Circuit.sign σ * ph (-φ) else 0)
```

### `PhyslibColdAtoms.CondensateBell.cat_normalised`

A nonempty first site suffices for the two branches to be orthogonal.

```lean
theorem PhyslibColdAtoms.CondensateBell.cat_normalised {N : ℕ} (hN : 0 < N) (M : ℕ) (σ : Bool) (φ : ℝ) :
  ∑ p, Complex.normSq (PhyslibColdAtoms.CondensateBell.cat N M σ φ p) = 1
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibColdAtoms.CondensateBell.cat_symmetric`

Equal local populations of down spins give equal amplitudes.

```lean
theorem PhyslibColdAtoms.CondensateBell.cat_symmetric {N M : ℕ} (σ : Bool) (φ : ℝ)
  {s s' : PhyslibColdAtoms.CondensateBell.StringAt N}
  {t t' : PhyslibColdAtoms.CondensateBell.StringAt M} (hs : Finset.card s = Finset.card s')
  (ht : Finset.card t = Finset.card t') :
  PhyslibColdAtoms.CondensateBell.cat N M σ φ (s, t) =
    PhyslibColdAtoms.CondensateBell.cat N M σ φ (s', t')
```

Hypotheses:

- `hs : Finset.card s = Finset.card s'`
- `ht : Finset.card t = Finset.card t'`

### `PhyslibColdAtoms.CondensateBell.amplitude`

Two local collective rotations acting on the supplied state.

```lean
def PhyslibColdAtoms.CondensateBell.amplitude {N M : ℕ} (σ : Bool) (φ α β : ℝ)
  (s : PhyslibColdAtoms.CondensateBell.StringAt N)
  (t : PhyslibColdAtoms.CondensateBell.StringAt M) : ℂ
```

Definition:

```lean
def amplitude (σ : Bool) (φ α β : ℝ) (s : StringAt N) (t : StringAt M) : ℂ :=
  ((pulse N α ⊗ₖ pulse M β) *ᵥ cat N M σ φ) (s, t)
```

### `PhyslibColdAtoms.CondensateBell.amplitude_eq`

The output is again symmetric at each site. All strings with the same
pair of counts share a complex amplitude.

```lean
theorem PhyslibColdAtoms.CondensateBell.amplitude_eq {N M : ℕ} (σ : Bool) (φ α β : ℝ)
  (s : PhyslibColdAtoms.CondensateBell.StringAt N)
  (t : PhyslibColdAtoms.CondensateBell.StringAt M) :
  PhyslibColdAtoms.CondensateBell.amplitude σ φ α β s t =
    PhyslibQuantumMechanics.Multipartite.coeff * PhyslibQuantumMechanics.Multipartite.coeff ^ N *
        PhyslibQuantumMechanics.Multipartite.coeff ^ M *
      (1 +
        ↑(PhyslibQuantumMechanics.Circuit.sign σ *
                PhyslibQuantumMechanics.Circuit.sign
                  (PhyslibColdAtoms.CondensateBell.parity (Finset.card s)) *
              PhyslibQuantumMechanics.Circuit.sign
                (PhyslibColdAtoms.CondensateBell.parity (Finset.card t))) *
          PhyslibQuantumMechanics.Bragg.ph (-(↑N * α + ↑M * β + φ)))
```

### `PhyslibColdAtoms.CondensateBell.born_eq`

Born probability of a single output spin string at each site.

```lean
theorem PhyslibColdAtoms.CondensateBell.born_eq {N M : ℕ} (σ : Bool) (φ α β : ℝ)
  (s : PhyslibColdAtoms.CondensateBell.StringAt N)
  (t : PhyslibColdAtoms.CondensateBell.StringAt M) :
  Complex.normSq (PhyslibColdAtoms.CondensateBell.amplitude σ φ α β s t) =
    (1 / 2) ^ N * (1 / 2) ^ M *
      (1 +
        PhyslibQuantumMechanics.Circuit.sign σ *
              PhyslibQuantumMechanics.Circuit.sign
                (PhyslibColdAtoms.CondensateBell.parity (Finset.card s)) *
            PhyslibQuantumMechanics.Circuit.sign
              (PhyslibColdAtoms.CondensateBell.parity (Finset.card t)) *
          Real.cos (↑N * α + ↑M * β + φ))
```

### `PhyslibColdAtoms.CondensateBell.prob`

A mixture of two opposite cat phases with signed contrast V.

```lean
def PhyslibColdAtoms.CondensateBell.prob {N M : ℕ} (V φ α β : ℝ)
  (s : PhyslibColdAtoms.CondensateBell.StringAt N)
  (t : PhyslibColdAtoms.CondensateBell.StringAt M) : ℝ
```

Definition:

```lean
def prob (V φ α β : ℝ) (s : StringAt N) (t : StringAt M) : ℝ :=
  (1 + V) / 2 * Complex.normSq (amplitude false φ α β s t) +
  (1 - V) / 2 * Complex.normSq (amplitude true φ α β s t)
```

### `PhyslibColdAtoms.CondensateBell.prob_eq`

```lean
theorem PhyslibColdAtoms.CondensateBell.prob_eq {N M : ℕ} (V φ α β : ℝ)
  (s : PhyslibColdAtoms.CondensateBell.StringAt N)
  (t : PhyslibColdAtoms.CondensateBell.StringAt M) :
  PhyslibColdAtoms.CondensateBell.prob V φ α β s t =
    (1 / 2) ^ N * (1 / 2) ^ M *
      (1 +
        PhyslibQuantumMechanics.Circuit.sign
              (PhyslibColdAtoms.CondensateBell.parity (Finset.card s)) *
            PhyslibQuantumMechanics.Circuit.sign
              (PhyslibColdAtoms.CondensateBell.parity (Finset.card t)) *
          (V * Real.cos (↑N * α + ↑M * β + φ)))
```

### `PhyslibColdAtoms.CondensateBell.counts`

Joint count law. A detector distinguishes occupations, summing
over the orthogonal strings in the corresponding two output sectors.

```lean
def PhyslibColdAtoms.CondensateBell.counts (N M : ℕ) (V φ α β : ℝ) (k l : ℕ) : ℝ
```

Definition:

```lean
def counts (N M : ℕ) (V φ α β : ℝ) (k l : ℕ) : ℝ :=
  ∑ s ∈ powersetCard k (univ : StringAt N), ∑ t ∈ powersetCard l (univ : StringAt M),
    prob V φ α β s t
```

### `PhyslibColdAtoms.CondensateBell.counts_nonneg`

```lean
theorem PhyslibColdAtoms.CondensateBell.counts_nonneg (N M : ℕ) {V : ℝ} (hV : |V| ≤ 1) (φ α β : ℝ)
  (k l : ℕ) : 0 ≤ PhyslibColdAtoms.CondensateBell.counts N M V φ α β k l
```

Hypotheses:

- `hV : |V| ≤ 1`

### `PhyslibColdAtoms.CondensateBell.counts_eq`

```lean
theorem PhyslibColdAtoms.CondensateBell.counts_eq (N M : ℕ) (V φ α β : ℝ) (k l : ℕ) :
  PhyslibColdAtoms.CondensateBell.counts N M V φ α β k l =
    PhyslibColdAtoms.CondensateBell.weight N k * PhyslibColdAtoms.CondensateBell.weight M l *
      (1 +
        PhyslibQuantumMechanics.Circuit.sign (PhyslibColdAtoms.CondensateBell.parity k) *
            PhyslibQuantumMechanics.Circuit.sign (PhyslibColdAtoms.CondensateBell.parity l) *
          (V * Real.cos (↑N * α + ↑M * β + φ)))
```

### `PhyslibColdAtoms.CondensateBell.counts_left`

Alice's count marginal is independent of both rotations and the source phase.

```lean
theorem PhyslibColdAtoms.CondensateBell.counts_left {M : ℕ} (N : ℕ) (hM : 0 < M) (V φ α β : ℝ) (k : ℕ) :
  ∑ l ∈ Finset.range (M + 1), PhyslibColdAtoms.CondensateBell.counts N M V φ α β k l =
    PhyslibColdAtoms.CondensateBell.weight N k
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.counts_right`

Bob's marginal is likewise binomial for every nonempty first site.

```lean
theorem PhyslibColdAtoms.CondensateBell.counts_right {N : ℕ} (hN : 0 < N) (M : ℕ) (V φ α β : ℝ) (l : ℕ) :
  ∑ k ∈ Finset.range (N + 1), PhyslibColdAtoms.CondensateBell.counts N M V φ α β k l =
    PhyslibColdAtoms.CondensateBell.weight M l
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibColdAtoms.CondensateBell.counts_total`

```lean
theorem PhyslibColdAtoms.CondensateBell.counts_total {M : ℕ} (N : ℕ) (hM : 0 < M) (V φ α β : ℝ) :
  ∑ k ∈ Finset.range (N + 1),
      ∑ l ∈ Finset.range (M + 1), PhyslibColdAtoms.CondensateBell.counts N M V φ α β k l =
    1
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.pole`

Count law for just one polarised input.

```lean
def PhyslibColdAtoms.CondensateBell.pole (N : ℕ) (α : ℝ) (down : Bool) (k : ℕ) : ℝ
```

Definition:

```lean
def pole (N : ℕ) (α : ℝ) (down : Bool) (k : ℕ) : ℝ :=
  ∑ s ∈ powersetCard k (univ : StringAt N),
    Complex.normSq (pulse N α s (if down then univ else ∅))
```

### `PhyslibColdAtoms.CondensateBell.pole_eq`

```lean
theorem PhyslibColdAtoms.CondensateBell.pole_eq (N : ℕ) (α : ℝ) (down : Bool) (k : ℕ) :
  PhyslibColdAtoms.CondensateBell.pole N α down k = PhyslibColdAtoms.CondensateBell.weight N k
```

### `PhyslibColdAtoms.CondensateBell.incoherent`

An incoherent classical choice between the two product inputs gives
the zero-contrast count law for any mixing probability p.

```lean
theorem PhyslibColdAtoms.CondensateBell.incoherent (N M : ℕ) (p φ α β : ℝ) (k l : ℕ) :
  p *
        (PhyslibColdAtoms.CondensateBell.pole N α false k *
          PhyslibColdAtoms.CondensateBell.pole M β false l) +
      (1 - p) *
        (PhyslibColdAtoms.CondensateBell.pole N α true k *
          PhyslibColdAtoms.CondensateBell.pole M β true l) =
    PhyslibColdAtoms.CondensateBell.counts N M 0 φ α β k l
```
