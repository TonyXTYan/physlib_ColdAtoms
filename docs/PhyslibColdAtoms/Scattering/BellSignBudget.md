# A sufficient incident count from two score estimates

Module `PhyslibColdAtoms.Scattering.BellSignBudget`, source [`PhyslibColdAtoms/Scattering/BellSignBudget.lean`](../../../PhyslibColdAtoms/Scattering/BellSignBudget.lean).

## Overview

A single hidden fraction u may control both the CHSH excess and the
disagreement probability. If only a positive lower bound f on u is
available, it is essential to keep the same u until after taking the
ratio of these estimates. Then f enters the required run length just
once. The test itself uses neither u nor f.

## Key results

* `BellLaw.SignBudget` gives two polynomial checks on the incident count.
* `BellLaw.sign_errors_of_moments` uses the first two moments of the
  score change directly.
* `BellLaw.sign_errors_of_fourth` bounds both errors of the same sign
  test by 5%, using the score and the correlation at the fourth setting.

## Hypotheses

Fix n in advance. Use independent, identically distributed pairs with
independent fair settings and a local hidden-variable null. For a common
u ≥ f the alternative has score at least 2 + zu and fourth correlation
at least 1 − 4(v + z/8)u. Here z is nonnegative and v is positive.

### `PhyslibColdAtoms.Scattering.BellLaw.SignBudget`

Sufficient count for the fixed sign test, using an admission floor f,
an excess coefficient z and a second moment coefficient v.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.SignBudget (n : ℕ) (f z v : ℝ) : Prop
```

Definition:

```lean
def SignBudget (n : ℕ) (f z v : ℝ) : Prop :=
  420 ≤ (n : ℝ) * f * z / 8 ∧ 64 * 3.325 ^ 2 * v ≤ (n : ℝ) * f * z ^ 2
```

### `PhyslibColdAtoms.Scattering.BellLaw.SignBudget.mono`

Raising the prespecified incident count preserves both inequalities.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.SignBudget.mono {n n' : ℕ} {f z v : ℝ}
  (h : PhyslibColdAtoms.Scattering.BellLaw.SignBudget n f z v) (hf : 0 ≤ f) (hz : 0 ≤ z)
  (hn : n ≤ n') : PhyslibColdAtoms.Scattering.BellLaw.SignBudget n' f z v
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.BellLaw.SignBudget n f z v`
- `hf : 0 ≤ f`
- `hz : 0 ≤ z`
- `hn : n ≤ n'`

### `PhyslibColdAtoms.Scattering.BellLaw.sign_errors_of_moments`

A lower bound on the mean change and an upper bound on its second
moment suffice when both scale with the same unknown fraction u.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.sign_errors_of_moments
  (Q L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {n : ℕ} {f z v u : ℝ} (hf : f ≤ u)
  (hz : 0 ≤ z) (hv : 0 < v)
  (he :
    z * u / 8 ≤
      ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
        PhyslibColdAtoms.Scattering.BellLaw.change s ∂Q.shot)
  (hp : Q.activity ≤ v * u) (hn : PhyslibColdAtoms.Scattering.BellLaw.SignBudget n f z v) :
  L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject n)
```

Hypotheses:

- `hl : L.IsLocal`
- `hf : f ≤ u`
- `hz : 0 ≤ z`
- `hv : 0 < v`
- `he : z * u / 8 ≤ ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot), PhyslibColdAtoms.Scattering.BellLaw.change s ∂Q.shot`
- `hp : Q.activity ≤ v * u`
- `hn : PhyslibColdAtoms.Scattering.BellLaw.SignBudget n f z v`

### `PhyslibColdAtoms.Scattering.BellLaw.sign_errors_of_fourth`

Both errors are controlled, with the score and fourth correlation
bounds evaluated at a common fraction u of incident pairs.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.sign_errors_of_fourth
  (Q L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {n : ℕ} {f z v u : ℝ} (hf : f ≤ u)
  (hz : 0 ≤ z) (hv : 0 < v) (hs : 2 + z * u ≤ Q.chsh)
  (hc : 1 - 4 * (v + z / 8) * u ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true))
  (hn : PhyslibColdAtoms.Scattering.BellLaw.SignBudget n f z v) :
  L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject n)
```

Hypotheses:

- `hl : L.IsLocal`
- `hf : f ≤ u`
- `hz : 0 ≤ z`
- `hv : 0 < v`
- `hs : 2 + z * u ≤ Q.chsh`
- `hc : 1 - 4 * (v + z / 8) * u ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true)`
- `hn : PhyslibColdAtoms.Scattering.BellLaw.SignBudget n f z v`
