# The numbers `ζ(d)` that set the critical temperature

Module `PhyslibColdAtoms.BoseGas.ZetaSum`, source [`PhyslibColdAtoms/BoseGas/ZetaSum.lean`](../../../PhyslibColdAtoms/BoseGas/ZetaSum.lean).

`zetaSum d = ∑ₖ 1/kᵈ` over `k ≥ 1`, as a real number. It is `riemannZeta d`, equals `π²/6` for
`d = 2`, and lies between `1.2002` and `1.2036` for `d = 3`.

### `PhyslibColdAtoms.zetaSum`

`ζ(d) = 1 + 1/2ᵈ + 1/3ᵈ + …` as a real number.

```lean
def PhyslibColdAtoms.zetaSum (d : ℕ) : ℝ
```

Definition:

```lean
noncomputable def zetaSum (d : ℕ) : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ d
```

### `PhyslibColdAtoms.summable_zeta`

```lean
theorem PhyslibColdAtoms.summable_zeta {d : ℕ} (hd : 2 ≤ d) : Summable fun k => 1 / (↑k + 1) ^ d
```

Hypotheses:

- `hd : 2 ≤ d`

### `PhyslibColdAtoms.one_le_zetaSum`

```lean
theorem PhyslibColdAtoms.one_le_zetaSum {d : ℕ} (hd : 2 ≤ d) : 1 ≤ PhyslibColdAtoms.zetaSum d
```

Hypotheses:

- `hd : 2 ≤ d`

### `PhyslibColdAtoms.zetaSum_pos`

```lean
theorem PhyslibColdAtoms.zetaSum_pos {d : ℕ} (hd : 2 ≤ d) : 0 < PhyslibColdAtoms.zetaSum d
```

Hypotheses:

- `hd : 2 ≤ d`

### `PhyslibColdAtoms.riemannZeta_eq_zetaSum`

`zetaSum d` is the Riemann zeta function at `d`.

```lean
theorem PhyslibColdAtoms.riemannZeta_eq_zetaSum {d : ℕ} (hd : 2 ≤ d) :
  riemannZeta ↑d = ↑(PhyslibColdAtoms.zetaSum d)
```

Hypotheses:

- `hd : 2 ≤ d`

### `PhyslibColdAtoms.zetaSum_two`

In the plane the number is `π²/6`.

```lean
theorem PhyslibColdAtoms.zetaSum_two : PhyslibColdAtoms.zetaSum 2 = Real.pi ^ 2 / 6
```

### `PhyslibColdAtoms.zetaSum_three_bounds`

Numerical value of `ζ(3)`, from its first 17 terms and a bound on the rest.

```lean
theorem PhyslibColdAtoms.zetaSum_three_bounds :
  1.2002 < PhyslibColdAtoms.zetaSum 3 ∧ PhyslibColdAtoms.zetaSum 3 < 1.2036
```
