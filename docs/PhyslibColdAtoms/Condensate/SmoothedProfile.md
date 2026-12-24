# A smooth stand-in for the square root at its edge

Module `PhyslibColdAtoms.Condensate.SmoothedProfile`, source [`PhyslibColdAtoms/Condensate/SmoothedProfile.lean`](../../../PhyslibColdAtoms/Condensate/SmoothedProfile.lean).

## Overview

The Thomas-Fermi wave is `√s` with `s = 1 - ρ²` inside the cloud and `0` outside. Its slope at the
edge `s = 0` is infinite, and so is its kinetic energy. `cap ε` replaces `√s` by `s²/(s + ε)^{3/2}`,
which has a continuous slope everywhere.

## Key results

* `contDiff_cap` : `cap ε` has a continuous derivative `capSlope ε`.
* `cap_sq_le`, `le_cap_sq` : `s - 3ε ≤ (cap ε s)² ≤ s` for `s ≥ 0`.
* `capSlope_sq_le` : `(capSlope ε s)² ≤ 4/(s + ε)` for `s ≥ 0`.

### `PhyslibColdAtoms.ThomasFermi.cap`

`s²/(s + ε)^{3/2}` for `s > 0`, and `0` for `s ≤ 0`.

```lean
def PhyslibColdAtoms.ThomasFermi.cap (ε s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def cap (ε s : ℝ) : ℝ := √(max 0 s + ε) * (max 0 s / (max 0 s + ε)) ^ 2
```

### `PhyslibColdAtoms.ThomasFermi.capSlope`

The derivative of `cap ε`.

```lean
def PhyslibColdAtoms.ThomasFermi.capSlope (ε s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def capSlope (ε s : ℝ) : ℝ :=
  max 0 s * (max 0 s / 2 + 2 * ε) / ((max 0 s + ε) ^ 2 * √(max 0 s + ε))
```

### `PhyslibColdAtoms.ThomasFermi.cap_of_nonpos`

```lean
theorem PhyslibColdAtoms.ThomasFermi.cap_of_nonpos {ε s : ℝ} (hs : s ≤ 0) :
  PhyslibColdAtoms.ThomasFermi.cap ε s = 0
```

Hypotheses:

- `hs : s ≤ 0`

### `PhyslibColdAtoms.ThomasFermi.capSlope_of_nonpos`

```lean
theorem PhyslibColdAtoms.ThomasFermi.capSlope_of_nonpos {ε s : ℝ} (hs : s ≤ 0) :
  PhyslibColdAtoms.ThomasFermi.capSlope ε s = 0
```

Hypotheses:

- `hs : s ≤ 0`

### `PhyslibColdAtoms.ThomasFermi.hasDerivAt_cap`

```lean
theorem PhyslibColdAtoms.ThomasFermi.hasDerivAt_cap {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
  HasDerivAt (PhyslibColdAtoms.ThomasFermi.cap ε) (PhyslibColdAtoms.ThomasFermi.capSlope ε s) s
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.ThomasFermi.continuous_capSlope`

```lean
theorem PhyslibColdAtoms.ThomasFermi.continuous_capSlope {ε : ℝ} (hε : 0 < ε) :
  Continuous (PhyslibColdAtoms.ThomasFermi.capSlope ε)
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.ThomasFermi.contDiff_cap`

```lean
theorem PhyslibColdAtoms.ThomasFermi.contDiff_cap {ε : ℝ} (hε : 0 < ε) :
  ContDiff ℝ 1 (PhyslibColdAtoms.ThomasFermi.cap ε)
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.ThomasFermi.cap_sq_le`

```lean
theorem PhyslibColdAtoms.ThomasFermi.cap_sq_le {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) :
  PhyslibColdAtoms.ThomasFermi.cap ε s ^ 2 ≤ s
```

Hypotheses:

- `hε : 0 < ε`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.ThomasFermi.le_cap_sq`

```lean
theorem PhyslibColdAtoms.ThomasFermi.le_cap_sq {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) :
  s - 3 * ε ≤ PhyslibColdAtoms.ThomasFermi.cap ε s ^ 2
```

Hypotheses:

- `hε : 0 < ε`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.ThomasFermi.capSlope_sq_le`

```lean
theorem PhyslibColdAtoms.ThomasFermi.capSlope_sq_le {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) :
  PhyslibColdAtoms.ThomasFermi.capSlope ε s ^ 2 ≤ 4 / (s + ε)
```

Hypotheses:

- `hε : 0 < ε`
- `hs : 0 ≤ s`
