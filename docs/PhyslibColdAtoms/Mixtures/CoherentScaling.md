# Scaling of the cost of the coherent sum

Module `PhyslibColdAtoms.Mixtures.CoherentScaling`, source [`PhyslibColdAtoms/Mixtures/CoherentScaling.lean`](../../../PhyslibColdAtoms/Mixtures/CoherentScaling.lean).

## Overview

Let d count the retained transfers, including zero, divided by (LQ)³.
Let W be the time average of the norm of the sum of integrated phases,
divided by the volume L³. The cost of the squared remainder bound
is proportional to ε²tQ³ d W².

A bound on W by a term logarithmic in time and a term linear in the
cut-off Q gives two sufficient conditions for the cost to vanish.
If Q grows faster than log t, the logarithmic term becomes negligible.
A matching lower bound on W then gives an exact criterion for the cost.
For time and cut-off growing as powers nᵝ and nᵞ, this criterion reduces
to comparing twice the coupling exponent with β + 5γ.

## Key results

* `tendsto_coherentCost_of_log` separates the time and cut-off contributions.
* `tendsto_coherentCost_iff_of_log` gives the criterion ε²tQ⁵ → 0 when
  log t / Q → 0 and the two lower bounds hold.
* `coherent_power_scales` checks growth and decay for real powers.

## Hypotheses

These are scalar estimates assuming the stated bounds on d and W.
The observation time and cut-off tend to infinity, and d and W are
eventually nonnegative. The equivalence requires a nonzero reference
coupling, d bounded away from zero and W at least a positive multiple
of Q up to a logarithmic correction. Necessity concerns the cost alone.
The power laws have positive initial side, time and cut-off, nonzero
coupling prefactor and positive growth exponents. The side grows faster
than the square of the observation time.

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_coherentCost_of_log`

**Sufficient conditions for a vanishing coherent cost.** Assume a
uniform upper bound on d and an upper bound C log t + E Q on W.
No relation between the growth rates of t and Q is needed.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_coherentCost_of_log {t Q ε d W : ℕ → ℝ} {D C E : ℝ}
  (g : ℝ) (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
  (hd : ∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ d n ∧ d n ≤ D)
  (hw : ∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ W n ∧ W n ≤ C * Real.log (t n) + E * Q n)
  (hnear :
    Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * Real.log (t n) ^ 2) Filter.atTop (nhds 0))
  (hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)) :
  Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * (g ^ 4 / ↑Constants.ℏ ^ 2 * d n * W n ^ 2))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hd : ∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ d n ∧ d n ≤ D`
- `hw : ∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ W n ∧ W n ≤ C * Real.log (t n) + E * Q n`
- `hnear : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * Real.log (t n) ^ 2) Filter.atTop (nhds 0)`
- `hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_coherent_near_of_ratio`

If log t divided by Q has a finite limit, the condition on large
transfers implies the condition on bounded transfers.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_coherent_near_of_ratio {t Q ε : ℕ → ℝ} {r : ℝ}
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
  (hlog : Filter.Tendsto (fun n => Real.log (t n) / Q n) Filter.atTop (nhds r))
  (hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)) :
  Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * Real.log (t n) ^ 2) Filter.atTop (nhds 0)
```

Hypotheses:

- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hlog : Filter.Tendsto (fun n => Real.log (t n) / Q n) Filter.atTop (nhds r)`
- `hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_coherentCost_iff_of_log`

**Threshold for a coherent cost with a matching lower bound.**
When log t / Q tends to zero, the lower bound b Q − C log t eventually
exceeds b Q / 2. For nonzero coupling and d bounded away from zero this
makes ε²tQ⁵ → 0 necessary as well as sufficient for the cost to vanish.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_coherentCost_iff_of_log {t Q ε d W : ℕ → ℝ}
  {D C E g c b : ℝ} (hg : g ≠ 0) (hc : 0 < c) (hb : 0 < b)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
  (hd : ∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ d n ∧ d n ≤ D)
  (hw : ∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ W n ∧ W n ≤ C * Real.log (t n) + E * Q n)
  (hdl : ∀ᶠ (n : ℕ) in Filter.atTop, c ≤ d n)
  (hwl : ∀ᶠ (n : ℕ) in Filter.atTop, b * Q n - C * Real.log (t n) ≤ W n)
  (hlog : Filter.Tendsto (fun n => Real.log (t n) / Q n) Filter.atTop (nhds 0)) :
  Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * (g ^ 4 / ↑Constants.ℏ ^ 2 * d n * W n ^ 2))
      Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)
```

Hypotheses:

- `hg : g ≠ 0`
- `hc : 0 < c`
- `hb : 0 < b`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hd : ∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ d n ∧ d n ≤ D`
- `hw : ∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ W n ∧ W n ≤ C * Real.log (t n) + E * Q n`
- `hdl : ∀ᶠ (n : ℕ) in Filter.atTop, c ≤ d n`
- `hwl : ∀ᶠ (n : ℕ) in Filter.atTop, b * Q n - C * Real.log (t n) ≤ W n`
- `hlog : Filter.Tendsto (fun n => Real.log (t n) / Q n) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Mixtures.Contact.const_div_rpow_zero_iff`

For a positive prefactor, a reciprocal power of n tends to zero
exactly when its exponent x − y in the denominator is positive.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.const_div_rpow_zero_iff {A x y : ℝ} (hA : 0 < A) :
  Filter.Tendsto (fun n => A / ↑n ^ (x - y)) Filter.atTop (nhds 0) ↔ y < x
```

Hypotheses:

- `hA : 0 < A`

### `PhyslibColdAtoms.Mixtures.Contact.coherent_power_scales`

**Power laws for the box, time, cut-off and coupling.** The mesh
condition follows from α > 2β. Any positive cut-off exponent γ makes
log t / Q vanish. For a nonzero coupling prefactor c the remaining
scale ε²tQ⁵ vanishes exactly when twice the coupling exponent exceeds
β + 5γ. The exponent k can be any real number.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coherent_power_scales {α β γ L₀ t₀ Q₀ c : ℝ} (k : ℝ)
  (hα : 2 * β < α) (hβ : 0 < β) (hγ : 0 < γ) (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀)
  (hc : c ≠ 0) :
  have L := fun n => ↑n ^ α * L₀;
  have t := fun n => ↑n ^ β * t₀;
  have Q := fun n => ↑n ^ γ * Q₀;
  have ε := fun n => c / ↑n ^ k;
  Filter.Tendsto L Filter.atTop Filter.atTop ∧
    Filter.Tendsto t Filter.atTop Filter.atTop ∧
      Filter.Tendsto Q Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun n => Real.log (t n) / Q n) Filter.atTop (nhds 0) ∧
            (∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0) ∧
              (Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0) ↔
                β + 5 * γ < 2 * k)
```

Hypotheses:

- `hα : 2 * β < α`
- `hβ : 0 < β`
- `hγ : 0 < γ`
- `hL : 0 < L₀`
- `ht : 0 < t₀`
- `hQ : 0 < Q₀`
- `hc : c ≠ 0`
