# Localising the finite-flight error in the momentum slab

Module `PhyslibColdAtoms.Scattering.ShellLocalisation`, source [`PhyslibColdAtoms/Scattering/ShellLocalisation.lean`](../../../PhyslibColdAtoms/Scattering/ShellLocalisation.lean).

## Overview

For the radial input the outgoing reference and the measured state
transform in the same way under orthogonal maps. Their squared difference
therefore has the same integral on all 50,000 disjoint copies of the slab
containing the two inputs. The error in the preparation need not have
this symmetry. It enters separately through the triangle inequality
in L² restricted to the slab.

## Key results

* `shell_error_invariant` gives invariance of the complex error for the
  radial input.
* `shearSlab_shell_le` bounds the squared error inside the slab by one
  fifty-thousandth of the full squared error.
* `local_settling` adds a preparation error without any symmetry assumption
  on the perturbation.

## Hypotheses

The unit hard sphere and kinetic coefficient one. The reference state is
the outgoing radial shell with the free phase restored. The local bound
is conditional on a global estimate for the flight of that shell.

### `PhyslibColdAtoms.Scattering.shell_error_invariant`

For each fixed orthogonal transformation the radial input gives the
same finite-flight discrepancy outside a set of momenta of measure zero.

```lean
theorem PhyslibColdAtoms.Scattering.shell_error_invariant (t : ℝ)
  (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3) :
  ∀ᵐ (k : PhyslibColdAtoms.Scattering.Space3),
    ↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t PhyslibColdAtoms.Scattering.shellInput)
          (T k) -
        PhyslibColdAtoms.Scattering.shellReference t (T k) =
      ↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t PhyslibColdAtoms.Scattering.shellInput) k -
        PhyslibColdAtoms.Scattering.shellReference t k
```

### `PhyslibColdAtoms.Scattering.shearSlab_shell_le`

The unperturbed radial shell pays at most one fifty-thousandth of its
global squared discrepancy on the slab, at every flight time.

```lean
theorem PhyslibColdAtoms.Scattering.shearSlab_shell_le (t : ℝ) :
  ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.shearSlab,
      ‖↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t PhyslibColdAtoms.Scattering.shellInput)
              k -
            PhyslibColdAtoms.Scattering.shellReference t k‖ ^
        2 ≤
    PhyslibColdAtoms.Scattering.shellDistance t ^ 2 / 50000
```

### `PhyslibColdAtoms.Scattering.local_settling`

A global bound 50000 r² for the radial shell gives a local L²
allowance r. The entire preparation error is then added in norm.

```lean
theorem PhyslibColdAtoms.Scattering.local_settling {t r : ℝ} (hr : 0 ≤ r)
  (hs : PhyslibColdAtoms.Scattering.shellDistance t ^ 2 ≤ 50000 * r ^ 2)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.shearSlab,
      ‖↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t g) k -
            PhyslibColdAtoms.Scattering.shellReference t k‖ ^
        2 ≤
    (r + 1 / 1000000000) ^ 2
```

Hypotheses:

- `hr : 0 ≤ r`
- `hs : PhyslibColdAtoms.Scattering.shellDistance t ^ 2 ≤ 50000 * r ^ 2`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
