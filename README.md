# Cold atom figures and data

`assets-only` stores figures, data and downloadable files for [physlib_ColdAtoms](https://github.com/TonyXTYan/physlib_ColdAtoms). It has its own root commit and no build workflows. Keep its history separate from the library. Add new commits, never merge or rewrite this branch, and link to a specific commit so that earlier results remain reproducible.

## Hard-sphere scattering

For the radial shell beam in [pull request #91](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/91), numerical integration puts a crossing of the 1/8 relative error threshold near model time 45.977. The [Lean proof](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/ee20a7cd5af0aee77c3476a49499ee7b458ae660/PhyslibColdAtoms/Scattering/RadialSettling.lean) guarantees the error stays at or below 1/8 for every time from 88 onwards.

![The calculated relative error crosses 1/8 near time 46. The proved upper bound is below 1/8 from time 88 onwards.](scattering/radial-settling/settling-bound.png)

- [Chart](scattering/radial-settling/settling-bound.png)
- [Numerical estimates and upper bounds at 200 model times](scattering/radial-settling/comparison.csv)
- [Reproduction archive](scattering/radial-settling/physlib-radial-settling.zip) with the derivation, two numerical methods, convergence checks, tests and plotting script. Extract the archive and follow `physlib-collision/README.md`.

These files use the library’s [Apache 2.0 licence](LICENSE).
