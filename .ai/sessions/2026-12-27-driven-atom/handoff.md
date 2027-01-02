# Driven atom, photon statistics and cooling · 27 December 2026

## Where to resume

One physical transition now connects [the atomic model](https://github.com/TonyXTYan/physlib_QuantumMechanics/tree/159ab089f8a3fcdfa1fea3dc06534b7ca3f27f1e/PhyslibQuantumMechanics/AtomicPhysics), [the emitted light](https://github.com/TonyXTYan/physlib_QuantumOptics/tree/a9f85230600982c5d94f4c97e7bc26ed617bc796/PhyslibQuantumOptics/Sources) and [the radiation force](../../../companions/laser-cooling/guide.md).

| Review | Proof revision | Dependency |
|---|---|---|
| [QuantumMechanics #37](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/37) | `b0a9474` | Finite-dimensional Lindblad channels and perturbation bounds |
| [QuantumMechanics #38](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/38) | `159ab08` | Stacked on #37. The `AtomicPhysics` namespace lives inside QuantumMechanics. |
| [QuantumOptics #19](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/19) | `a9f8523` | Pins #38 and derives the one-window photon count law |
| [ColdAtoms #122](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/122) | `3fcf52d` | Pins #38 independently of QuantumOptics |

Review #37 before #38. The two consumers have no dependency on one another. When the upstream changes land, compare the resulting commit with both Lake pins. If a squash or rebase changes the revision, move both consumers together, regenerate the manifests and docs, and rebuild the combined project. The older Bragg branches have independent pins and generated pages. Reconcile imports and regenerate the reference when those branches meet. The statistical mechanics dependency has not moved.

## One calculation across the libraries

[Download the Lake project](https://github.com/TonyXTYan/physlib_ColdAtoms/raw/16dd5c7c7d15b5631c672c3b2d9b8d0d7e21a092/laser-cooling/driven-atom/physlib-driven-atom.zip) · [Checksums](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/16dd5c7c7d15b5631c672c3b2d9b8d0d7e21a092/laser-cooling/driven-atom/SHA256SUMS) · [Numerical tables and figures](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/16dd5c7c7d15b5631c672c3b2d9b8d0d7e21a092/laser-cooling/driven-atom/data)

The proof revisions above are pinned in the archive, so later guide edits can point back to this exact result. The figures, tables and ZIP live on the independent `assets-only` history at `16dd5c7c7d`. Its branch is never merged into the Lean sources.

Extract the archive and change into `physlib-driven-atom/`. Run `python3 verify.py --exact-only` for offline checks, or `lake exe cache get` followed by `python3 verify.py` for the complete library audit. For the numerical replay see the archive's README and [QMKit at the tested revision](https://github.com/TonyXTYan/QMKit/tree/f33b0c1b81ca7e1accac5d2112fbfa56886a59ac). The SHA-256 of the ZIP is `91f6c7a371aa9dd92c37742871068384284fb7fb86cef2b3d21c7aa6279e864b`.

The common convention is ground state first and laser minus atom detuning. Use angular frequencies and the population decay rate Γ. The off-diagonal Hamiltonian element in frequency units is Ω/2. Excitation is Ω²/(Γ² + 2Ω² + 4Δ²). The single-emitter ideal rate is Γ times the excitation. For six equally bright beams at rest, matching Ω² = 3sΓ² matches the total rate. It says nothing about correlations between six coherent drives.

- **The fastest linear cooling** occurs at Δ/Γ = −1/2 and per-beam saturation 1/3. Then α/(ħk²) = 1/12 and the equilibrium energy is ħΓ. A temperature ceiling below this value reduces the optimum intensity. Run `python3 design.py --cap 3/4 --lifetimes 100` to evaluate one such setting.
- **The matched single emitter** at the unconstrained optimum emits a mean of 25 photons in 100 lifetimes. Mandel Q is within 4 × 10⁻²⁴ of −203/800. The probability beyond 200 photons is below 10⁻¹⁷. The proof uses the one-window renewal law and a correction to the long-time approximation. The error estimates concern ideal model quantities.
- **Recoil** uses completed cycles. Balanced beam directions give axial variance per expected photon of 2(ħk)²/3. A travelling wave gives (ħk)²(4/3 + Q). This assumes isotropic emission, fixed conditional kick moments and zero covariance of distinct kicks given the count. The switch-on mean drive impulse has a separate population endpoint term.
- **The two-beam V atom** checks a different geometry. A six-beam approximation cannot be certified by this example. At s = 1 and Δ/Γ = −1/2 the interpolation gets the two stationary rates right at zero speed and underestimates the friction by 18.75%.

## Verification at the proof revisions

```text
QuantumMechanics #37   checked 2001 declarations; standard axioms only: true
QuantumMechanics #38   checked 2092 declarations; standard axioms only: true
QuantumOptics #19      checked 908 declarations; standard axioms only: true
ColdAtoms #122         checked 8985 declarations; standard axioms only: true
PhyslibDrivenAtom      checked 29 declarations; standard axioms only: true
```

The last four groups were also checked in one Lean environment. Local comparisons include 240 quantum channels, 450 transient windows, 768 calibration cases, 12,492 resonant delays, 336 photon sequences, 108 count distributions, 756 six-beam force settings, 1,200 rates and forces at nonzero or zero field, and 1,637 stationary three-level solves. The seven older scattering pages in the change use shorter notation for the unitary group after the new imports.

## Useful next tests

1. Derive joint count laws in adjacent windows and then handle finite efficiency, dark counts and dead time. The present renewal proof covers one ideal window. The timing and background bounds concern two-counter correlations.
2. Allow the momentum to change between jumps and bound the error made by freezing the velocity in the recoil calculation. Compare that error with the proved one per cent friction interval.
3. Include the other magnetic sublevels and transverse beams before using a stationary interpolation for a multilevel cooling experiment. Separate the optical pumping error from the error of the low-speed expansion.
