# Two-gate photon counting with shelving and recoil · 27 December 2026

## Where to resume

The [combined project](https://github.com/TonyXTYan/physlib_ColdAtoms/raw/f8ae72456877a1961d3285aa75f9e70e2b20df25/laser-cooling/quiet-windows/physlib-quiet-windows.zip) is a small independent Lake project with Lean proofs, an offline calculation, a CSV reader and an optional numerical replay. Unpack it, enter `physlib-quiet-windows` and start with `python3 verify.py --exact-only`. Run `python3 verify.py` for the Lake build, dependency checks and declaration audit. The README gives the QMKit replay command.

| Review | Proof revision | Base and dependency |
|---|---|---|
| [QuantumMechanics #40](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/40) | `6706dc7` | Above [#38](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/38). Shelving lives under `AtomicPhysics`. |
| [QuantumOptics #20](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/20) | `8b52dad` | Above [#19](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/19). Uses the previous atom pin. |
| [QuantumOptics #21](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/21) | `212adf2` | Above #20. Updates the quantum mechanics pin to #40. |
| [ColdAtoms #125](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/125) | `5803266` | Above [#122](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/122). Uses #40 independently of QuantumOptics. |

Review #40 and #20 in parallel, then #21. The recoil review can proceed alongside the optics reviews. The archive pins the ColdAtoms proof revision immediately before the guide and handoff links. If a squash or rebase changes the upstream SHA, recheck the downstream pins and build the consumer again before publishing a new snapshot. Preserve the previous [driven-atom handoff](../2026-12-27-driven-atom/handoff.md).

The [figures and tables](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/f8ae72456877a1961d3285aa75f9e70e2b20df25/laser-cooling/quiet-windows/data) are on the independent `assets-only` history at `f8ae72456877a1961d3285aa75f9e70e2b20df25`. Keep that history separate and add a fresh commit for any later snapshot. The [SHA-256 file](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/f8ae72456877a1961d3285aa75f9e70e2b20df25/laser-cooling/quiet-windows/SHA256SUMS) covers the archive and each external asset. The ZIP digest is `7267fc6d15fdfa5463baf0b7ebb6df2688808eb403a4fb12ff8aa952d02f7307`.

## Main result

The stationary two-level and shelving models give exactly 2.7 clicks per gate. Keep the drive on for 20 live lifetimes, ten unobserved lifetimes and 20 more live lifetimes. Count the bright channel only, with efficiency 1/2 and independent Poisson background of 1/100 per live lifetime. The experiment is repeated with fresh independent preparations.

* `Detector.matched_records` gives the stationary means and separates the probabilities of two empty gates. The two-level drive is one. The shelving source has squared drive 25/12, branching fraction 1/100 and return rate 1/100. Both use detuning −1/2 and unit population decay.
* In the consumer, `Motion.flux` bounds the motion by the excited population at each label, including missed photons. `Motion.empty_bound` charges any high-level contribution to the unconditional tail. `Motion.Grid.unbounded_sum` and `travelling_test` remove momentum saturation for a forward beam with three emission cosines and recoil at most 1/4500. The moving source can have different means.
* `Experiment.count_law` derives the binomial statistic from complete pairs. At least three empty pairs in 60 flags shelving. At the closed endpoints 0.0134 and 0.1026, both conditional errors are below 4.683%. `Decision.no_shorter` applies to deterministic thresholds on this statistic using these endpoint bounds. The five-of-90 comparison still works at 0.02 and 0.10.
* The numerical replay gives 0.00339537 for the fixed two-level source, 0.00341421 with maximum recoil and 0.118478 for the fixed shelving source. A product of the shelving marginals gives only 0.0432992. The detectors have no dead time or correlated background.
* The separate six-beam mean bound needs the scattering rate at the current velocity in the stationary model. The aligned-kick example fixes the one-time count marginals. The moving quantum detector uses its own internal dynamics.

## Verification at the proof revisions

```text
QuantumMechanics #40   checked 2163 declarations; standard axioms only: true
QuantumOptics #20      checked 1006 declarations; standard axioms only: true
QuantumOptics #21      checked 1084 declarations; standard axioms only: true
ColdAtoms #125         checked 9092 declarations; standard axioms only: true
PhyslibQuietWindows    checked 260 declarations; standard axioms only: true
```

The joint build checks 15 pinned packages. The numerical replay uses public QMKit at `f33b0c1b81ca7e1accac5d2112fbfa56886a59ac`. The 305-bin approximation has a proved momentum truncation error below 4 × 10⁻³¹ for any count event. Solver roundoff, angular discretisation and the unbounded count mean are separate issues.

## Useful next tests

1. Give the shelving atom a momentum label, including a direction law for the dark decay and return. Check when the dark survival lower bound and mean matching survive.
2. Allow detector dead time or afterpulsing. The factorised generating function and cancellation of independent background need replacing when the counter carries memory across gates.
3. Compare a continuous angular emission law with the three-point law. Agreement of the first two axial moments alone cannot certify the full distribution.
4. Compare complete-record decisions with counting only empty pairs. Any new sample-size claim needs its own error proof and assumptions on preparation and calibration.
