# Sign evidence for the moving Bragg pair · 27 December 2026

## Review order

The [earlier flight handoff](../2026-12-27-fast-settling/handoff.md) covers the geometry, source and product-test optimum. Review [Cold Atoms #117](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/117) on top of [#115](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/115), then `formalise/sign-run`. The [statistics](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/d656137d518c8972570a9a85093dd9bde9131350) and [applications](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/8fff1f9a61107a94c13689cda73ebb12750127d3) keep all library pins unchanged. Bring the branches up to date and regenerate the reference in review order.

[Integrated Lake project](https://github.com/TonyXTYan/physlib_ColdAtoms/raw/cd22b42272bd32351458170dce2e163460647ca3/scattering/bragg-integration/physlib-bragg-evidence.zip) · [SHA-256](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/cd22b42272bd32351458170dce2e163460647ca3/scattering/bragg-integration/SHA256SUMS) · [Tally reader and numerical checks](https://github.com/TonyXTYan/physlib_ColdAtoms/raw/e0df2da8d06dace91b5af160c618109d3a544e91/scattering/sharp-evidence/sharp-evidence.zip) · [Geometry calculator](https://github.com/TonyXTYan/physlib_ColdAtoms/raw/e0df2da8d06dace91b5af160c618109d3a544e91/scattering/sharp-evidence/strip-calculator.zip)

## Results

At time **1137.88**, use one centred strip with phase half-width **0.003555875 radians**, full physical shear width **1/80000** and one calibration per arm. The joint admission floor remains 1.40373411654389 × 10⁻⁷. The new count saves **390,926,459,346 incident pairs** at this geometry. It is the least integer meeting the sign-budget inequalities across the four analytic estimates. Any geometry meeting them with at most 360,372,980,986 pairs has one strip. For three or more strips the tuned inequalities require at least 2,206,518,489,584 pairs.

| Flight time | Width | Calibration | S − 2 above | Sign pairs | Product pairs |
| --- | --- | --- | ---: | ---: | ---: |
| 1137.88 | full | per arm | 1.048660250826 × 10⁻⁸ | 333,885,285,084 | 724,811,744,430 |
| 1166.16 | full | per arm | 1.048664301192 × 10⁻⁸ | 333,887,758,169 | 724,817,113,104 |
| [1000,2000] | full | per arm | 1.0458 × 10⁻⁸ | 335,713,353,881 | 730,000,000,000 |
| [1000,2000] | 96–100% | per arm | 1.0039 × 10⁻⁸ | 349,701,410,293 | 760,000,000,000 |
| [1000,2000] | full | per setting | 8.205 × 10⁻⁹ | 616,115,398,312 | 1,340,000,000,000 |
| [1000,2000] | 96–100% | per setting | 7.8768 × 10⁻⁹ | 641,786,873,242 | 1,400,000,000,000 |

Use the physical assumptions from the earlier handoff, including a common correlated input within 10⁻⁹ in L² of the specified shell, calibrated square pulses on the full ladders without further collisions or emission, and independent 85% detection. For fractional width u use |P₀ − P₁| ≤ u/80000000 and |P₁|, |P₂| ≤ 2 × 10⁻⁵ for the total momentum. The time in the interval may be fixed or drawn independently per pair from a common distribution independent of settings and source. The physical strip stays fixed. The model excludes serial drift.

## One decision after the run

Choose one test and incident count in advance. Use independent, identically distributed records with independent fair settings under both hypotheses. Each error is at most 5% under its own hypothesis. Every pair counts, including rejections and detector misses. Only port 1 scores −1. Let M count disagreements and K count disagreements at the fourth setting. Reject if M > 0 and 2K − M ≥ c√M, using c = 1.662 for M ≥ 6400 and 2.5 below. Threshold ties reject. No disagreement means no rejection.

[SignTable](../../../PhyslibColdAtoms/Scattering/SignTable.lean) gives a checked integer decision on all 36 setting and outcome totals. The Python reader in the numerical archive checks the total and the CSV structure. The synthetic 40-record table exercises an exact tie.

## Proof map

- [BellConditioning](../../../PhyslibColdAtoms/Scattering/BellConditioning.lean) derives the nested binomial law of M and K from the product measure. [BellSignErrors](../../../PhyslibColdAtoms/Scattering/BellSignErrors.lean) compares with fair signs under locality and reflects the signs under the alternative.
- [BinomialTails](../../../PhyslibColdAtoms/Scattering/BinomialTails.lean) uses an individual mass bound, a discrete Mills inequality and explicit integer rounding. [BellEnvelope](../../../PhyslibColdAtoms/Scattering/BellEnvelope.lean) averages the large-count error estimate using the first two moments. There is a separate finite argument below 12000 expected disagreements.
- [BellSignBudget](../../../PhyslibColdAtoms/Scattering/BellSignBudget.lean) uses bounds on the CHSH score and fourth correlation evaluated at one common fraction. At admission floor f, excess coefficient z and moment coefficient v, it suffices that `nfz/8 ≥ 420` and `nfz² ≥ 707.56v`.
- [SignDesign](../../../PhyslibColdAtoms/Scattering/SignDesign.lean) and [SignRun](../../../PhyslibColdAtoms/Scattering/SignRun.lean) transfer the old rational lower bound by the ratio 707.56/1536 and exhibit the required witness. [SignTiming](../../../PhyslibColdAtoms/Scattering/SignTiming.lean) covers uncertain times and widths. At known coverage u it suffices that n × u reaches the corresponding full-width count.
- [BellBenchmark](../../../PhyslibColdAtoms/Scattering/BellBenchmark.lean) and [BellBoundary](../../../PhyslibColdAtoms/Scattering/BellBoundary.lean) prove the likelihood comparison on two matched tables with disagreement probability fv and conditional biases 0 and z/(8v). The [external risk calculation](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/e0df2da8d06dace91b5af160c618109d3a544e91/scattering/sharp-evidence/risk.csv) gives 326,771,369,871 pairs as a necessary count for this abstract comparison at time 1137.88. The sign budget lies 2.18% above it. The large numerical crossing is outside Lean. It does not constrain tests on the full records or prove physical realisability of those tables.

## Reproduction

- Statistical library build completed 9,449 jobs. `checked 10093 declarations; standard axioms only: true`
- Integrated library build completed 9,457 jobs. `checked 10130 declarations; standard axioms only: true`
- The regenerated reference covers 448 files. The topic check covered 12,546 links with zero faults.
- The three-library project built 10,012 jobs, verified all 15 pins and checked 2,190 Quantum Mechanics, 831 Quantum Optics, 10,130 Cold Atoms and 91 downstream declarations. The clock result in Quantum Optics is independent of the atom experiment.
- After extraction, run `python3 verify.py --exact-only` for the offline checks. The full `python3 verify.py` after `lake exe cache get` includes the downstream audit and 118 companion axiom reports. The two standalone archives reproduce all new tables, both charts and the fourteen geometry witnesses byte for byte.

## Further work

For a larger gain, investigate admission and the bounds on the fourth correlation while keeping the incident-pair convention fixed. A statistical comparison using all setting-resolved outcomes would need a new lower benchmark. Correlated timing drift and optional stopping would require different sampling arguments.
