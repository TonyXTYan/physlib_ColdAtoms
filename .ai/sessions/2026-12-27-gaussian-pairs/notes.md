# Gaussian pair and triple fluctuations

The textbook calculation is in `ClassicalField/GaussianPairs.lean` on the branch `formalise/gaussian-quadratic`, from main at `e744c66`. Independent standard circular complex modes have unit mean square. The amplitude sums ordered pairs without a factor of one half. The two Wick contractions coincide for symmetric coefficients. To change the mode variances, supply their square roots as the scales to `pair_variance_scaled`.

The initial targeted audit of the pair calculation passed. A one-mode example gives fourth moment two, and a zero scale gives zero variance.

## Sixth moments

For three amplitudes and three conjugates, integration by parts leaves three fourth moments. Counting the six matches of positions gives multiplicities 1, 2 and 6 when the two index lists agree up to permutation, and zero otherwise. Each surviving term carries three factors of the mode mean squares. The same formula covers a cubic monomial with one conjugate by swapping the two conjugated slots.

The cubic amplitudes sum over ordered triples. Their cross moment allows arbitrary complex coefficients. The variance reduces to six times a weighted sum of squares when the coefficients are invariant under both adjacent swaps. In the two-mode example, only the shared term `x²y` interferes. The mean intensities are 20 for equal unit coefficients and 12 for opposite unit coefficients.

## Verification

The full build passed all 9,083 jobs. The axiom check reported `checked 8789 declarations; standard axioms only: true`. The compiled library generated 319 pages with 6,312 public declarations. Only the Gaussian page and the two reference indices changed. The topic check found 0 faults across 28 pages and 10,083 links. Separate Lean examples checked the four pairing counts, scales zero and two, a mixed monomial, the symmetric array of ones with two unequal scales, and the two intensities above.

```sh
lake --no-cache build
lake --no-cache env lean scripts/CheckAxioms.lean
lake --no-cache env lean --run scripts/AgentDocs.lean
git diff -- docs
python3 scripts/topic_pages.py build/topics
python3 scripts/topic_pages.py --check build/topics
```
