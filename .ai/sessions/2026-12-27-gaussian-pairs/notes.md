# Gaussian pair fluctuations

The textbook calculation is in `ClassicalField/GaussianPairs.lean` on the branch `formalise/gaussian-quadratic`, from main at `e744c66`. Independent standard circular complex modes have unit mean square. The amplitude sums ordered pairs without a factor of one half. The two Wick contractions coincide for symmetric coefficients. To change the mode variances, supply their square roots as the scales to `pair_variance_scaled`.

The module and its dependency imports passed the targeted audit (`checked 342 declarations; standard axioms only: true`). A one-mode example gives fourth moment two, and a zero scale gives zero variance. The reference page was generated from the compiled module. The combined indices used the prior generated entries for unchanged modules. Topic checking reported zero faults. Before integration regenerate all pages from the full library and check the diff, especially after other open branches land.

```sh
lake build
lake env lean scripts/CheckAxioms.lean
lake env lean --run scripts/AgentDocs.lean
git diff -- docs
```
