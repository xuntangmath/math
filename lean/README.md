# Checking the counterexamples

[Catalogue](../CONTENTS.md) · [Formalization metadata](formalization.yaml)

One Lake project contains a separately buildable library for each question. Each library imports only its own modules and external dependencies. The pinned [toolchain](lean-toolchain) and [manifest](lake-manifest.json) select Lean and Mathlib v4.27.0.

## Reproduce the checks

Install [Elan](https://github.com/leanprover/elan), then run the following from the repository root. On a fresh checkout, the second command retrieves the precompiled Mathlib cache.

```sh
cd lean
lake exe cache get
./verify.sh Multiway
```

To build only the proofs, use `lake build Multiway` for one target or `lake build` for the collection. The [verification script](verify.sh) accepts any number of target names. With no arguments it checks all the libraries.

## Formalizations

Click a family number for the statement and sources. The theorem links go to the declaration that refutes the proposed claim.

| Family | Lake target | Main theorem | Checks | Modules | Declarations |
| --- | --- | --- | --- | ---: | ---: |
| [001](../preprints/multiway-matching/README.md) | [`Multiway`](Multiway.lean) | [`counterexample`](Multiway.lean#L30) | [Audit](checks/Multiway/Audit.lean) | 10 | 467 |
| [002](../preprints/xos-static/README.md) | [`XosStatic`](XosStatic.lean) | [`not_logarithmic`](XosStatic.lean#L86) | [Audit](checks/XosStatic/Audit.lean) | 10 | 160 |
| [003](../preprints/sinkhorn-markov/README.md) | [`SinkhornMarkov`](SinkhornMarkov.lean) | [`no_polylog`](SinkhornMarkov.lean#L88) | [Audit](checks/SinkhornMarkov/Audit.lean) | 9 | 272 |
| [004](../preprints/expert-coverage/README.md) | [`ExpertCoverage`](ExpertCoverage.lean) | [`no_polylog_bound`](ExpertCoverage/Separation.lean#L60) | [Audit](checks/ExpertCoverage/Audit.lean) | 18 | 417 |
| [005](../preprints/universal-sgd/README.md) | [`UniversalSGD`](UniversalSGD.lean) | [`no_universal_stochastic_gradient_method`](UniversalSGD/Statement.lean#L158) | [Audit](checks/UniversalSGD/Audit.lean) | 9 | 196 |
| [006](../preprints/splitting-stability/README.md) | [`SplittingStability`](SplittingStability.lean) | [`counterexample`](SplittingStability.lean#L66) | [Audit](checks/SplittingStability/Audit.lean) | 11 | 326 |
| [007](../preprints/low-rank-sos/README.md) | [`LowRankSOS`](LowRankSOS.lean) | [`refutation`](LowRankSOS.lean#L29) | [Audit](checks/LowRankSOS/Audit.lean) | 11 | 302 |
| [008](../preprints/low-rank-kmeans/README.md) | [`KMeans`](KMeans.lean) | [`counterexample`](KMeans/Counterexample.lean#L61) | [Audit](checks/KMeans/Audit.lean) | 18 | 295 |
| [009](../preprints/deep-logistic/README.md) | [`DeepLogistic`](DeepLogistic.lean) | [`no_rate_threshold`](DeepLogistic.lean#L14) | [Audit](checks/DeepLogistic/Audit.lean) | 8 | 197 |
| [010](../preprints/higher-order-bilevel/README.md) | [`HigherOrderBilevel`](HigherOrderBilevel.lean) | [`no_polylog_upper_bound`](HigherOrderBilevel/Separation.lean#L67) | [Audit](checks/HigherOrderBilevel/Audit.lean) | 43 | 1019 |

## What the checks cover

Each audit imports the corresponding library and prints the axioms of its key theorems. The shared [replay program](checks/Replay.lean) loads the external dependencies into a fresh environment and rechecks each local module in dependency order. It verifies that the root imports every source module and rejects project axioms, proof holes and unexpected unsafe or partial declarations.

Lean sometimes emits a separate `_unsafe_rec` implementation for execution. Replay omits these compiler helpers only when the same module contains the safe definition. It checks that definition and the proof terms without the helper. When two modules independently generate the same auxiliary theorem, replay checks both proofs under distinct names. The counts above include those repeated theorem records.

The transitive axiom check allows only `propext`, `Classical.choice` and `Quot.sound`. The checks do not certify the correspondence between a natural-language question and the definitions in Lean.
