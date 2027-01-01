import ExpertCoverage.Limit
import ExpertCoverage.SplitRate
import ExpertCoverage.Clipping

/-!
# Counterexamples to the proposed near-expert bound

* `ExpertCoverage.published_failure` computes the asymptotic loss of the
  published empirical Bernstein algorithm for explicit parameter settings.
* `ExpertCoverage.separation` and `ExpertCoverage.no_polylog_bound` disprove
  the rate for a class of Bernstein radii, including `li` and `additive`.
* `ExpertCoverage.Split.separation` proves the corresponding expected loss
  separation for logarithmically many fresh blocks with policy retention.
-/
