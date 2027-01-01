import KMeans.Gaussian

/-!
* `KMeans.counterexample` gives a bad exact second-order KKT point for every
  data matrix, every balanced planting and every factor width at least K.
* `KMeans.no_uniform_neighborhood` applies to any approximate criterion which
  includes exact KKT points satisfying the critical-cone curvature condition.
* `KMeans.Mixture.gaussian_hard` proves a strict objective gap and unique
  SDP recovery for Gaussian samples above the separation threshold.
* `KMeans.Mixture.gaussian_counterexample` also gives a strictly positive,
  approximate second-order point far from both the planted matrix and all
  global optima of the log-barrier objective, for a specified range of μ.
* `KMeans.Mixture.noiseless_spurious` gives zero residual in the clean limit.
-/
