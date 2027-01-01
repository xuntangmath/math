import HigherOrderBilevel.Separation
import HigherOrderBilevel.Radius

/-!
# Higher-order smooth bilevel oracle complexity

The main result is `HigherOrderBilevel.Initialized.no_polylog_upper_bound`.
For any fixed finite p ≥ 3 it rules out the proposed joint rate in the
general deterministic primitive-oracle model, even with y*(0) = 0.
`Initialized.initialized_separation` gives the quantitative sequence and
`Initialized.uniform_class` verifies the smoothness and curvature budgets.

The independent theorem `HigherOrderBilevel.no_uniform_budget` concerns
quadratic lower objectives with unrestricted initialization radius.
`bounded_radius_obstruction` and `construction_scale` quantify its scope.
-/
