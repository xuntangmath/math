# Acyclic support does not suffice for static priority matching

[Question 001](README.md) · [Lean library](../../lean/Multiway.lean) · [Catalogue](../../CONTENTS.md)

[Multiway.counterexample](../../lean/Multiway.lean) refutes the proposed implication in
the all-queueable i.i.d. model. For every horizon $t$, every static priority
order on any subset of the basic matches satisfies

$$
\mathbb E[\operatorname{OPT}(N(t))-R(t)]\ \ge\ t/80-4.
$$

Here $N(t)$ counts arrivals of each type and $R(t)$ is the cumulative
reward. Lean proves that the integer hindsight optimum equals the fractional
planning optimum for **every** realized count vector. The result therefore
applies to both benchmarks.

## Model and scope

One item arrives per period, independently, with respective probabilities
$(2,3,3,16,16)/40$ for $A,B,C,D,E$. The system starts empty. Every type
can wait. One copy of each listed type is required for a match.

| Match | Reward | Optimal rate |
| --- | ---: | ---: |
| ABC | 3 | 2/40 |
| BD | 1 | 1/40 |
| CE | 1 | 1/40 |

The static LP also allows a zero-reward singleton discard for each type.
Only D and E have positive discard rates, both equal to $15/40$.

A static priority policy takes the highest-ranked currently feasible
match in its fixed menu whenever one exists. This follows the convention
of [Kerimov, Ashlagi and Gurvich, Definition 3.3](https://kerimovsuleyman.github.io/greedyKAG.pdf#page=13).
The proof allows different rankings for each arriving type, arbitrary
history-dependent tie-breaking and arbitrary disposal of leftover items.
The stronger theorem `linear_regret` applies to all greedy rules on a
fixed menu. `Greedy.saturated` and `Greedy.uses_arrival` show that testing
matches involving the new item tests every available match.

If both basic discards receive ranks as well, a D arrival either completes
BD or is discarded, and similarly for E. `basis_priority_iff` proves that
putting a discard before the associated pair removes that pair from the
effective menu. `ranked_priority` and `rankBasis_spec` supply actual policies
for every ranking under the two conventions.

The distinction between executing a feasible match and committing an
item to a future match matters. In [Gupta, Section 2](https://arxiv.org/pdf/2112.04622v3#page=7),
the sum-of-squares policy may reserve items in configuration-specific queues.
Our lower bound does not apply to a rule that can deliberately pass up a
feasible match to reserve its input. A related seven-type obstruction
to greedy execution appears in [Kerimov, Ashlagi and Gurvich, Example 3.2](https://kerimovsuleyman.github.io/batchingKAG.pdf#page=16).
The Lean proof uses the five-type instance above and no external probabilistic
or matching result.

## Proof

**LP and support.** Denote the three match rates by $h,l,r$, the
right-hand side by $q$, and the discard rates by $s_i$. The exact gap
identity is

$$
q_A+q_B+q_C-(3h+l+r)=s_A+s_B+s_C.
$$

Equality forces the first three slacks to vanish. The resulting equations
have the unique solution $h=q_A,\ l=q_B-q_A,\ r=q_C-q_A,\ s_D=q_D-l,\ s_E=q_E-r$.
Their inverse works for every real right-hand side, and these five
coordinates remain strictly positive within $1/160$ of the given rates
in each coordinate. The incidence graph for the matches is the path
D–BD–B–ABC–C–CE–E with the extra leaf A attached to ABC. Adding the
two basic discard activities attaches two more leaves. Mathlib verifies
the augmented graph is a tree and the match-only graph is Berge acyclic.

**Online upper bound.** Suppose both pairs are available on the menu. Set
$V=4R+5(Q_B+Q_C)$. Credit each B or C arrival with 5. After this credit,
the change in $V$ is at most 2 for ABC, −1 for either pair and 0 for
no match. Disposal only decreases this quantity.

If B and C are both absent, the next arrival cannot complete ABC.
Otherwise a waiting B forces BD upon a D arrival, or a waiting C forces
CE upon an E arrival. At least one forced pair therefore has conditional
probability $16/40$ or greater. A triple requires an A, B or C arrival,
of total probability $8/40$. The conditional excess is at most
$2(8/40)-16/40=0$. Thus $\mathbb E[V_t]\le 5(6/40)t$, which gives
$\mathbb E[R_t]\le 3t/16$. Removing BD instead bounds reward by
$2N_A+N_C$, and removing CE bounds it by $2N_A+N_B$. Both have
expectation $7t/40$.

**Hindsight lower bound.** Take $\min(N_A,N_B,N_C)$ triples and then
the maximum numbers of each pair. The loss relative to $N_A+N_B+N_C$
is at most the sum of the positive parts of the four differences
$N_A-N_B, N_A-N_C, N_B-N_D, N_C-N_E$.
For each difference $X=N_i-N_j$, the exponential $(3/2)^X$ starts at
one and its conditional mean multiplier is
$1+p_i/2-p_j/3\le 1$. Because $X_+\le (3/2)^X$ for integer $X$,
each expected loss is at most one. Consequently
$\mathbb E[\operatorname{OPT}]\ge t/5-4$. Subtracting the online
bound gives the claimed linear lower bound.

## Proof files

- [Main theorems](../../lean/Multiway.lean) include uniform failure even for orders
  chosen anew for each horizon, and the bound for finite mixtures of policies.
- [Model](../../lean/Multiway/Model.lean) defines expectations as finite product sums.
- [Planning](../../lean/Multiway/Planning.lean) and [Support](../../lean/Multiway/Support.lean)
  check uniqueness, nondegeneracy, stability and acyclicity.
- [Hindsight](../../lean/Multiway/Hindsight.lean) and [Imbalance](../../lean/Multiway/Imbalance.lean)
  prove the exact benchmark and its expected lower bound.
- [Policy](../../lean/Multiway/Policy.lean), [Drift](../../lean/Multiway/Drift.lean),
  [Regret](../../lean/Multiway/Regret.lean) and [Discards](../../lean/Multiway/Discards.lean)
  prove the online bounds and the two impossibility statements.

The reference is Varun Gupta, [*Greedy Algorithm for Multiway Matching with
Bounded Regret*](https://arxiv.org/abs/2112.04622v3), arXiv:2112.04622v3,
25 July 2022.

## Check this proof

From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake exe cache get
./verify.sh Multiway
```

The cache step is needed only on a fresh setup. The [audit](../../lean/checks/Multiway/Audit.lean) reports theorem dependencies. The [kernel replay](../../lean/checks/Replay.lean) checks the local declarations again using just the external imports. See the [verification notes](../../lean/README.md) for details.
