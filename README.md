# Readme

This collection contains **nine conjectures and their counterexamples** in optimization, decision-making and learning. Each entry pairs the question and its sources with a mathematical proof guide and a Lean 4 formalization. These works need to be independently verified by human researchers.

Start with the [catalogue](CONTENTS.md) or the [overview PDF](overview.pdf). For a short example, see [why a tree of feasible matches can still give linear regret](preprints/multiway-matching/README.md).

## Reading the results

The [question pages](preprints/) preserve the proposed statements. The source notes record the context in which each question arose. A conjecture can be stronger than the question in the cited paper. Each guide specifies the model and the scope of the refutation. The collection makes no claim of priority.

The proofs and guides were produced with AI assistance. Lean checks the formal statements. Whether they capture every intended interpretation of the questions requires mathematical judgment.

## Checking the proofs

The [Lean library](lean/README.md) uses Lean and Mathlib v4.27.0. The [formalization catalogue](lean/formalization.yaml) maps each guide to its main declarations. With [Elan](https://github.com/leanprover/elan) installed, check the matching example from the repository root with

```sh
cd lean
lake exe cache get
./verify.sh Multiway
```

Run `./verify.sh` without arguments to check all nine libraries.

## Repository layout

I asked the AI to just structure the repo after https://github.com/openai/math to save some time.

See the [history](history.md) for changes to the collection.
