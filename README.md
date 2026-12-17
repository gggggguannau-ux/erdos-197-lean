# Erdős problem 197 in Lean 4

**The answer is no.** Partition the natural numbers into two sets and list each set in any one-sided order. In at least one list there are positions `i < j < k` whose entries satisfy `aᵢ + aₖ = 2 aⱼ`. The positions need not be consecutive. Both increasing and decreasing progressions count.

[Problem 197](https://www.erdosproblems.com/197) · [JSP-000186](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0101-0200.md#JSP-000186) · [Final theorems](Solution.lean) · [Definitions](Statement.lean)

## What is proved

* `Erdos197.erdos_197` negates the full existence statement in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/c11508210912a7984671a77979dfd16aa72e4648/FormalConjectures/ErdosProblems/197.lean). The partition is expressed by `IsCompl A B`. Each enumeration is a bijection from the naturals onto the corresponding subtype. The [three AP definitions](https://github.com/google-deepmind/formal-conjectures/blob/c11508210912a7984671a77979dfd16aa72e4648/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean) are reproduced locally. The question is a proposition in this project. No answer is assumed.
* `Erdos197.any_ranks` covers arbitrary colour classes, including a finite or empty one. Give each integer a Boolean colour and a natural-number position, injective within its colour. The theorem produces three values of one colour with strictly increasing positions and twice the middle value equal to the sum of the other two. A one-sided enumeration supplies these positions by taking inverse indices. The proof allows gaps in the indices.
* `Erdos197.ap_three` proves that the list definition is equivalent to the three-index equation. `Erdos197.question_iff_ranks` proves both directions of the rank reformulation. Translating every value by one takes the nonnegative convention to the positive convention and preserves the equation.

## Build and verify

Use Git and Elan. Start in a fresh checkout of the selected commit, with this README in the current directory. The toolchain is [Lean 4.33.0](lean-toolchain). [Lake](lakefile.toml) pins [mathlib](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d) to `db584cd6d46c92f209a44c0f1c829460d327499d`. Keep the [manifest](lake-manifest.json) for the transitive dependencies.

```sh
lake exe cache get
lake build Solution
lake env lean -DwarningAsError=true Solution.lean
```

The last command checks both targets and prints their complete axiom dependencies.

```text
'Erdos197.erdos_197' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos197.any_ranks' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For an additional kernel replay of every project module, run this loop in a POSIX shell after the build. Running one module at a time limits memory consumption. The checker replays the declarations of each module against its imports using the Lean kernel.

```sh
for mod in Statement DiscreteDrift SampleOrders Density CompactModel TripleCounts RankOrder WordEstimates EndLimits FixedEnds LineGeometry PhaseStripes TimeBalance StripeMotion WidthClasses Rationality Classification Solution
do
  lake env leanchecker -v "$mod" || exit 1
done
```

## How the proof fits together

The main mathematical source is Peilin Liu, [*Two enumerations cannot avoid monotone three-term arithmetic progressions*](https://github.com/peilinliu66-dev/number-theory-notes/blob/0a3d2157e9585f0a004c92f7a3e72e67188fbe49/JSP-000186.tex), version 1, 13 December 2026, Theorem 1 in §1 and the argument through §10. The formal proof follows the mathematical strategy with changes in the estimates and the final contradiction. The section references below describe the ideas used.

| Sections | Lean files | Role in the proof |
| --- | --- | --- |
| 1 | [Statement](Statement.lean) | Encode an avoiding order by its colours and ranks. In a monochromatic progression the middle rank must be an extreme. |
| 2–3 | [SampleOrders](SampleOrders.lean), [Density](Density.lean) | Use cut and parity estimates to get approximate binary orders on dense samples. Force positive lower density of both colours in every fixed progression on scaled intervals. |
| 4 | [CompactModel](CompactModel.lean), [TripleCounts](TripleCounts.lean), [RankOrder](RankOrder.lean) | Retain time, residues, phases, colour and score in a limit. Transfer the count of ordered triples to that limit and recover the rank constraint. |
| 5 | [WordEstimates](WordEstimates.lean), [EndLimits](EndLimits.lean), [FixedEnds](FixedEnds.lean) | Transfer the early-index comparison and exclude simultaneous fixed ranks at an end. |
| 6–7 | [LineGeometry](LineGeometry.lean), [PhaseStripes](PhaseStripes.lean), [TimeBalance](TimeBalance.lean) | Use line geometry, packing and balance to obtain half-circle patterns. |
| 8–9 | [StripeMotion](StripeMotion.lean), [WidthClasses](WidthClasses.lean), [Rationality](Rationality.lean), [Classification](Classification.lean) | Control the motion and widths, prove rationality of the limiting frequency and determine the residue classes and signs. |
| 10 | [Solution](Solution.lean), [DiscreteDrift](DiscreteDrift.lean) | Transfer the open half-circle prediction back to finite words. Compare square waves on a 33-term progression. The rounded increments would have to agree while the real phases separate. |

To read the proof backwards, start with `Erdos197.erdos197`. The rank encoding would give an avoiding order. Its colour word has square-wave approximations by `Erdos197.Avoiding.approx`, whereas `Erdos197.no_square_approx` rules these out for every word.

## Attribution

Peilin Liu is credited for the mathematical argument above ([submission #5796](https://github.com/TheJustinSunPrize/awards/pull/5796)). The finite comparison also uses ideas of Arun Sharma, [*Enumerating permutations that avoid three term arithmetic progressions*](https://doi.org/10.37236/152). See also the [alternative written argument by Cinna Davis](https://itsdavis.com/solved-conjectures/results/erdos-197-two-set-permutations/).

The submitting repository owner initiated this formalization project, required a search for competing formalizations and specified the full-scope verification requirements. OpenAI Codex selected the problem, wrote the Lean development, adapted the arguments and ran the verification checks. The owner submits the AI-assisted formalization only. No mathematical solver credit is claimed here.

The problem statement and AP definitions in [Statement](Statement.lean) are adapted from the linked Formal Conjectures sources, copyright 2025 and 2026 The Formal Conjectures Authors, under [Apache 2.0](LICENSE).
