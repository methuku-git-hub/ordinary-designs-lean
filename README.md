# Hitting times for designs of fixed index in Lean

This repository develops Paper I, *Hitting times for designs of fixed index in random uniform hypergraphs*, using Lean 4 and Mathlib. The formal target shared with Paper II is [`Designs.Prescribing`](OrdinaryDesigns/Shared.lean). **The proof of Lemma 2 is open.** The [Lean proofs](Solution.lean) reduce Lemma 2 to two explicit intermediate results, prove Theorem 1 assuming only Lemma 2, and prove Corollary 3 assuming only Theorem 1.

## Proof dependencies

The goal is an unconditional proof of Lemma 2. Theorem 1 and Corollary 3 are stated as implications so that the two dependencies can be checked separately.

| Paper I | Checked result | Hypotheses still used |
|---|---|---|
| Lemma 2, p. 5 | [`prescribing_of_unit_and_checks`](OrdinaryDesigns/Near.lean) | [`Residual.UnitRows`](OrdinaryDesigns/Resources.lean) and [`SparseChecks`](OrdinaryDesigns/Checks.lean), both open |
| Theorem 1, p. 4 | [`ordinary_of_prescribing`](OrdinaryDesigns/TheoremOne.lean) | Lemma 2 alone |
| Corollary 3, p. 6 | [`window_of_ordinary`](OrdinaryDesigns/CorollaryThree.lean) | Theorem 1 alone |

```lean
theorem lemmaTwoReduction : Residual.UnitRows → SparseChecks → Prescribing :=
  prescribing_of_unit_and_checks
theorem theoremOne : Prescribing → Ordinary := ordinary_of_prescribing
theorem corollaryThree : Ordinary → Window := window_of_ordinary
```

The [Paper II repository](https://github.com/methuku-git-hub/resolvable-designs-lean) imports `OrdinaryDesigns.Shared` from a pinned commit. Lemma 2 is the only mathematical result intended for export. Its statement does not mention either of the two open inputs.

## The mathematical statement

In a uniform ordering of the allowed $k$-subsets of $[n]$, let $H_j$ consist of the first $j$ blocks. For an index $v$, let $\tau_v$ be the first rank at which every $t$-subset lies in at least $v$ blocks. A simple design of index $v$ covers each such row exactly $v$ times.

* **Lemma 2.** Prescribe a family of sparse packings for each increment of an admissible schedule. Outside one exceptional set, the rules choose pairwise block-disjoint designs from the ordered prefixes at the cumulative hitting times. Each design contains a member of the prescribed family.
* **Theorem 1.** With high probability, a design first appears at $\tau_v$ for every admissible $v\le h$ simultaneously. Every admissible schedule bounded by $h$ can be realized by rules on ordered prefixes.
* **Corollary 3.** In the binomial model the target probability is $\exp(-\Psi(p))+o(1)$, with complete-host limit $\exp(-e^{-x})$ in the critical window.

## Exact Lean statement

The shared module [OrdinaryDesigns/Shared.lean](OrdinaryDesigns/Shared.lean) contains the following proposition.

```lean
def Prescribing : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    ∃ J : ℕ, J ≥ 2 ∧ ∀ K u : ℕ, K ≥ 1 → u ≥ 1 →
      ∃ n₀ : ℕ, n₀ ≥ k ∧ ∀ n ≥ n₀,
        ∀ a : Schedule h, Valid n k t a →
        ∀ F : Family n k, J * K * delta t F ≤ B n k t →
        ∀ P : Stage a → Set (Family n k), (∀ i, PackingHyp t J K (P i)) →
        ∃ Φ : Rules n k a, Except u F (Success t a (fun i => ContainsPacking (P i)) Φ)
```

A `Family n k` is a finite set of distinct $k$-subsets. In (2.1), `ListBound` counts positions in a function from `Fin l`. The list can repeat packings and is selected after the test family of prohibited blocks. The empty test is included. For $t=1$ the empty packing must belong to each family. The small degree condition on the forbidden host uses $\Delta_t$, while the test in (2.1) uses $\Delta_1$.

In (2.2), `Tau` means equality with a finite first rank. If the minimum is empty, there is no such rank. `Success` evaluates each rule on the ordered list `w.take (j i)` and requires the resulting design to lie in its underlying block set and contain a prescribed packing. `Except` applies the integer error bound to one set of orderings.

## Proof entry point

[TheoremOne.lean](OrdinaryDesigns/TheoremOne.lean) uses $K=1$ and the single empty packing. A union bound over the finite type of schedules gives one simultaneous event. Minimizing the number of failures fixes one system of rules for each order and host before the error tolerance is specified. At a single admissible index, a design forces the minimum degree, proving the reverse hitting-time inequality. The [comparison statement](Challenge.lean) has three deliberate proof holes in a separate module. It makes the natural-number lattice instance in `delta` explicit to match the term elaborated in the shared module. [Solution.lean](Solution.lean) imports only the proof modules.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v OrdinaryDesigns Solution
python3 scripts/check_challenge.py
lake comparator
```

The comparison covers all three implications listed above. The third-party dependencies and toolchain are pinned. This is an incomplete formalization. No submission has been made to Palomar.

## Guide to the proof

### Lemma 2

1. [Lists](OrdinaryDesigns/Lists.lean) states Lemma 4 with replacement, forbidden entries and the bound on the distinct covered rows. It proves the saturation argument and checks the forbidden-family bound at a later stage.
2. [Stages](OrdinaryDesigns/Stages.lean) recursively selects completions. It proves the accumulated index, equality of the proposed ranks with the true hitting times, disjointness and replay on the available prefixes.
3. [Counting](OrdinaryDesigns/Counting.lean) and [Reduction](OrdinaryDesigns/Reduction.lean) prove the conditional error bounds, the union bound and the choice of one fixed tape. [Refill](OrdinaryDesigns/Refill.lean) proves the joint array count and containment by a coordinatewise involution on a restricted batch paired with a fresh batch.
4. [Incidence](OrdinaryDesigns/Incidence.lean), [Prohibitions](OrdinaryDesigns/Prohibitions.lean) and [Demands](OrdinaryDesigns/Demands.lean) prove the flag count, admissibility, the point-degree test with $J\ge4$ for $t\ge2$, divisibility after subtracting the actual loads, and reconstruction from fresh blocks.

[Split](OrdinaryDesigns/Split.lean) and [Completion](OrdinaryDesigns/Completion.lean) further reduce Lemma 4 to `SamplePacking` and `SolveResidual`. They split each list into two independent parts, use the first to choose the packing and the second for the actual residual demands, and account for both errors. The sampling input now has an unconditional proof. The residual-demand input has been reduced to its one-copy case.

[Sampling](OrdinaryDesigns/Sampling.lean) proves `sample_packing` directly for sampling with replacement. It gives the consequence of Lemma 11 needed for the first part of Lemma 4. The other variants of Lemma 11, including its output-law bound, are separate statements.

* [Overlay](OrdinaryDesigns/Overlay.lean) overwrites one designated row per block of a packing in a single column of independent draws. For a pair of packings, a collision is encoded by one column and one extra letter for each common block.
* [SecondMoment](OrdinaryDesigns/SecondMoment.lean) and [OneDraw](OrdinaryDesigns/OneDraw.lean) use Cauchy–Schwarz and (2.1) to bound the number of positions for which no small intersection suffices.
* [Retry](OrdinaryDesigns/Retry.lean) and [Fragments](OrdinaryDesigns/Fragments.lean) keep a subset of each surviving position's original packing. Its union with the exposed columns covers some original packing. Iterating the contraction gives failure probability at most $n^{-2}$ for every $m$ with $n\le 2^{\kappa m}$, once $J$ is large enough.

[Conditioning](OrdinaryDesigns/Conditioning.lean) proves the uniform law for each new list conditional on the seeds and all earlier lists. [Marked](OrdinaryDesigns/Marked.lean) derives the required experiment from the raw observations and their conditional counting law.

[Shuffle](OrdinaryDesigns/Shuffle.lean), [DrawPrefix](OrdinaryDesigns/DrawPrefix.lean) and [Tape](OrdinaryDesigns/Tape.lean) prove the online coupling by a bijection on a uniform word and a uniform allowed ordering. A new allowed block uses the next entry of the ordering. Old and forbidden draws leave the ordering untouched. The proof includes replay up to each draw position, conversion to distinct-block rank and the exact count for every event. [Replacement](OrdinaryDesigns/Replacement.lean) derives the reserved law from the ability to overwrite the selected coordinates and restore them while preserving the observed data.

[Checks](OrdinaryDesigns/Checks.lean) joins these arguments. What remains for the marked process is to construct the observable checks and seeds, prove that the reserved slots permit the replacements, and bound the probability of failure under independent draws as in §§3–4.1. These requirements form `SparseChecks`. In particular the passing observations have to allow replacements even when the high-probability event used for the estimates is not observable.

### Bounded demands

[Resources](OrdinaryDesigns/Resources.lean), [Layer](OrdinaryDesigns/Layer.lean) and [Induction](OrdinaryDesigns/Induction.lean) give a list-only induction on the maximum demand. For a maximum of at least two, take a partial packing outside the exceptional set. Among untouched rows, serve those still at maximum demand once. All other rows that these requests use can afford a second block. Subtract the actual degrees and use fresh lists for the lower maximum. This argument reduces the residual task to a one-copy decomposition, a near-packing estimate and a sparse-request estimate.

[Requests](OrdinaryDesigns/Requests.lean) proves the sparse-request estimate unconditionally. [Capacity](OrdinaryDesigns/Capacity.lean) charges outstanding requests to their roots in advance. [Choices](OrdinaryDesigns/Choices.lean) counts the candidates that would exceed a capacity. [Greedy](OrdinaryDesigns/Greedy.lean) verifies the extension step and [RowDraw](OrdinaryDesigns/RowDraw.lean) bounds the first failure by swapping the current list with an independent copy.

[Near](OrdinaryDesigns/Near.lean) derives the near-packing estimate from `UnitRows`. [Padding](OrdinaryDesigns/Padding.lean) finds a nearby order $z\ge n$ admissible at index one. The sparse-request theorem supplies an auxiliary packing covering all prescribed missing rows. On the enlarged point set, solve for the rows outside that packing. [PadLists](OrdinaryDesigns/PadLists.lean) couples the two list distributions by an involution. [Restrict](OrdinaryDesigns/Restrict.lean) shows that discarding blocks meeting added points costs at most $(z-n)(k-t+1)$ covered rows at any old $(t-1)$-set.

Thus the one remaining list result is [`UnitRows`](OrdinaryDesigns/Resources.lean). It asks for a simple decomposition of a divisible zero-one demand vector close to the complete set of rows. With $n\le 2^{\kappa m}$ it must use only the independent lists, respect the forbidden blocks and have failure probability at most $n^{-M}$ for each fixed positive exponent $M$. This includes a substantial part of the decomposition problem in §§5–13 and the appendices. The full output-law assertions of those sections are not claimed here.

### Corollary 3

[PrefixCount](OrdinaryDesigns/PrefixCount.lean) and [Binomial](OrdinaryDesigns/Binomial.lean) derive the exact independent-retention law and the uniform replacement error for every $0\le p\le1$. [Window](OrdinaryDesigns/Window.lean) gives the asymptotic statements. [Scales](OrdinaryDesigns/Scales.lean) and [Critical](OrdinaryDesigns/Critical.lean) prove the complete-host mean limit including the factorial correction. [CorollaryThree](OrdinaryDesigns/CorollaryThree.lean) proves the no-deficiency estimate uniformly over all permitted hosts, even without admissibility. Its proof differs from the manuscript's factorial-moment argument. [ProductLaw](OrdinaryDesigns/ProductLaw.lean) proves Harris's inequality for the finite product law, giving the lower bound on the probability of no deficient rows. [PrivateRows](OrdinaryDesigns/PrivateRows.lean) estimates the effect of deleting the shared candidates when a row is added. [Avoidance](OrdinaryDesigns/Avoidance.lean) iterates the estimate up to a fixed cutoff on the expected number of deficient rows. [RowEstimates](OrdinaryDesigns/RowEstimates.lean) controls the overlap and tails uniformly.

The default build checks the proof modules and `Solution`. The challenge is built separately by the comparator. The local comparison uses the Lean kernel and NanoDa. On the development machine the comparator sandbox was disabled. This does not establish a hosted verification time.

## Review and registration

The Lean development was written with OpenAI Codex from the supplied English manuscript. The sampling, bounded-demand and binomial arguments described above include alternative proofs. The independent statement comparison checks the Lean declarations. Mathematical review against the manuscript remains a separate task.

For the intended [Palomar submission](https://palomar-registry.org/how-to-submit), the first comparison target should become a proof of `Prescribing` with no hypotheses. The two applications can retain their conditional statements. The current private repository has no release licence or final submission metadata.
