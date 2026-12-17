# Hitting times for designs in random hypergraphs

*Dong Yeap Kang, Hyunwoo Lee and Abhishek Methuku*

**Paper I · Lean 4 formalization**

Lemma 2, Theorem 1 and Corollary 3 are proved in Lean with Mathlib. [Proof dependencies](#proof-dependencies) · [Lean statements](#exact-lean-statement) · [Guide to the proof](#guide-to-the-proof)

## Abstract

Fix integers $k>t\ge 1$ and $\lambda\ge 1$. Let $n$ tend to infinity through values satisfying the necessary divisibility conditions for a $t\text{-}(n,k,\lambda)$ design. Expose the $k$-subsets of an $n$-element set one at a time in a uniformly random order. We prove that, with high probability, a simple $t\text{-}(n,k,\lambda)$ design first appears exactly when every $t$-set has been covered at least $\lambda$ times. For $\lambda=1$, this determines the hitting time for Steiner systems.

As a consequence, we determine the sharp threshold and the limiting probability throughout the critical window for the existence of such a design in the binomial random hypergraph. Write $N=\binom{n}{t}$ and $B=\binom{n-t}{k-t}$. For each fixed real $x$, if

$$
pB=\log N+(\lambda-1)\log\log N-\log((\lambda-1)!)+x,
$$

then the probability that the random $k$-uniform hypergraph contains such a design tends to $\exp(-e^{-x})$.

Under suitable spread and avoidance conditions, we can further require the design to contain a member of a prescribed family of sparse packings. This lemma is one of the key ingredients of our result and another companion paper on resolvable designs.

## Proof dependencies

**Lemma 2 is proved unconditionally.** We state the two applications as implications to make their precise dependencies visible. [Solution.lean](Solution.lean) also composes the proofs to give unconditional results.

| Paper I | Lean declaration in `Designs` | Mathematical input |
|---|---|---|
| Lemma 2, p. 5 | [`lemmaTwo`](OrdinaryDesigns/LemmaTwo.lean) | None |
| Theorem 1, p. 4 | [`theoremOne`](Solution.lean) | Lemma 2 alone |
| Corollary 3, p. 6 | [`corollaryThree`](Solution.lean) | Theorem 1 alone |

```lean
theorem lemmaTwo : Prescribing := prescribing_of_construction Masks.reserves
theorem theoremOne : Prescribing → Ordinary := ordinary_of_prescribing
theorem corollaryThree : Ordinary → Window ∧ SharpThreshold :=
  fun main => ⟨window_of_ordinary main, sharp_of_ordinary main⟩
```

The unconditional conclusions are `Designs.ordinary : Ordinary` and `Designs.window_and_threshold : Window ∧ SharpThreshold`. [Audit.lean](Audit.lean) prints the axioms of the three comparison targets, the unconditional conclusions and intermediate lemmas.

### Using Lemma 2 in Paper II

The [Paper II repository](https://github.com/methuku-git-hub/resolvable-designs-lean) uses [`OrdinaryDesigns.Shared`](OrdinaryDesigns/Shared.lean) for the common definitions and the exact proposition `Designs.Prescribing`. The module below exports its proof. The only mathematical result Paper II needs from this repository is `Designs.lemmaTwo`.

```lean
import OrdinaryDesigns.LemmaTwo

example : Designs.Prescribing := Designs.lemmaTwo
```

For a separate comparison assuming Lemma I.2, importing only `OrdinaryDesigns.Shared` gives the identical statement without compiling the proof. The two entry points use the same definitions, including (2.1), (2.2) and the quantifiers in their manuscript order.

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

The comparator checks the unconditional lemma and both implications. The third-party dependencies and toolchain are pinned. No submission has been made to Palomar.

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

### Sparse exceptional rows

[**SparseChecks**](OrdinaryDesigns/SparseChecks.lean) proves the marked-process input unconditionally. [Checks](OrdinaryDesigns/Checks.lean) uses it in the coupling to orderings.

* [Cuts](OrdinaryDesigns/Cuts.lean) proves the stopping and prefix properties. [Stock](OrdinaryDesigns/Stock.lean) reserves $h$ distinct early blocks at each well-supplied exceptional root. For the other roots, isolation allows [Pools](OrdinaryDesigns/Pools.lean) to use all incident blocks as they arrive. [Slices](OrdinaryDesigns/Slices.lean) removes earlier choices before each stage.
* [Marks](OrdinaryDesigns/Marks.lean) and [Slots](OrdinaryDesigns/Slots.lean) find disjoint uninspected positions. [Overwrite](OrdinaryDesigns/Overwrite.lean) and [Observe](OrdinaryDesigns/Observe.lean) prove the reversible replacement and replay laws. [FlagTape](OrdinaryDesigns/FlagTape.lean) and [ObservableChecks](OrdinaryDesigns/ObservableChecks.lean) transfer the counts exactly to the sample space used in the ordering argument.
* [LowerTail](OrdinaryDesigns/LowerTail.lean) handles adaptive increments with exposed positions. [Increment](OrdinaryDesigns/Increment.lean) counts distinct allowed blocks directly. [Paths](OrdinaryDesigns/Paths.lean) and [Crowding](OrdinaryDesigns/Crowding.lean) count paths allowing reuse of exposed draws. [ManyRoots](OrdinaryDesigns/ManyRoots.lean) uses a fixed factorial moment for the simultaneous bound on all assignments. [Vacancy](OrdinaryDesigns/Vacancy.lean) proves the second-moment estimate at the lower cut.
* [FiniteBound](OrdinaryDesigns/FiniteBound.lean) combines these estimates. [ClockBounds](OrdinaryDesigns/ClockBounds.lean) chooses the cut positions and list lengths. [Envelope](OrdinaryDesigns/Envelope.lean) proves that the uniform error bound tends to zero. [DrawConstants](OrdinaryDesigns/DrawConstants.lean) checks the order of choices, including the list exponent before the forbidden-family tolerance.

### Bounded demands

[Resources](OrdinaryDesigns/Resources.lean), [Layer](OrdinaryDesigns/Layer.lean) and [Induction](OrdinaryDesigns/Induction.lean) give a list-only induction on the maximum demand. For a maximum of at least two, take a partial packing outside the exceptional set. Among untouched rows, serve those still at maximum demand once. All other rows that these requests use can afford a second block. Subtract the actual degrees and use fresh lists for the lower maximum. This argument reduces the residual task to a one-copy decomposition, a near-packing estimate and a sparse-request estimate.

[Requests](OrdinaryDesigns/Requests.lean) proves the sparse-request estimate unconditionally. [Capacity](OrdinaryDesigns/Capacity.lean) charges outstanding requests to their roots in advance. [Choices](OrdinaryDesigns/Choices.lean) counts the candidates that would exceed a capacity. [Greedy](OrdinaryDesigns/Greedy.lean) verifies the extension step and [RowDraw](OrdinaryDesigns/RowDraw.lean) bounds the first failure by swapping the current list with an independent copy.

[Near](OrdinaryDesigns/Near.lean) derives the near-packing estimate from `UnitRows`. [Padding](OrdinaryDesigns/Padding.lean) finds a nearby order $z\ge n$ admissible at index one. The sparse-request theorem supplies an auxiliary packing covering all prescribed missing rows. On the enlarged point set, solve for the rows outside that packing. [PadLists](OrdinaryDesigns/PadLists.lean) couples the two list distributions by an involution. [Restrict](OrdinaryDesigns/Restrict.lean) shows that discarding blocks meeting added points costs at most $(z-n)(k-t+1)$ covered rows at any old $(t-1)$-set.

These steps reduce the task to [`UnitRows`](OrdinaryDesigns/Resources.lean). It asks for a simple decomposition of a divisible zero-one demand vector close to the complete set of rows. With $n\le 2^{\kappa m}$ it must use only the independent lists, respect the forbidden blocks and have failure probability at most $n^{-M}$ for each fixed positive exponent $M$. This includes a substantial part of the decomposition problem in §§5–13 and the appendices. The full output-law assertions of those sections are not claimed here.

### Sampling in two ranges

[Transfer](OrdinaryDesigns/Transfer.lean) proves a form of §6 directly on independent lists. Labels may record an entire history. A positive label specifies a packing, and only this packing has to be found. The coefficient for tests of at most $n^t/D$ blocks is fixed before the all-test bound and $D$ are chosen.

* [Colored](OrdinaryDesigns/Colored.lean) and [Alignment](OrdinaryDesigns/Alignment.lean) assign each block a column. Only coincidences in both block and column enter the second moment. [WideDraw](OrdinaryDesigns/WideDraw.lean) and [WideFragments](OrdinaryDesigns/WideFragments.lean) use a constant number of columns to reduce the rank. [TwoScales](OrdinaryDesigns/TwoScales.lean) then uses the smaller tests on the remaining columns.
* [Quantize](OrdinaryDesigns/Quantize.lean) gives integer multiplicities on any set of labels with at least half the mass. [Allocation](OrdinaryDesigns/Allocation.lean) and [Domination](OrdinaryDesigns/Domination.lean) prove that the successful output on every label has mass at most twice its original mass, averaged over the lists. The error bound is $n^{-M}$.
* [Prepared](OrdinaryDesigns/Prepared.lean) uses the transfer theorem to finish a one-copy decomposition given a suitable distribution of completing packings from earlier columns. For general strengths the proof below constructs this distribution given the reserve input.

### Fractional weights and the sparse sample in §§7–8

[Fractional](OrdinaryDesigns/Fractional.lean) proves the fractional weight lemma. On a sufficiently dense complex with sparse forbidden blocks the weights vanish off the legal blocks, lie in $[1/(2B),2/B]$ on each legal block and sum to one through each row. [LocalCorrection](OrdinaryDesigns/LocalCorrection.lean) gives a local inverse by inclusion and exclusion on subsets of a row. [BalanceData](OrdinaryDesigns/BalanceData.lean) counts the admissible templates. [CorrectRows](OrdinaryDesigns/CorrectRows.lean) and [CorrectionBound](OrdinaryDesigns/CorrectionBound.lean) verify the exact equations and the size of the correction.

[Thinning](OrdinaryDesigns/Thinning.lean) gives each list position an auxiliary bit. The probability that an entry at a given row is a specified incident block $T$ and is accepted is $w_T/2$. [IndependentBits](OrdinaryDesigns/IndependentBits.lean) proves the product formula and the projection to uniform lists. For $m$ entries per row the mean accepted degree, counted with multiplicity, is $m\binom kt/2$. [DegreeTail](OrdinaryDesigns/DegreeTail.lean) and [Atypical](OrdinaryDesigns/Atypical.lean) give simultaneous deviations and a bound on the maximum degree of the atypical rows through any lower face of size $t-1$.

[JointTail](OrdinaryDesigns/JointTail.lean) uses a single exponential test for the presence of specified blocks and simultaneous deviations at specified rows. [NeighborWitness](OrdinaryDesigns/NeighborWitness.lean) extracts distinct witnesses and [NeighborCount](OrdinaryDesigns/NeighborCount.lean) bounds the upper tail for each root. This calculation allows the same list entry to contribute to both tests.

[FirstSample](OrdinaryDesigns/FirstSample.lean) joins these estimates with the [pair-degree tail](OrdinaryDesigns/PairTail.lean). [StarMoment](OrdinaryDesigns/StarMoment.lean) sums over the subsets of a star and gives an additional factor of the list length in the sparsity bound. A sufficiently long prefix suffices for lists of arbitrary length.

[ServeMarks](OrdinaryDesigns/ServeMarks.lean) serves the atypical rows from fresh lists. [Contact](OrdinaryDesigns/Contact.lean) counts blocks through a fixed outside row that can meet a request. [VisitTail](OrdinaryDesigns/VisitTail.lean) bounds all the candidate blocks in the fresh lists that can cause degree loss. [LossDegrees](OrdinaryDesigns/LossDegrees.lean) and [Regular](OrdinaryDesigns/Regular.lean) bound the loss for each surviving row.

[RepairExposure](OrdinaryDesigns/RepairExposure.lean) proves the exposure through §8.2 unconditionally. Outside an event of probability at most $n^{-M}$ there is a fixed legal partial packing and a labelled family on the remaining rows with degrees in $[(1-\varepsilon)D,(1+\varepsilon)D]$ and bounded pair degrees. The host tolerance and pair-degree bound are fixed before $\varepsilon$ and the lower bound on $D$. The family is drawn from the lists. Different labels may represent the same underlying block.

### The matching distribution in §8.3

[MatchingStep](OrdinaryDesigns/MatchingStep.lean) proves `partial_packing`, the all-set survival conclusion needed from §8, and `strength_one`, the base case for the one-copy decomposition. The proof uses the conditional local lemma to forbid collisions themselves. This also gives a direct bound on the survival of any specified set. It does not require estimating the number of isolated proposals or the final size of a random matching.

* [CoinBounds](OrdinaryDesigns/CoinBounds.lean) and [CoinTail](OrdinaryDesigns/CoinTail.lean) derive a concentration inequality by exposing independent biased bits. [RoundSupport](OrdinaryDesigns/RoundSupport.lean) counts the affected coordinates in either direction. [RoundLipschitz](OrdinaryDesigns/RoundLipschitz.lean) bounds the change per proposal.
* [RoundMean](OrdinaryDesigns/RoundMean.lean) computes the expected surviving degree. [RoundTarget](OrdinaryDesigns/RoundTarget.lean) proves the degree recurrence with a separate error allowance $\delta\theta D$ in a step of size $\theta$.
* [LocalLemma](OrdinaryDesigns/LocalLemma.lean) bounds the probability of a test conditional on avoiding a finite set of bad events. [Charge](OrdinaryDesigns/Charge.lean) and [AdmissibleRound](OrdinaryDesigns/AdmissibleRound.lean) apply it to intersecting pairs and errors in the local degrees. [RoundSurvival](OrdinaryDesigns/RoundSurvival.lean) bounds survival of a set $S$ in one step by $\exp(-\theta |S|/(4b))$.
* [RoundLaw](OrdinaryDesigns/RoundLaw.lean) gives the distribution on successful proposals. [RepeatLaw](OrdinaryDesigns/RepeatLaw.lean) composes these distributions even when later choices depend on the earlier ones. [RoundThreshold](OrdinaryDesigns/RoundThreshold.lean) verifies the accumulated error and minimum starting degree.

### Decomposing the links in §9

[ComplexInduction](OrdinaryDesigns/ComplexInduction.lean) proves the decomposition estimate on arbitrary dense complexes by induction on the strength, given the reserve construction. The base case follows from the unconditional strength-one estimate. The stronger induction statement covers links in which some lower faces are missing. [LowerInputs](OrdinaryDesigns/LowerInputs.lean) chooses a common threshold for all smaller link parameters. [DenseSupply](OrdinaryDesigns/DenseSupply.lean) combines this induction with the subsequent independent samples.

The proof controls incidental coverage deterministically. [FaceBudget](OrdinaryDesigns/FaceBudget.lean) counts the blocks through each surviving lower face $U$ together with the live rows through $U$ containing some exceptional face not contained in $U$. When $U$ and the link root fit into a row together, every new block through $U$ removes a distinct row already charged. Otherwise a whole link can add at most one block through $U$. In that case we forbid blocks that exceed the capacity. [InitialDebt](OrdinaryDesigns/InitialDebt.lean) bounds the initial charge, [UnsafeLinks](OrdinaryDesigns/UnsafeLinks.lean) counts the excluded blocks, and [LiveComplex](OrdinaryDesigns/LiveComplex.lean) proves that density persists.

[LinkFaces](OrdinaryDesigns/LinkFaces.lean) proves divisibility and density in each active link, retaining the original labels. [LinkBans](OrdinaryDesigns/LinkBans.lean) bounds the forbidden degree, including at absent rows. [LiftLink](OrdinaryDesigns/LiftLink.lean) lifts a decomposition to a packing in the host. [Exchange](OrdinaryDesigns/Exchange.lean) swaps paired entries of the two list experiments, leaving previously used lists unchanged. [LinkState](OrdinaryDesigns/LinkState.lean), [LinkTrials](OrdinaryDesigns/LinkTrials.lean) and [LinkStage](OrdinaryDesigns/LinkStage.lean) check this invariant and bound the probability of any failure over all links.

### The final extensions in §9

[Higher](OrdinaryDesigns/Higher.lean) proves the one-copy decomposition estimate from two inputs for the higher-strength argument. `ReserveLinks` must build a reserve and handle exceptional faces and rows. `Nibble` must produce a distribution on partial packings with the required joint survival bound. [FiniteReduction](OrdinaryDesigns/FiniteReduction.lean) proves `prescribing_of_matching_and_reserve`. The matching input has been reduced to [`MatchLaw`](OrdinaryDesigns/Regular.lean), the conditional packing problem on a fixed near-regular labelled family in §8.3. [MatchingStep](OrdinaryDesigns/MatchingStep.lean) proves `MatchLaw` and hence `Nibble`. The induction below treats the exceptional sets. [MaskHosts](OrdinaryDesigns/MaskHosts.lean) supplies the reserve itself. The strength-one argument uses a different completion.

[TileAssembly](OrdinaryDesigns/TileAssembly.lean) proves property (b) of §13 from universal support on the tiles and the subset-sum conclusion for the correcting packing. The choice of the packing used for correction may depend on the deleted port set, while both available families are fixed beforehand. [RemoveRows](OrdinaryDesigns/RemoveRows.lean) bounds the change of density when sparse top rows are removed. [RowExceptions](OrdinaryDesigns/RowExceptions.lean) proves the step from `ThroughFaces` to `ReserveLinks` by serving all live rows in $Z$ on a fresh part of the lists.

* [StarTests](OrdinaryDesigns/StarTests.lean) and [Survival](OrdinaryDesigns/Survival.lean) discard large leftover degrees and renormalize. At least half the mass survives. The argument counts the subsets of each star directly.
* [Options](OrdinaryDesigns/Options.lean) and [Routes](OrdinaryDesigns/Routes.lean) give a fixed number of legal choices at each leftover row using the capacity argument. [Branching](OrdinaryDesigns/Branching.lean) proves the test bound for the uniform distribution on the resulting packings.
* [Sources](OrdinaryDesigns/Sources.lean) proves that each tested block determines its own source outside the reserve. These sources are distinct for any feasible test. [Cheap](OrdinaryDesigns/Cheap.lean) combines their survival probabilities with the conditional choice probabilities.
* [Absorb](OrdinaryDesigns/Absorb.lean) proves divisibility of the residual set after the extensions. The absorption property then completes the exact demands. [ReserveStep](OrdinaryDesigns/ReserveStep.lean) and [Higher](OrdinaryDesigns/Higher.lean) combine all three portions of the lists in order.

### Simultaneous tile states in §11 and Appendix D

[WordTree](OrdinaryDesigns/WordTree.lean) constructs a spanning tree in the finite graph of prescriptions. [WordSections](OrdinaryDesigns/WordSections.lean) and [GraphSauer](OrdinaryDesigns/GraphSauer.lean) prove the connected-graph Sauer–Shelah bound. At unused positions the certificate fixes an edge before the assignments on retained positions are known. [MarkedWords](OrdinaryDesigns/MarkedWords.lean) bounds the number of positions lost to enforce this certificate while meeting the pruning event.

[Freeze](OrdinaryDesigns/Freeze.lean) fixes the first-colour status of the missing blocks. This costs at most a factor of two per missing block. [TileWords](OrdinaryDesigns/TileWords.lean) and [CorrectWords](OrdinaryDesigns/CorrectWords.lean) prove that choosing one auxiliary block per unused position corrects the omissions. [UniversalWords](OrdinaryDesigns/UniversalWords.lean) derives simultaneous support for every divisible state assignment from the placed graph, the realised words and the pruning probability bound. The next step puts this auxiliary packing in an independent sample.

### Integral decompositions and the finite graph in Appendices G and D

[SignedDecomposition](OrdinaryDesigns/SignedDecomposition.lean) proves that integral row weights satisfying all lower divisibility conditions are the shadow of integral block weights. The relative form preserves an upper bound on the number of points from a distinguished set, provided at least $k+t$ points are available outside it. [SignedBase](OrdinaryDesigns/SignedBase.lean) gives an inclusion–exclusion formula at $k+t$ points. [SignedLink](OrdinaryDesigns/SignedLink.lean) and [RelativeStep](OrdinaryDesigns/RelativeStep.lean) lift a decomposition of the link and subtract it before deleting the chosen point.

[SignedProfile](OrdinaryDesigns/SignedProfile.lean) uses the relative form to realise each divisible tile state by a difference of two nonnegative profiles. [ProfileWalk](OrdinaryDesigns/ProfileWalk.lean) and [PhysicalWalk](OrdinaryDesigns/PhysicalWalk.lean) turn the profiles into reversible walks with private points. [FiniteCap](OrdinaryDesigns/FiniteCap.lean) constructs the finite connected graph with distinct prescriptions and a witnessing block for each edge. [PlaceCap](OrdinaryDesigns/PlaceCap.lean) transfers this construction to disjoint embedded copies and identifies their traces on the tiles.

### Paying for the blocks and assembling the reserve in §§11–13

[MultipleSlots](OrdinaryDesigns/MultipleSlots.lean) allocates separate list positions to blocks through the same row, allowing up to $q$ such blocks in a target. [ApproximateTransfer](OrdinaryDesigns/ApproximateTransfer.lean) uses a constant number of columns to leave at most $n^t/D$ blocks missing from one target in a spread distribution. [HistoryMass](OrdinaryDesigns/HistoryMass.lean) and [PayAuxiliary](OrdinaryDesigns/PayAuxiliary.lean) then select an auxiliary packing from histories that succeeded in the first sample.

[TrialTests](OrdinaryDesigns/TrialTests.lean) draws the points of each whole enlarged tile independently, including its private points. It bounds the probability of specified blocks appearing in distinct trials. [TrialPrice](OrdinaryDesigns/TrialPrice.lean) proves that the bound suffices for the second sample even after retaining any half of the trial outcomes. [TrialSupports](OrdinaryDesigns/TrialSupports.lean) connects this estimate to the simultaneous tile states. [TrialFinish](OrdinaryDesigns/TrialFinish.lean) combines them with a third sample giving a correcting packing and many extensions. It allows the third step to discard whole tiles.

[OfferedTiles](OrdinaryDesigns/OfferedTiles.lean) proves a finite sufficient condition for the reserve in `Trials.construct`. This alternative draws the entire enlarged tile at once and may discard trials after inspecting the outcome. [ReserveExperiment](OrdinaryDesigns/ReserveExperiment.lean) proves `Trials.prescribing` from `Trials.Experiment` at every higher strength. This condition concerns the trials before any block lists are sampled. At least half of the trial outcomes must admit a sparse host with the required mask distribution and enough choices of marks that survive pruning. The estimates on the marked tiles follow from the pruning result below. The common sample argument below supplies the required colouring distribution.

### Local divisibility and the Fourier sum in Appendix H

[LocalChecks](OrdinaryDesigns/LocalChecks.lean) uses functions on rows with values in a common finite cyclic group. A test is local if it vanishes against every row set divisible on each tile. Single lower-face tests recover all the divisibility conditions. [SubsetInversion](OrdinaryDesigns/SubsetInversion.lean) proves the exact counting identity for subsets of a packing. [GlobalChecks](OrdinaryDesigns/GlobalChecks.lean) and [RepresentativeSum](OrdinaryDesigns/RepresentativeSum.lean) group the sum by global shifts and prove the contraction for each detecting block.

[TieBreak](OrdinaryDesigns/TieBreak.lean) and [Score](OrdinaryDesigns/Score.lean) select unique minimum-weight representatives by a numerical tie rule additive on disjoint supports. [RowRegions](OrdinaryDesigns/RowRegions.lean) joins rows in the same tile or packing block. [SplitComponents](OrdinaryDesigns/SplitComponents.lean) and [UniqueComponents](OrdinaryDesigns/UniqueComponents.lean) prove that every representative has a unique decomposition into compatible connected components.

[PolymerDeletion](OrdinaryDesigns/PolymerDeletion.lean) proves the deletion estimate on finite regions. [PolymerMobius](OrdinaryDesigns/PolymerMobius.lean) and [PolymerSum](OrdinaryDesigns/PolymerSum.lean) prove the correction identity and the nonvanishing criterion. [FourierCriterion](OrdinaryDesigns/FourierCriterion.lean) deduces `Reserve.Adjust` from two explicit weighted bounds independent of the row set to be corrected. The bounds are derived below.

### The subset-sum theorem of Appendix H

[SubsetTheorem](OrdinaryDesigns/SubsetTheorem.lean) proves the subset-sum theorem in the indicator form applied in §13. The set being corrected is any globally divisible subset of the row union containing the rows of the packing. The tile-size threshold precedes the choice of the density and is independent of the short-representation constant.

* [LocalRecord](OrdinaryDesigns/LocalRecord.lean) and [TileMass](OrdinaryDesigns/TileMass.lean) divide points into disjoint groups of $k-t$ points. The nonzero entries meeting any one group determine the local test. Summing over records for a group with few entries gives both the minimum weight and an exponential estimate for the weighted sum.
* [PeelTile](OrdinaryDesigns/PeelTile.lean) and [ComponentMass](OrdinaryDesigns/ComponentMass.lean) remove one tile of a connected test. Every remaining component touches the removed tile's neighbourhood. A product bound over possible roots controls their total weight.
* [LightStars](OrdinaryDesigns/LightStars.lean) and [LocalShift](OrdinaryDesigns/LocalShift.lean) show that every component of a nonzero correction meets the same union of stars. [StarCriterion](OrdinaryDesigns/StarCriterion.lean) sums the corrections over the possible stars. [TileConditions](OrdinaryDesigns/TileConditions.lean) and [LowerStars](OrdinaryDesigns/LowerStars.lean) establish the two successive size thresholds.

[TestedTiles](OrdinaryDesigns/TestedTiles.lean) applies the result to the third sample. The packing is selected from sampled candidates by the result below. The subset conclusion for arbitrary signed vectors is outside the indicator case used here.

### Selecting the detecting packing in §12

[ThinTests](OrdinaryDesigns/ThinTests.lean) proves `Fourier.detecting_packing`. If a family of maximum row degree at most $D\ge 1$ has at least $cD w(f)$ detections for every representative, then it contains a packing with at least $\gamma w(f)$ detections per representative. The coefficient $\gamma>0$ is chosen before the tile size. The result holds for all sufficiently large tiles, independently of the degree scale, ambient order and reference density.

* [DetectionParts](OrdinaryDesigns/DetectionParts.lean) reduces the bad events to connected representatives. [SpanningTests](OrdinaryDesigns/SpanningTests.lean) gives a witness with strictly fewer connecting blocks than local tests. [NetworkMass](OrdinaryDesigns/NetworkMass.lean) bounds the weighted sum over connected sets of intersecting objects.
* The proof uses independent Bernoulli choices of blocks. [WeightedLemma](OrdinaryDesigns/WeightedLemma.lean) proves a lopsided local lemma with a separate budget for each direction of influence. [WitnessTail](OrdinaryDesigns/WitnessTail.lean) bounds the probability that specified blocks occur and few blocks detect a given test. [RecordCosts](OrdinaryDesigns/RecordCosts.lean) and [RecordPrice](OrdinaryDesigns/RecordPrice.lean) check the budgets for these events and for collisions.
* [CandidateTiles](OrdinaryDesigns/CandidateTiles.lean) applies this selection and the subset-sum theorem. Its hypotheses include the dense candidate estimates before sampling, the extension estimates, short global representations and closure. The deterministic selection theorem supplies the existence conclusion used here. The additional spread conclusion of the manuscript's random procedure is outside this theorem.

### Sampling and trimming in §12

[SparseDetection](OrdinaryDesigns/SparseDetection.lean) proves `Trimming.sparse_detection` for independent Bernoulli sampling. Given the dense degree and detection estimates after reserving at most $\binom{k}{t}$ rows per tile, with error at most $n^{-q}$ one may discard whole tiles with arbitrarily small prescribed maximum $(t-1)$-degree relative to $n$. The surviving candidates detect all representatives in proportion to the degree scale. The sampling coefficient and error exponent are arbitrary after the choice of tile size.

* [LargeDetection](OrdinaryDesigns/LargeDetection.lean) bounds failures on connected representatives of sufficiently large weight, using the same weighted counts as for packing selection. [RetainChecks](OrdinaryDesigns/RetainChecks.lean) shows that zero extension preserves the representative including its tie rule. [RetainedDetection](OrdinaryDesigns/RetainedDetection.lean) counts blocks through exactly one nonzero row for bounded weights.
* [DegreeDeviation](OrdinaryDesigns/DegreeDeviation.lean) bounds deviations of sums of degrees in the presence of a forced set of sampled blocks. [ReachScale](OrdinaryDesigns/ReachScale.lean) and [TrimRows](OrdinaryDesigns/TrimRows.lean) bound the blocks lost at any surviving row. [TotalDeletion](OrdinaryDesigns/TotalDeletion.lean) controls the deleted rows through every lower face of size $t-1$.

### From sampling to independent lists

[ArrivalBound](OrdinaryDesigns/ArrivalBound.lean) proves a comparison for decreasing events on a single row. [Arrival](OrdinaryDesigns/Arrival.lean) differentiates the Bernoulli probability multiplied by $\exp(Bx)$, where the inclusion probability is $1-\exp(-x)$. The derivative is the sum of the same expressions after forcing each possible letter. Induction on the number of draws gives the comparison with sampling with replacement.

[ArrivalLists](OrdinaryDesigns/ArrivalLists.lean) uses the full list at each row and charges each block to one designated row in the comparison. [ListDetection](OrdinaryDesigns/ListDetection.lean) keeps the error bound uniform in the list length. [KeepExtensions](OrdinaryDesigns/KeepExtensions.lean) controls the loss of extension choices even at roots on discarded tiles. [DenseCandidates](OrdinaryDesigns/DenseCandidates.lean) now derives the third-sample property `Ready` from the dense hypotheses before sampling.

### Reserving rows for extensions

[ThirdSample](OrdinaryDesigns/ThirdSample.lean) proves `Trials.third_sample` from the conditions in `Trials.Pruned`. These are conditions on the tiles before selecting any extension rows. They include the dense degree and detection bounds, enough extensions at every clean row and the persistence of short representations and closure under small deletions.

The construction permits up to $\binom{k}{t}$ reserved rows per tile. This is a variation on the manuscript's choice of one row. It allows the same extension to use several rows from a single tile. The simultaneous deletion property of the reserve is unchanged.

* [PickRows](OrdinaryDesigns/PickRows.lean) samples rows independently and drops all marks on tiles where the limit is exceeded. [MenuInfluence](OrdinaryDesigns/MenuInfluence.lean) bounds how many choices through a root are affected by changing one bit. [PatternTail](OrdinaryDesigns/PatternTail.lean) and [MenuPattern](OrdinaryDesigns/MenuPattern.lean) give a common choice with enough extensions and few losses at every row.
* [MarkedBudget](OrdinaryDesigns/MarkedBudget.lean) bounds the weight of a test on the reserved rows. [MenuSelection](OrdinaryDesigns/MenuSelection.lean) deduces the dense inputs needed for sampling. The detection coefficient and closure constant precede the tile size. The deletion tolerance can be fixed after the extension count is known.

### Stability of the estimates under deletions

[TileEstimates](OrdinaryDesigns/TileEstimates.lean) reduces the third sample to estimates on the original pruned tiles with no forbidden blocks. [BannedTiles](OrdinaryDesigns/BannedTiles.lean) bounds the losses in degrees, extension choices and detecting blocks due to the forbidden family.

[LiftChecks](OrdinaryDesigns/LiftChecks.lean) shows that a global check on the surviving tiles is the restriction of a global check of at most three times its weight. Extend by zero, subtract a minimum-weight representative and restrict again. Each iteration halves the residual weight because all detecting blocks of the extension must meet a deleted row. [StableStars](OrdinaryDesigns/StableStars.lean) transfers the short representations and closure. [StableDetection](OrdinaryDesigns/StableDetection.lean) bounds the number of lost tests at every surviving row by the maximum degree of the deleted rows in codimension one. Consequently the dense projection estimates in Appendix G are needed only on the initial pruned union.

### Testing global relations in Appendix G

[Anchors](OrdinaryDesigns/Anchors.lean) constructs one system of signed weights with the required marginals. [AnchorDegrees](OrdinaryDesigns/AnchorDegrees.lean) computes the degrees of each signed vector by induction, adjoining one outside point at a time. [AnchorExpansion](OrdinaryDesigns/AnchorExpansion.lean) proves the row expansion by cancellation.

[RelativeDecomposition](OrdinaryDesigns/RelativeDecomposition.lean) proves the relative signed decomposition with arbitrary allowed rows on the old points. [ReplaceRows](OrdinaryDesigns/ReplaceRows.lean) subtracts a block at each unavailable row. [AnchorRecovery](OrdinaryDesigns/AnchorRecovery.lean) proves the recovery formula. The same anchors and replacement choices are used for every target row.

[ProbeLoss](OrdinaryDesigns/ProbeLoss.lean) defines three finite incidence bounds. They bound the expected cost charged to a single support row, the expected number of failed expansions involving that row and the expected number of searches involving a fixed legal block. [ProbeAverage](OrdinaryDesigns/ProbeAverage.lean) deduces a joint bound on the error and the cost of the coefficients. [ProjectionBounds](OrdinaryDesigns/ProjectionBounds.lean) gives exact short representations by iterating the projection, and [ProbeTiles](OrdinaryDesigns/ProbeTiles.lean) supplies the detection and representation estimates needed in the third sample. The next section proves the three bounds for the pruned tiles.

### A common sample for many prescriptions

The reserve uses only the first colour class of each realisation in §11. The formal proof takes a different route to this part of the colouring input. [MaskSupply](OrdinaryDesigns/MaskSupply.lean) proves a simultaneous sampling lemma for any finite collection of hosts with fractional packings of weight at most $C/n^{k-t}$ per block and total weight one through each row. It gives one distribution on block families with bounded maximum row degree and a spread bound. For each individual host, the probability of missing more than $\varepsilon n^t$ rows in a best packing is at most $1/4$. The degree bound and the constant in the spread estimate can depend on $\varepsilon$ and $C$.

* [MaskRound](OrdinaryDesigns/MaskRound.lean) draws common proposals and couples each prescription to a subset with its own probabilities. The proposals for different blocks are independent within each prescription. The analysis needs no independence between prescriptions.
* [MaskIsolation](OrdinaryDesigns/MaskIsolation.lean) bounds the loss from collisions. [MaskPacking](OrdinaryDesigns/MaskPacking.lean) adds only blocks isolated in the common proposal set. Each prescription removes all rows of its active proposals from further consideration, including proposals that collided.
* [MaskVariance](OrdinaryDesigns/MaskVariance.lean) controls the weighted degree of a surviving row by a second moment. [MaskUpdate](OrdinaryDesigns/MaskUpdate.lean) evaluates the conditional probability that a fixed set of rows survives a round. [MaskAdvance](OrdinaryDesigns/MaskAdvance.lean) gives the recursion $s\mapsto s\exp(-a s^{b-1})$ for the survival density with $b=\binom{k}{t}$ and round parameter $a$.
* [MaskIteration](OrdinaryDesigns/MaskIteration.lean) propagates estimates for joint survival through any fixed number of rounds. [MaskDuration](OrdinaryDesigns/MaskDuration.lean) chooses the round parameter and number of rounds so that both the surviving fraction and the total loss from collisions are small.

[MaskLeaves](OrdinaryDesigns/MaskLeaves.lean) bounds the number of possible sets of uncovered rows. [MaskMajority](OrdinaryDesigns/MaskMajority.lean) proves by averaging that with probability at least $1/2$, at least half the words have a sufficiently large packing. [MaskBucket](OrdinaryDesigns/MaskBucket.lean) groups these words by their entire set of uncovered rows. Removing that common set leaves a single host in which all words of the group realise their prescribed omissions. [MaskCondition](OrdinaryDesigns/MaskCondition.lean) conditions the distribution once on the majority event and checks the spread constant.

[MaskRich](OrdinaryDesigns/MaskRich.lean) proves the exponential lower bound on the number of words in the largest group, including the cost of freezing missing blocks. [MaskReduction](OrdinaryDesigns/MaskReduction.lean) reduces the colouring input to a fractional packing in the host obtained by deleting the holes of each individual word.

### Correcting the weights after the prescribed deletions

[MaskClique](OrdinaryDesigns/MaskClique.lean) and [MaskHostLoss](OrdinaryDesigns/MaskHostLoss.lean) count extensions in the intersection of the dense complex and the random host. They subtract the losses from forbidden blocks and deleted rows. [MaskHostData](OrdinaryDesigns/MaskHostData.lean) gives a common tolerance for every word, independent of the lower bound on the number of trials.

[MaskTemplates](OrdinaryDesigns/MaskTemplates.lean) distributes each signed discrepancy over legal sets of $k+t$ points. The local correction from §7.3 changes the total at just the intended row. [MaskShift](OrdinaryDesigns/MaskShift.lean) bounds the absolute change at each block by one before normalization. [MaskFractional](OrdinaryDesigns/MaskFractional.lean) proves nonnegativity, the uniform weight bound and the exact row sums.

[MaskHosts](OrdinaryDesigns/MaskHosts.lean) completes the dense colouring input and combines it with [ProjectionLaw](OrdinaryDesigns/ProjectionLaw.lean) via [ReserveInputs](OrdinaryDesigns/ReserveInputs.lean). This proves `Masks.reserves : Link.Reserves` at every higher strength. [ComplexInduction](OrdinaryDesigns/ComplexInduction.lean) then gives [Lemma 2](OrdinaryDesigns/LemmaTwo.lean) at all strengths.

### Incidence estimates in Appendix G

[LostPattern](OrdinaryDesigns/LostPattern.lean) bounds the number of rooted patterns lost when passing from the reference family to the surviving rows. [LostMoment](OrdinaryDesigns/LostMoment.lean) and [LostSets](OrdinaryDesigns/LostSets.lean) group sets by their actual pattern of present rows. The weight of a set includes one inverse density factor per present row. This cancels the corresponding power of the density in the count. [SetPrice](OrdinaryDesigns/SetPrice.lean) and [SpoiledPrice](OrdinaryDesigns/SpoiledPrice.lean) sum the weights with a fixed root, with an extra factor of the error tolerance for sets containing a lost row.

[TestIncidence](OrdinaryDesigns/TestIncidence.lean) sums over at most $2^b$ possible arguments of a test inside a given set of at most $b$ points. [TestExpense](OrdinaryDesigns/TestExpense.lean) and [TestCharges](OrdinaryDesigns/TestCharges.lean) apply this count to lower faces, failed preparations and searches for a block. [TestConstants](OrdinaryDesigns/TestConstants.lean) chooses the error tolerance and absorption parameter before the density and reduces the three incidence bounds to estimates on the probability of obtaining each individual set.

[TestTable](OrdinaryDesigns/TestTable.lean) constructs independent uniform choices in a finite table. [TestStages](OrdinaryDesigns/TestStages.lean) draws a common set of $2t$ anchors, one completion per replacement row and a further extension by $k+t$ points. [TestReach](OrdinaryDesigns/TestReach.lean) verifies the preparation criterion. [TestFresh](OrdinaryDesigns/TestFresh.lean) and [TestRowCount](OrdinaryDesigns/TestRowCount.lean) show that in the absence of collisions each replacement contributes exactly $\binom{k}{t}-1$ distinct new rows.

[TestRoute](OrdinaryDesigns/TestRoute.lean) bounds the probability of each outcome by summing over the possible anchors and intermediate sets. [TestCoincidence](OrdinaryDesigns/TestCoincidence.lean) uses the factor $1/n$ from any collision to cover all fixed density losses and the required error tolerance. [TestPointwise](OrdinaryDesigns/TestPointwise.lean) bounds individual outcomes and failed preparations. [ProjectionLaw](OrdinaryDesigns/ProjectionLaw.lean) proves both the three incidence estimates and the pruning input.

### Sampling the reference tiles

[ReferenceSample](OrdinaryDesigns/ReferenceSample.lean) proves simultaneous one-point extension estimates for all root sets up to a prescribed size and all sets of requirements on them. The experiment independently selects ordered injections. [TrialMultiplicity](OrdinaryDesigns/TrialMultiplicity.lean) counts placements containing a fixed row and bounds the number containing two given rows. [HitPairs](OrdinaryDesigns/HitPairs.lean) estimates the error from trials shared by several requirements. [PatternTail](OrdinaryDesigns/PatternTail.lean) permits rare bits with bounded expected contributions and gives exponential tails. [AllRoots](OrdinaryDesigns/AllRoots.lean) gives the uniform bound.

[MarkTrials](OrdinaryDesigns/MarkTrials.lean) proves the product law for subsequent marking. [Subsample](OrdinaryDesigns/Subsample.lean) compares a Bernoulli family of ordered injections to a list drawn with replacement, including draws which repeat points. [TapeTransfer](OrdinaryDesigns/TapeTransfer.lean) assigns distinct actual positions to the chosen injections. [BernoulliTrials](OrdinaryDesigns/BernoulliTrials.lean) shows that a success probability of at least three quarters in this reference experiment suffices for the required half of the list outcomes, for every fixed trial budget and sufficiently small density.

### Rooted pattern estimates in Appendices E and F

[AllPatterns](OrdinaryDesigns/AllPatterns.lean) and [SampleCounts](OrdinaryDesigns/SampleCounts.lean) prove the simultaneous labelled pattern estimate with arbitrary roots. A pattern on $v$ vertices with $r$ roots and $j$ required rows not entirely among the roots has $(1\pm\delta)\alpha^j n^{v-r}$ placements. [PatternSteps](OrdinaryDesigns/PatternSteps.lean) gives the exact recurrence for exposing one more vertex. [CliqueLabels](OrdinaryDesigns/CliqueLabels.lean) counts the $(v-r)!$ labellings of each unordered completion when all non-root rows are required.

[DenseCliques](OrdinaryDesigns/DenseCliques.lean) bounds the star sizes and block degrees from above on every subfamily. [RootSupply](OrdinaryDesigns/RootSupply.lean) uses a lower estimate at a single row to get the required block degree or, for a row outside the family, many extensions. [TilePartition](OrdinaryDesigns/TilePartition.lean) bounds the initial damage by the number of omitted placements times $\binom{h}{t}$.

[PatternPruning](OrdinaryDesigns/PatternPruning.lean) proves the pruning input from the deletion and projection results. The deletion result is proved below. The projection argument above establishes all three incidence estimates in Appendix G.

[LowerPairs](OrdinaryDesigns/LowerPairs.lean) proves both estimates for pairs of lower faces in Appendix E. The bound holds simultaneously for all two families, even when they contain faces of different sizes. [CutTails](OrdinaryDesigns/CutTails.lean) bounds a weighted sum of independent indicators. [SimultaneousCuts](OrdinaryDesigns/SimultaneousCuts.lean) sums the tail bounds over both power sets using exponential weights. [MeanCharge](OrdinaryDesigns/MeanCharge.lean) and [PairScales](OrdinaryDesigns/PairScales.lean) give the expectations. Counting individual rows instead of whole trials gives leading constant four, independent of the tile size.

### Losses at a root

The argument for pairs of full rows uses a second moment. It proves the estimate needed when the deleted family is small. It does not claim the more general fourth-moment estimate in Appendix E.

* [WeightMoment](OrdinaryDesigns/WeightMoment.lean) groups extensions by the subset of rows present and weights each present non-root row by $\alpha^{-1}$. Summing over all subsets cancels the density powers in the pattern count.
* [MixedRows](OrdinaryDesigns/MixedRows.lean) and [RowCodegrees](OrdinaryDesigns/RowCodegrees.lean) bound the joint weight for two roots whose intersection is exactly the prescribed set. [RareOverlap](OrdinaryDesigns/RareOverlap.lean) and [InteractionMoment](OrdinaryDesigns/InteractionMoment.lean) control pairs sharing further points. [RowMoment](OrdinaryDesigns/RowMoment.lean) applies Cauchy–Schwarz.
* [OneLoss](OrdinaryDesigns/OneLoss.lean) bounds the placements through a deleted row. [LossSupply](OrdinaryDesigns/LossSupply.lean) proves all lower pattern estimates at a root under a single weighted loss bound. [InfluenceBound](OrdinaryDesigns/InfluenceBound.lean) controls the sum of these losses for arbitrary root weights in $[0,1]$, with error coefficient fixed independently of the density.

### Deletion and star closure

[ChoiceHistory](OrdinaryDesigns/ChoiceHistory.lean) constructs a terminating run of the smallest-face rule. [PriorBound](OrdinaryDesigns/PriorBound.lean) considers the last choice through each intersection and controls all its predecessors. [LowCross](OrdinaryDesigns/LowCross.lean) charges incomparable pairs, [LowCharge](OrdinaryDesigns/LowCharge.lean) sums the costs in one layer and [LowTotal](OrdinaryDesigns/LowTotal.lean) proves the bound by descending induction.

[StarClosure](OrdinaryDesigns/StarClosure.lean) proves the star closure assertion for every subfamily with the upper and lower star estimates inside a family satisfying the lower-face pair estimate for rows. The closure constant is independent of the density and tile size.

[HighCharge](OrdinaryDesigns/HighCharge.lean) bounds the cost of full-row choices by an arbitrarily small multiple of the deleted reference rows. [BothRules](OrdinaryDesigns/BothRules.lean) separates the two rules in a single history, and [TotalCost](OrdinaryDesigns/TotalCost.lean) bounds the total damage. This variant assigns weight one to a selected reference row even if its tile has already been removed. A selected row outside the reference family has weight equal to the density.

[KilledTiles](OrdinaryDesigns/KilledTiles.lean) identifies the surviving rows with the union of whole tiles. [SmallLayers](OrdinaryDesigns/SmallLayers.lean) uses only minimal choices to bound each exceptional degree. [CleanStars](OrdinaryDesigns/CleanStars.lean) rules out the empty choice and gives the lower star estimates. [StableSurvivors](OrdinaryDesigns/StableSurvivors.lean) combines these properties for every permitted sublist.

[Deletion](OrdinaryDesigns/Deletion.lean) proves `Prune.deletion` for all positive strengths. The closure constant is fixed before the tile size. The deletion tolerance is fixed before the sampling density. The failure probability bound is the fixed bound required by the reduction, with no supplementary assumptions on the sample.

### Joining the two inputs

[MissingFaces](OrdinaryDesigns/MissingFaces.lean) and [ConflictCount](OrdinaryDesigns/ConflictCount.lean) bound the number of placements lost to missing rows and forbidden blocks. [IsolatedTrials](OrdinaryDesigns/IsolatedTrials.lean) and [ManyOffers](OrdinaryDesigns/ManyOffers.lean) show that removing placements that share a row still leaves the required number with high probability.

[OfferHost](OrdinaryDesigns/OfferHost.lean) obtains a host with the extension estimates containing every sampled placement. [RobustMarks](OrdinaryDesigns/RobustMarks.lean) and [MarkRestriction](OrdinaryDesigns/MarkRestriction.lean) transfer the pruning event to the surviving offers. [OfferRisk](OrdinaryDesigns/OfferRisk.lean) accounts for all four error probabilities. [ReserveInputs](OrdinaryDesigns/ReserveInputs.lean) verifies the order of the constants and supplies the full reserve assuming the pruning and dense colouring inputs in [TileInputs](OrdinaryDesigns/TileInputs.lean).

### Strength one

[BaseCase](OrdinaryDesigns/BaseCase.lean) proves the strength-one result assuming only `MatchingNibble`, the small-set survival and lower size estimates for a partial matching. [PointReduction](OrdinaryDesigns/PointReduction.lean) derives that input from the all-set survival estimate in `Nibble` at strength one. [UniformReduction](OrdinaryDesigns/UniformReduction.lean) proves `prescribing_of_nibble_and_reserve`. This is the step at which the two strength ranges first use the same partial-packing theorem.

For a survival target $Y$, first protect $r=\lfloor n/(4Y)\rfloor+1$ uniformly chosen active points. Apply the partial-packing estimate with target $3Y$ to the rest. [AverageLists](OrdinaryDesigns/AverageLists.lean) counts failures in both orders, so for most lists at least two thirds of the choices of protected set work. [ProtectedSets](OrdinaryDesigns/ProtectedSets.lean) bounds the cost of requiring specified points to be protected. [ProtectedMatching](OrdinaryDesigns/ProtectedMatching.lean) then proves that the union of the protected points and the leftover points has size at least $n/(4Y)$ and that every set $S$ survives with probability at most $Y^{-|S|}$. This provides the part of the alternative estimate in §8 needed here.

The matching argument uses equal classes on the leftover points, which divisibility permits. A table of $k-1$ permutations specifies a transversal partition. [Switch](OrdinaryDesigns/Switch.lean) changes one prescribed row and records the change injectively. [TransversalAvoidance](OrdinaryDesigns/TransversalAvoidance.lean) controls the loss from forbidden blocks meeting that row. [TableSpread](OrdinaryDesigns/TableSpread.lean) proves the bound for tests of every size using falling factorials.

[GridMatching](OrdinaryDesigns/GridMatching.lean) checks that the table gives an unlabelled partition with no repeated blocks. [Partitions](OrdinaryDesigns/Partitions.lean) and [MatchingBounds](OrdinaryDesigns/MatchingBounds.lean) transfer the counts. A feasible test of $j$ blocks requires $kj$ points to survive. [MatchingLaw](OrdinaryDesigns/MatchingLaw.lean) uses this extra factor on short tests in the two-range sampling theorem.

### Corollary 3

[PrefixCount](OrdinaryDesigns/PrefixCount.lean) and [Binomial](OrdinaryDesigns/Binomial.lean) derive the exact independent-retention law and the uniform replacement error for every $0\le p\le1$. [Window](OrdinaryDesigns/Window.lean) gives the asymptotic statements. [Scales](OrdinaryDesigns/Scales.lean) and [Critical](OrdinaryDesigns/Critical.lean) prove the complete-host mean limit including the factorial correction. [CorollaryThree](OrdinaryDesigns/CorollaryThree.lean) proves the no-deficiency estimate uniformly over all permitted hosts, even without admissibility. Its proof differs from the manuscript's factorial-moment argument. [ProductLaw](OrdinaryDesigns/ProductLaw.lean) proves Harris's inequality for the finite product law, giving the lower bound on the probability of no deficient rows. [PrivateRows](OrdinaryDesigns/PrivateRows.lean) estimates the effect of deleting the shared candidates when a row is added. [Avoidance](OrdinaryDesigns/Avoidance.lean) iterates the estimate up to a fixed cutoff on the expected number of deficient rows. [RowEstimates](OrdinaryDesigns/RowEstimates.lean) controls the overlap and tails uniformly.

[Sharp](OrdinaryDesigns/Sharp.lean) derives the explicit sharp threshold from Corollary 3. [ThresholdScale](OrdinaryDesigns/ThresholdScale.lean) proves $\log N/B\sim t\,d!\log n/n^d$. For fixed $\delta>0$, [Threshold](OrdinaryDesigns/Threshold.lean) proves convergence to zero below $(1-\delta)\log N/B$ and to one above $(1+\delta)\log N/B$ along admissible orders. It uses monotonicity in $p$ and two fixed points in the critical window. The audit checks this extra consequence separately.

The default build checks the proof modules and `Solution`. The challenge is built separately by the comparator. The local comparison uses the Lean kernel and NanoDa. On the development machine the comparator sandbox was disabled. This does not establish a hosted verification time.

## Formalization and review

Abhishek Methuku is the formalizer and maintainer of this Lean project. The authors of the mathematical paper are Dong Yeap Kang, Hyunwoo Lee and Abhishek Methuku.

OpenAI Codex developed the Lean proofs from the supplied English manuscript under human direction, compared the statements, ran local checks and prepared this guide. The sampling, bounded-demand, common sample and binomial arguments include alternative proofs. Independent human review of the correspondence with the manuscript has not been recorded.

The Lean code is released under the [Apache License 2.0](LICENSE). [Project metadata](formalization.yaml) records the mathematical sources, the scope of the formalization and the role of automation. Local checks are separate from [Palomar verification](https://palomar-registry.org/how-to-submit).
