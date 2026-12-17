# Hitting times for designs of fixed index in Lean

This repository develops Paper I, *Hitting times for designs of fixed index in random uniform hypergraphs*, using Lean 4 and Mathlib. The formal target shared with Paper II is [`Designs.Prescribing`](OrdinaryDesigns/Shared.lean). **The proof of Lemma 2 is open.** The checked endpoint [`Designs.theoremOne`](Solution.lean) proves Theorem 1 conditional on Lemma 2.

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

[TheoremOne.lean](OrdinaryDesigns/TheoremOne.lean) uses $K=1$ and the single empty packing. A union bound over the finite type of schedules gives one simultaneous event. At a single admissible index, a design forces the minimum degree, proving the reverse hitting-time inequality. The [comparison statement](Challenge.lean) has one deliberate proof hole in a separate module. [Solution.lean](Solution.lean) imports only the proof modules.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 scripts/check_challenge.py
lake comparator
```

The local comparison covers only the displayed implication. This development is incomplete and has not been submitted to Palomar.
