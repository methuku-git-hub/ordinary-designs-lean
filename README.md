# Hitting times for designs in random hypergraphs

This repository contains a Lean 4 and Mathlib formalization of Lemma 2, Theorem 1 and
Corollary 3 of *Hitting times for designs in random hypergraphs*,
by Dong Yeap Kang, Hyunwoo Lee, Yongjin Lee and Abhishek Methuku.
The prescribed-packing lemma is proved as
[`Designs.lemmaTwo`](OrdinaryDesigns/LemmaTwo.lean). The main theorem and the binomial
result are [`Designs.ordinary` and `Designs.window_and_threshold`](Solution.lean).

[Exact Lean statement](#exact-lean-statement) · [Proof dependencies](#proof-dependencies) · [Proof guide](ProofGuide.md) · [Building](#building)

## Abstract

Fix integers $k>t\ge 1$ and $\lambda\ge 1$. Let $n$ tend to infinity through values satisfying the necessary divisibility conditions for a $t\text{-}(n,k,\lambda)$ design. Expose the $k$-subsets of an $n$-element set one at a time in a uniformly random order. We prove that, with high probability, a simple $t\text{-}(n,k,\lambda)$ design first appears exactly when every $t$-set has been covered at least $\lambda$ times. For $\lambda=1$, this determines the hitting time for Steiner systems.

We also determine the sharp threshold for the existence of such a design in the binomial random $k$-uniform hypergraph $H^k(n,p)$. Write $N=\binom{n}{t}$ and $B=\binom{n-t}{k-t}$. For each fixed $x\in\mathbb R$, if

$$
pB=\log N+(\lambda-1)\log\log N-\log((\lambda-1)!)+x,
$$

then the probability that $H^k(n,p)$ contains a simple $t\text{-}(n,k,\lambda)$ design tends to $\exp(-e^{-x})$.

For $t\ge 2$, we can further require the design at the hitting time to contain a member of a prescribed family $\mathcal P$ of partial Steiner systems. In each member, every $t$-set must lie in at most one block and every $(t-1)$-set in at most $\varepsilon n$ blocks, for a sufficiently small constant $\varepsilon>0$. We also impose a spread condition that must hold even after forbidding up to a $\delta$-fraction of the $k$-sets through each point, for some fixed $\delta>0$. For every such choice of forbidden blocks, it must be possible to sample $P\in\mathcal P$ avoiding all forbidden blocks such that the probability that $P$ contains any given set of $s$ distinct blocks is at most $(\varepsilon n^{t-k})^s$. This prescribed-packing result is a key ingredient in our companion paper on hitting times for resolvable designs.

## The mathematical statement

Fix $k>t\ge 1$ and $h\ge 1$. A block is a $k$-subset of an $n$-element set and a row
is a $t$-subset. A simple design of index $v$ is a set of distinct blocks covering
each row exactly $v$ times. An index $v$ is admissible at order $n$ if

$$
\binom{k-j}{t-j}\mid v\binom{n-j}{t-j}\qquad(0\le j<t).
$$

Write $B=\binom{n-t}{k-t}$ and let $\Delta_j(F)$ be the maximum number of blocks of
$F$ containing a given $j$-set. Fix a forbidden family $F$ before sampling. Expose all
other blocks in a uniformly random order, writing $H_i$ for the first $i$ blocks.
Let $\tau_v$ be the first rank at which every row lies in at least $v$ exposed blocks.

An admissible schedule consists of positive admissible increments
$\lambda_1,\ldots,\lambda_s$ with $s\ge1$ and $h_s\le h$, where
$h_i=\lambda_1+\cdots+\lambda_i$.

**Theorem 1.** There exists $\eta>0$ such that whenever $\Delta_t(F)\le\eta B$,
with high probability a design of index $v$ first appears at $\tau_v<\infty$,
simultaneously for every admissible $1\le v\le h$. For each admissible schedule
one can choose pairwise block-disjoint designs $D_i$ of indices $\lambda_i$
using only the ordered prefix through $\tau_{h_i}$ at stage $i$.

**Lemma 2 (Prescribing a packing at the hitting times).** Each $D_i$ can be
required to contain a member of a prescribed family of packings under the
hypotheses below. The same exceptional set covers all stages. This is the
only result used by [Paper II](https://github.com/methuku-git-hub/resolvable-designs-lean).

**Corollary 3.** For fixed $k,t,h$ there exists $0<\eta\le 1/4$ such that
the following holds for every forbidden family $F$ with $\Delta_t(F)\le\eta B$.
Retain each allowed block independently with probability $p$. Write $B_e$ for
the number of allowed blocks through row $e$. For every admissible index
$1\le v\le h$, the probability of containing a design of index $v$ is

$$
\exp\left(-\sum_e\Pr\left(\operatorname{Bin}(B_e,p)<v\right)\right)+o(1).
$$

The error is uniform over all hosts satisfying this bound, all admissible
$1\le v\le h$ and all $p\in[0,1]$.

On the complete host the threshold is asymptotic to $\log\binom nt/B\sim t(k-t)!\log n/n^{k-t}$.
The limiting probability at a fixed point $x$ of the critical window is $\exp(-e^{-x})$.

### Exact Lean statement

The following declarations are in `Designs`. The common module
[`OrdinaryDesigns.Shared`](OrdinaryDesigns/Shared.lean) defines [`Prescribing`](Challenge.lean#L127).
In particular, `J` is chosen before both `K` and `u`.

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

[`PackingHyp`](Challenge.lean#L102) and [`ListBound`](Challenge.lean#L97) express the hypotheses,
including (2.1). The list can depend on the prohibited family `C`. Positions
are counted with repetitions, including when the test `T` is empty.

```lean
def ListBound (t J : ℕ) {l : ℕ} (p : Fin l → Family n k) : Prop :=
  ∀ T : Family n k,
    (J * n ^ d k t) ^ T.card * (univ.filter fun i => T ⊆ p i).card ≤ l

def PackingHyp (t J K : ℕ) (P : Set (Family n k)) : Prop :=
  (∀ Q ∈ P, IsPacking t Q ∧ J * delta (t-1) Q ≤ n) ∧
  (t = 1 → ∅ ∈ P) ∧
  (2 ≤ t → ∀ C : Family n k, K * delta 1 C ≤ n ^ (k-1) →
    ∃ l : ℕ, 1 ≤ l ∧ ∃ p : Fin l → Family n k,
      (∀ i, p i ∈ P ∧ Disjoint (p i) C) ∧ ListBound t J p)
```

[`Success`](Challenge.lean#L111) and [`ContainsPacking`](Challenge.lean#L119) give (2.2). Each rule
sees only the ordered prefix at the cumulative hitting time. [`Except`](Challenge.lean#L123)
requires one set of exceptional orderings for the whole schedule.

```lean
def ContainsPacking (P : Set (Family n k)) (D : Family n k) : Prop :=
  ∃ Q ∈ P, Q ⊆ D

def Success (t : ℕ) (a : Schedule h) (extra : Stage a → Family n k → Prop)
    (Φ : Rules n k a) (w : History n k) : Prop :=
  ∃ j : Stage a → ℕ,
    (∀ i, Tau t (level a i) w (j i)) ∧
    let D := fun i => Φ i (w.take (j i))
    (∀ i, IsDesign t (step a i) (D i) ∧ D i ⊆ H w (j i) ∧ extra i (D i)) ∧
    Pairwise fun i i' => Disjoint (D i) (D i')

def Except (u : ℕ) (F : Family n k) (p : History n k → Prop) : Prop :=
  ∃ Z ⊆ orders F, u * Z.card ≤ (orders F).card ∧ ∀ w ∈ orders F, w ∉ Z → p w
```

Theorem 1 has target [`Ordinary`](Challenge.lean#L158). The same system of rules works for
every error tolerance. [`Hits`](Challenge.lean#L151) gives equality of the two finite first ranks.

```lean
def Ordinary : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    ∃ η : ℝ, 0 < η ∧
    ∃ Φ : (n : ℕ) → Family n k → (a : Schedule h) → Rules n k a,
      ∀ u : ℕ, 1 ≤ u →
      ∃ n₀ : ℕ, k ≤ n₀ ∧ ∀ n ≥ n₀, ∀ F : Family n k,
        (delta t F : ℝ) ≤ η * B n k t →
        Except u F fun w =>
          Hits t h w ∧ ∀ a : Schedule h, Valid n k t a →
            Success t a (fun _ _ => True) (Φ n F a) w
```

In Corollary 3, [`Window`](Challenge.lean#L210) combines the uniform approximation and the
complete-host limit. [`SharpThreshold`](Challenge.lean#L233) gives the two sides of the threshold.

```lean
def Window : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
  ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧
    Approximation k t h η (fun v => HasDesign t v) ∧ CompleteLimit k t h
```

### Proof dependencies

| Paper I | Mathematical input | Lean declaration |
|---|---|---|
| Lemma 2, p. 5 | None | [`lemmaTwo`](OrdinaryDesigns/LemmaTwo.lean) |
| Theorem 1, p. 4 | Lemma 2 alone | [`theoremOne`](Solution.lean) |
| Corollary 3, p. 6 | Theorem 1 alone | [`corollaryThree`](Solution.lean) |

### Proof entry point

[`Challenge.lean`](Challenge.lean) states the three comparison targets independently.
Its three intentional `sorry` placeholders are confined to this file.
[`Solution.lean`](Solution.lean) supplies the proofs in a separate environment.

The first declaration is imported from [`LemmaTwo.lean`](OrdinaryDesigns/LemmaTwo.lean).

```lean
theorem lemmaTwo : Prescribing := prescribing_of_construction Masks.reserves

theorem theoremOne : Prescribing → Ordinary := ordinary_of_prescribing

theorem corollaryThree : Ordinary → Window ∧ SharpThreshold :=
  fun main => ⟨window_of_ordinary main, sharp_of_ordinary main⟩
```

The proof of Theorem 1 uses $K=1$ and the single empty packing at every stage.
The two applications of the proved inputs give the unconditional conclusions.

```lean
theorem ordinary : Ordinary := theoremOne lemmaTwo

theorem window_and_threshold : Window ∧ SharpThreshold := corollaryThree ordinary
```

To reuse the prescribed-packing lemma, import `OrdinaryDesigns.LemmaTwo`.
The type of `Designs.lemmaTwo` is exactly `Designs.Prescribing`.

The [proof guide](ProofGuide.md) traces the intermediate results and explains
where the formal argument differs from the manuscript.

## Building

The project uses Lean `v4.35.0`, pinned in [`lean-toolchain`](lean-toolchain),
and Mathlib pinned in [`lake-manifest.json`](lake-manifest.json). With
[Elan](https://github.com/leanprover/elan) and Git installed, run

```bash
git clone https://github.com/methuku-git-hub/ordinary-designs-lean.git
cd ordinary-designs-lean
lake exe cache get
lake build
lake build Challenge Solution
lake env lean Audit.lean
lake env python3 scripts/check_challenge.py
```

## Verification

Palomar registered the three statements in [comparator.json](comparator.json) as
[PALOMAR-2026-12-19-000196, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000196&version=1)
at [commit `5cfa8c3`](https://github.com/methuku-git-hub/ordinary-designs-lean/tree/5cfa8c31c6c37b527ba1541de214ee1827c43cb7).
The [mechanical report](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-19-000196-v1/2f936490a107d00e88f6b74a2b8f6dcec544298b711ae8541bb70dd326572deb/mechanical-report.json)
records a pass for all three.

The [abstract](#abstract) and four-author byline above were updated after the
registered commit. The Lean sources and dependencies are unchanged.

Run `lake comparator` on a system with the required sandbox. The only permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`. The [axiom audit](Audit.lean)
also covers intermediate results. To replay the compiled proof modules, run

```bash
lake env leanchecker -v OrdinaryDesigns Solution
```

The local comparisons used Lean’s kernel, NanoDa and con-ron with the Comparator
sandbox disabled. A proof check establishes the Lean statements. The correspondence
with the manuscript is a separate mathematical question.

## Sources and attribution

The mathematical source is *Hitting times for designs in random hypergraphs*,
by Dong Yeap Kang, Hyunwoo Lee, Yongjin Lee and Abhishek Methuku.
The [metadata](formalization.yaml) identifies the manuscript by its source hash and
maps the results to their Lean declarations.

Abhishek Methuku is the formalization author and responsible maintainer.
OpenAI Codex was used extensively under human direction for Lean formalization,
proof development, verification and statement comparison.

## License and further reading

The Lean code is licensed under [Apache 2.0](LICENSE). See the [proof guide](ProofGuide.md)
and the companion repository for [Paper II](https://github.com/methuku-git-hub/resolvable-designs-lean).
