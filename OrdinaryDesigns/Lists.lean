module

public import OrdinaryDesigns.Process
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Designs
open Finset
noncomputable section
open scoped Classical

variable {n k t h m v J K κ : ℕ}

/-- One entry is an incident block. The type allows forbidden blocks. -/
abbrev Candidate (k : ℕ) (e : Face n t) := {T : Face n k // e.val ⊆ T.val}

/-- Uniform counting on this finite type is the product law with replacement. -/
abbrev Lists (n k t m : ℕ) := (e : Face n t) → Fin m → Candidate k e

def seen (x : Lists n k t m) : Family n k :=
  univ.biUnion fun e => univ.image fun r => (x e r).val

/-- (3.2). The penultimate bound concerns distinct rows, not blocks. -/
def SeedBounds (t v J K : ℕ) (S F : Family n k) : Prop :=
  Disjoint S F ∧ delta t S ≤ v ∧
  J * K * delta (t-1) (covered t S) ≤ n ∧ J * K * delta t F ≤ 2 * B n k t

def Completes (v : ℕ) (P : Set (Family n k)) (S F : Family n k)
    (x : Lists n k t m) (D : Family n k) : Prop :=
  IsDesign t v D ∧ S ⊆ D ∧ ContainsPacking P D ∧ Disjoint D F ∧ D \ S ⊆ seen x

def failures (t m v : ℕ) (P : Set (Family n k)) (S F : Family n k) :
    Finset (Lists n k t m) :=
  univ.filter fun x => ¬ ∃ D, Completes v P S F x D

def ListEstimate (n k t h κ J K : ℕ) : Prop :=
  ∀ v : ℕ, 1 ≤ v → v ≤ h → Admissible n k t v →
  ∀ P : Set (Family n k), PackingHyp t J K P →
  ∀ S F : Family n k, SeedBounds t v J K S F →
  ∀ m : ℕ, n ≤ 2 ^ (κ * m) →
    n * (failures t m v P S F).card ≤ Fintype.card (Lists n k t m)

/-- Paper I, Lemma 4. J is chosen after κ and before K. -/
def IndependentLists : Prop :=
  ∀ k t h κ : ℕ, k > t → t ≥ 1 → h ≥ 1 → κ ≥ 1 →
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ K : ℕ, 1 ≤ K →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ListEstimate n k t h κ J K

/-- Choosing a completion canonically makes replay on prefixes possible. -/
def select (v : ℕ) (P : Set (Family n k)) (S F : Family n k)
    (x : Lists n k t m) : Family n k :=
  if ok : ∃ D, Completes v P S F x D then Classical.choose ok else ∅

theorem select_ok {P : Set (Family n k)} {S F : Family n k} {x : Lists n k t m}
    (hx : x ∉ failures t m v P S F) : Completes v P S F x (select v P S F x) := by
  have ok : ∃ D, Completes v P S F x D := by simpa [failures] using hx
  rw [select, dite_eq_left ok]
  exact Classical.choose_spec ok

/-- Any extra block avoids every row whose demand is saturated by the seed. -/
theorem saturated {S D : Family n k} {e : Face n t} (sub : S ⊆ D)
    (full : degree S e.val = degree D e.val) {T : Face n k} (hT : T ∈ D)
    (he : e.val ⊆ T.val) : T ∈ S := by
  have eq : (S.filter fun U => e.val ⊆ U.val) = D.filter fun U => e.val ⊆ U.val :=
    eq_of_subset_of_card_le (filter_subset_filter _ sub) full.ge
  exact (mem_filter.mp (eq.symm ▸ (mem_filter.mpr ⟨hT, he⟩ :
    T ∈ D.filter fun U => e.val ⊆ U.val) : T ∈ S.filter fun U => e.val ⊆ U.val)).1

/-- Exceptional rows, prescribed blocks and candidate ranks of Section 4. -/
structure Prepared (t J K : ℕ) (a : Schedule h) (F : Family n k)
    (S : Stage a → Family n k) (E : Family n t) (w : History n k)
    (r : Stage a → ℕ) : Prop where
  disj : Pairwise fun i j => Disjoint (S i) (S j)
  clean : ∀ i, Disjoint (S i) F
  load : ∀ i, delta t (S i) ≤ step a i
  sparse : ∀ i, J * K * delta (t-1) (covered t (S i)) ≤ n
  full : ∀ i, ∀ e ∈ E, degree (S i) e.val = step a i
  rooted : ∀ i, ∀ T ∈ S i, ∃ e ∈ E, e.val ⊆ T.val
  available : ∀ i, S i ⊆ H w (r i)
  increasing : Monotone r
  finite : ∀ i, r i ≤ w.length
  early : ∀ i, ∀ j < r i, ¬ MinDegree t (level a i) (H w j)

/-- The usable part of a manufactured array is present by the proposed rank. -/
def Usable (F : Family n k) (E : Family n t) (x : Lists n k t m)
    (G : Family n k) : Prop :=
  ∀ T ∈ seen x, T ∉ F → (∀ e ∈ E, ¬ e.val ⊆ T.val) → T ∈ G

theorem completion_available {P : Set (Family n k)} {S D F R G : Family n k}
    {E : Family n t} {x : Lists n k t m} (ok : Completes v P S R x D)
    (sub : F ⊆ R) (full : ∀ e ∈ E, degree S e.val = v)
    (seed : S ⊆ G) (usable : Usable F E x G) : D ⊆ G := by
  intro T hT
  by_cases hs : T ∈ S
  · exact seed hs
  refine usable T (ok.2.2.2.2 (mem_sdiff.mpr ⟨hT, hs⟩))
    (fun hf => disjoint_left.mp ok.2.2.2.1 hT (sub hf)) ?_
  exact fun e he het => hs (saturated (e := e) ok.2.1
    ((full e he).trans (ok.1.2 e).symm) hT het)

variable {a : Schedule h}

/-- Add the previously used designs to the forbidden blocks. -/
def ban (F : Family n k) (D : Stage a → Family n k) (i : Stage a) : Family n k :=
  F ∪ (univ.filter (· < i)).biUnion D

theorem ban_bound {F : Family n k} {D : Stage a → Family n k} {i : Stage a}
    (hd : ∀ j < i, IsDesign t (step a j) (D j)) :
    delta t (ban F D i) ≤ delta t F + h := by
  apply Finset.sup_le
  intro e _
  unfold degree ban
  rw [filter_union, filter_biUnion]
  apply (card_union_le _ _).trans
  refine Nat.add_le_add (degree_le_delta F e) (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := step a) ?_).trans
    ((sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans (sum_step_le a))
  exact fun j hj => (hd j (mem_filter.mp hj).2).2 e |>.le

theorem next_seed {F : Family n k} {S D : Stage a → Family n k} {E : Family n t}
    {w : History n k} {r : Stage a → ℕ} {i : Stage a}
    (prep : Prepared t J K a F S E w r) (hf : J * K * delta t F ≤ B n k t)
    (size : J * K * h ≤ B n k t)
    (hd : ∀ j < i, IsDesign t (step a j) (D j) ∧ S j ⊆ D j) :
    SeedBounds t (step a i) J K (S i) (ban F D i) := by
  refine ⟨disjoint_union_right.mpr ⟨prep.clean i, ?_⟩, prep.load i, prep.sparse i, ?_⟩
  · apply (disjoint_biUnion_right _ _ _).mpr
    intro j hj
    have ji := (mem_filter.mp hj).2
    obtain ⟨des, sub⟩ := hd j ji
    apply disjoint_left.mpr
    intro T hi hT
    obtain ⟨e, he, inc⟩ := prep.rooted i T hi
    exact disjoint_left.mp (prep.disj (ne_of_gt ji)) hi
      (saturated (e := e) sub ((prep.full j e he).trans (des.2 e).symm) hT inc)
  · have lim := ban_bound (F := F) (D := D) (i := i) (t := t) fun j hj => (hd j hj).1
    apply (Nat.mul_le_mul_left (J*K) lim).trans
    rw [Nat.mul_add, two_mul]
    exact Nat.add_le_add hf size

end
end Designs
