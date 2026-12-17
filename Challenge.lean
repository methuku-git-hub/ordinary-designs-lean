module

public import Mathlib.Basic.Real.Basic

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.Permutation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! # Common definitions and Paper I, Lemma 2 (Paper II, Lemma I.2)

Points are labelled from 0. Families are finite sets of faces, so repeated
blocks cannot contribute twice. List *positions*, in contrast, are labelled.
-/

namespace Designs
open Finset
noncomputable section

abbrev Face (n r : ℕ) := {U : Finset (Fin n) // U.card = r}
abbrev Family (n r : ℕ) := Finset (Face n r)
abbrev History (n k : ℕ) := List (Face n k)

variable {n k t h : ℕ}

/-- The five parameters of (1.1). -/
def d (k t : ℕ) := k - t
def b (k t : ℕ) := k.choose t
def N (n t : ℕ) := n.choose t
def B (n k t : ℕ) := (n - t).choose (d k t)
def L (k t j : ℕ) := (k - j).choose (t - j)

def degree (G : Family n k) (U : Finset (Fin n)) : ℕ :=
  (G.filter fun T => U ⊆ T.val).card

def delta (j : ℕ) (G : Family n k) : ℕ :=
  (univ : Family n j).sup fun U => degree G U.val

def covered (t : ℕ) (G : Family n k) : Family n t :=
  univ.filter fun e => 0 < degree G e.val

def IsDesign (t v : ℕ) (D : Family n k) : Prop :=
  1 ≤ v ∧ ∀ e : Face n t, degree D e.val = v

def IsPacking (t : ℕ) (P : Family n k) : Prop := delta t P ≤ 1

/-- Admissibility at the individual index, (1.2). -/
def Admissible (n k t v : ℕ) : Prop :=
  ∀ j : ℕ, j < t → L k t j ∣ v * (n - j).choose (t - j)

def allowed (F : Family n k) : Family n k := univ \ F

/-- All orderings of the allowed blocks. Each occurs once. -/
def orders (F : Family n k) : Finset (History n k) :=
  (allowed F).toList.permutations.toFinset

def H (w : History n k) (j : ℕ) : Family n k := (w.take j).toFinset

def MinDegree (t v : ℕ) (G : Family n k) : Prop :=
  ∀ e : Face n t, v ≤ degree G e.val

/-- Graph of the finite part of a first hitting time. No witness means infinity. -/
def First (w : History n k) (p : Family n k → Prop) (j : ℕ) : Prop :=
  j ≤ w.length ∧ p (H w j) ∧ ∀ r < j, ¬ p (H w r)

/-- (1.3), expressed as τ_v = j < ∞. -/
def Tau (t v : ℕ) (w : History n k) (j : ℕ) : Prop :=
  First w (MinDegree t v) j

/-- Positive increments with total at most h have both length and entries at most h.
The subtype includes every such nonempty sequence. -/
abbrev Schedule (h : ℕ) :=
  {z : (Σ s : Fin (h+1), Fin s.val → Fin (h+1)) //
    1 ≤ z.1.val ∧ (∀ i, 1 ≤ (z.2 i).val) ∧ (∑ i, (z.2 i).val) ≤ h}

abbrev Stage (a : Schedule h) := Fin a.val.1.val

def step (a : Schedule h) (i : Stage a) := (a.val.2 i).val

def level (a : Schedule h) (i : Stage a) :=
  ∑ j : Stage a, if j ≤ i then step a j else 0

def Valid (n k t : ℕ) (a : Schedule h) : Prop :=
  ∀ i, Admissible n k t (step a i)

/-- Values on lists which are not prefixes of an ordering can be arbitrary. -/
abbrev Rules (n k : ℕ) (a : Schedule h) := Stage a → History n k → Family n k

/-- (2.1). Positions rather than distinct entries are counted, even for T = ∅. -/
def ListBound (t J : ℕ) {l : ℕ} (p : Fin l → Family n k) : Prop :=
  ∀ T : Family n k,
    (J * n ^ d k t) ^ T.card * (univ.filter fun i => T ⊆ p i).card ≤ l

/-- Per-stage hypotheses. The list is chosen after the prohibited family C. -/
def PackingHyp (t J K : ℕ) (P : Set (Family n k)) : Prop :=
  (∀ Q ∈ P, IsPacking t Q ∧ J * delta (t-1) Q ≤ n) ∧
  (t = 1 → ∅ ∈ P) ∧
  (2 ≤ t → ∀ C : Family n k, K * delta 1 C ≤ n ^ (k-1) →
    ∃ l : ℕ, 1 ≤ l ∧ ∃ p : Fin l → Family n k,
      (∀ i, p i ∈ P ∧ Disjoint (p i) C) ∧ ListBound t J p)

/-- The time, design and prefix clauses of (2.2) for the whole schedule.
The extra predicate specifies what is required of each chosen design. -/
def Success (t : ℕ) (a : Schedule h) (extra : Stage a → Family n k → Prop)
    (Φ : Rules n k a) (w : History n k) : Prop :=
  ∃ j : Stage a → ℕ,
    (∀ i, Tau t (level a i) w (j i)) ∧
    let D := fun i => Φ i (w.take (j i))
    (∀ i, IsDesign t (step a i) (D i) ∧ D i ⊆ H w (j i) ∧ extra i (D i)) ∧
    Pairwise fun i i' => Disjoint (D i) (D i')

def ContainsPacking (P : Set (Family n k)) (D : Family n k) : Prop :=
  ∃ Q ∈ P, Q ⊆ D

/-- One exceptional set of orderings for the entire predicate. -/
def Except (u : ℕ) (F : Family n k) (p : History n k → Prop) : Prop :=
  ∃ Z ⊆ orders F, u * Z.card ≤ (orders F).card ∧ ∀ w ∈ orders F, w ∉ Z → p w

/-- Prescribing a packing at the hitting times. Paper I, Lemma 2, page 5. -/
def Prescribing : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    ∃ J : ℕ, J ≥ 2 ∧ ∀ K u : ℕ, K ≥ 1 → u ≥ 1 →
      ∃ n₀ : ℕ, n₀ ≥ k ∧ ∀ n ≥ n₀,
        ∀ a : Schedule h, Valid n k t a →
        ∀ F : Family n k, J * K * delta t F ≤ B n k t →
        ∀ P : Stage a → Set (Family n k), (∀ i, PackingHyp t J K (P i)) →
        ∃ Φ : Rules n k a, Except u F (Success t a (fun i => ContainsPacking (P i)) Φ)

end
end Designs

namespace Designs
noncomputable section

variable {n k h : ℕ}

def HasDesign (t v : ℕ) (G : Family n k) : Prop :=
  ∃ D ⊆ G, IsDesign t v D

def SigmaTime (t v : ℕ) (w : History n k) (j : ℕ) : Prop :=
  First w (HasDesign t v) j

/-- Equality at a common finite rank, simultaneously for all admissible indices. -/
def Hits (t h : ℕ) (w : History n k) : Prop :=
  ∀ v : ℕ, 1 ≤ v → v ≤ h → Admissible n k t v →
    ∃ j, SigmaTime t v w j ∧ Tau t v w j

/-- Theorem 1. The same good orderings work for every schedule. For each
fixed forbidden family the rules are fixed before the ordering is sampled. -/
def Ordinary : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    ∃ η : ℝ, 0 < η ∧ ∀ u : ℕ, 1 ≤ u →
      ∃ n₀ : ℕ, k ≤ n₀ ∧ ∀ n ≥ n₀, ∀ F : Family n k,
        (delta t F : ℝ) ≤ η * B n k t →
        ∃ Φ : (a : Schedule h) → Rules n k a, Except u F fun w =>
          Hits t h w ∧ ∀ a : Schedule h, Valid n k t a →
            Success t a (fun _ _ => True) (Φ a) w

end
end Designs

namespace Designs

/-- Theorem 1 conditional on Lemma 2. Only the comparison statement has a hole. -/
theorem theoremOne : Prescribing → Ordinary := by
  sorry

end Designs
