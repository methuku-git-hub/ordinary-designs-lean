module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Prod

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
  @Finset.sup ℕ (Face n j)
    (@Lattice.toSemilatticeSup ℕ (@DistribLattice.toLattice ℕ instDistribLatticeNat))
    Nat.instOrderBot univ (fun U => degree G U.val)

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
fixed forbidden family the rules are chosen independently of the requested
error bound, before the ordering is sampled. -/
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

end
end Designs

namespace Designs
open Finset
noncomputable section
open scoped Classical

variable {n k t h v u : ℕ} {p : ℝ}

/-- The probability of a particular j-subset, and the probability of size j. -/
def atom (p : ℝ) (M j : ℕ) := p ^ j * (1-p) ^ (M-j)
def bin (p : ℝ) (M j : ℕ) := atom p M j * (M.choose j : ℝ)

/-- Independent Bernoulli retention of each allowed block. -/
def bernoulli (F : Family n k) (p : ℝ) (event : Family n k → Prop) : ℝ :=
  ∑ D ∈ (allowed F).powerset, if event D then atom p (allowed F).card D.card else 0

/-- Probability of fewer than v successes. -/
def lowerTail (M v : ℕ) (p : ℝ) := ∑ j ∈ range v, bin p M j

def psi (t v : ℕ) (F : Family n k) (p : ℝ) :=
  ∑ e : Face n t, lowerTail (B n k t - degree F e.val) v p

/-- Equation (2.3), with the factorial correction. -/
def AtWindow (n k t v : ℕ) (p x : ℝ) : Prop :=
  p * B n k t = Real.log (N n t) + ((v-1 : ℕ) : ℝ) * Real.log (Real.log (N n t)) -
    Real.log ((v-1).factorial : ℝ) + x

def Approximation (k t h : ℕ) (η : ℝ) (event : {n : ℕ} → ℕ → Family n k → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ F : Family n k,
    (delta t F : ℝ) ≤ η * B n k t → ∀ v, 1 ≤ v → v ≤ h → Admissible n k t v →
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    |bernoulli F p (event v) - Real.exp (-psi t v F p)| < ε

def CompleteLimit (k t h : ℕ) : Prop :=
  ∀ x ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v, 1 ≤ v → v ≤ h →
    Admissible n k t v → ∀ p : ℝ, 0 ≤ p → p ≤ 1 → AtWindow n k t v p x →
    |bernoulli (∅ : Family n k) p (HasDesign t v) - Real.exp (-Real.exp (-x))| < ε

/-- Paper I, Corollary 3. The error is uniform in the allowed host and p. -/
def Window : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
  ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧
    Approximation k t h η (fun v => HasDesign t v) ∧ CompleteLimit k t h

end
end Designs

namespace Designs
open Finset
open scoped Classical
noncomputable section

variable {n k t h m : ℕ} {a : Schedule h}

/-- One entry is an incident block. The type allows forbidden blocks. -/
abbrev Candidate (k : ℕ) (e : Face n t) := {T : Face n k // e.val ⊆ T.val}

/-- Uniform counting on this finite type is the product law with replacement. -/
abbrev Lists (n k t m : ℕ) := (e : Face n t) → Fin m → Candidate k e

def seen (x : Lists n k t m) : Family n k :=
  univ.biUnion fun e => univ.image fun r => (x e r).val

def Divisible (k : ℕ) (g : Face n t → ℕ) : Prop :=
  ∀ j < t, ∀ U : Face n j, L k t j ∣ ∑ e : Face n t with U.val ⊆ e.val, g e

namespace Residual
/-- A supply of independent lists. The error parameter is an exponent. -/
def Reliable (t κ M : ℕ) (p : Family n k → Prop) : Prop :=
  ∀ m, n ≤ 2^(κ*m) →
    n^M * (univ.filter fun x : Lists n k t m => ¬ p (seen x)).card ≤
      Fintype.card (Lists n k t m)

/-- Realize the specified loads using distinct available blocks. -/
def Fill (g : Face n t → ℕ) (F X : Family n k) : Prop :=
  ∃ P : Family n k, Disjoint P F ∧ P ⊆ X ∧ ∀ e, degree P e.val = g e

/-- Zero-one demand on the specified row set. -/
def loadOf (W : Family n t) (e : Face n t) := if e ∈ W then 1 else 0

/-- Part (b) of the reserve proposition. X already contains the reserve blocks. -/
structure Absorbs (R P : Family n t) (F X : Family n k) : Prop where
  sub : P ⊆ R
  fill : ∀ U ⊆ P, Divisible k (loadOf (R \ U)) → Fill (loadOf (R \ U)) F X

/-- A complex with at most n/D missing one-point extensions at each present
face. Points of the face itself count among the unavailable extensions. -/
def Dense (D : ℕ) (G : Family n t) : Prop :=
  ∃ X : Finset (Finset (Fin n)), ∅ ∈ X ∧
    (∀ U ∈ X, U.card ≤ t ∧ ∀ V ⊆ U, V ∈ X) ∧
    (∀ e : Face n t, e ∈ G ↔ e.val ∈ X) ∧
    ∀ U ∈ X, U.card < t →
      D * (univ.filter fun x : Fin n => x ∈ U ∨ insert x U ∉ X).card ≤ n

end Residual

namespace Extension
/-- Except for the requested row, all rows of this block may be taken
from the reserve. -/
def Through (P : Family n t) (e : Face n t) (B : Face n k) :=
  e.val ⊆ B.val ∧ ∀ f : Face n t, f.val ⊆ B.val → f = e ∨ f ∈ P

def options (P : Family n t) (F : Family n k) (e : Face n t) :=
  univ.filter fun B : Candidate k e => B.val ∉ F ∧ Through P e B.val

def Many (C : ℕ) (P : Family n t) (F : Family n k) (e : Face n t) :=
  n^d k t ≤ C * (options P F e).card

end Extension

namespace Link
/-- H contains the faces already processed. -/
def Live (H : Finset (Finset (Fin n))) (U : Finset (Fin n)) :=
  ∀ S ∈ H, ¬ S ⊆ U

end Link

namespace Reserve
open Link Extension Residual
def layer (s : ℕ) (M : Finset (Finset (Fin n))) : Family n s :=
  univ.filter fun e => e.val ∈ M

def SmallFaces (D t : ℕ) (M : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ M, S.Nonempty ∧ S.card < t) ∧
    ∀ s, 1 ≤ s → s < t → D * delta (s-1) (layer s M) ≤ n

/-- The portion of the reserve proposition used in the proof. The families
inside Absorbs are chosen once for all divisible deletions. -/
def Data (D C : ℕ) (G : Family n t) (F X : Family n k) :=
  ∃ R P Z : Family n t, ∃ M : Finset (Finset (Fin n)),
    R ⊆ G ∧ Divisible k (loadOf R) ∧ D * delta (t-1) R ≤ n ∧
    Absorbs R P F X ∧ SmallFaces D t M ∧ D * delta (t-1) Z ≤ n ∧
    ∀ e ∈ G \ R, Live M e.val → e ∉ Z → Many C P F e

/-- Reserve construction on a dense complex for an arbitrary prescribed
positive coefficient in the list length. No divisibility assumption on G. -/
def Construction (k t κ p : ℕ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ E C : ℕ, 1 ≤ E ∧ 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ G : Family n t, Dense E G → ∀ F : Family n k, E * delta t F ≤ B n k t →
      Reliable t κ p (Data D C G F)

end Reserve

namespace Link
open Reserve
/-- Exactly the reserve input used for higher strengths. -/
def Reserves : Prop :=
  ∀ k t κ p, t < k → 2 ≤ t → 1 ≤ κ → 1 ≤ p → Construction k t κ p

end Link

end

/-- Paper I, Lemma 2 reduced to the higher-strength reserve construction. -/
theorem lemmaTwoReduction : Link.Reserves → Prescribing := by
  sorry

/-- Theorem 1 conditional on Lemma 2. -/
theorem theoremOne : Prescribing → Ordinary := by
  sorry

/-- Corollary 3 conditional on Theorem 1. -/
theorem corollaryThree : Ordinary → Window := by
  sorry

end Designs
