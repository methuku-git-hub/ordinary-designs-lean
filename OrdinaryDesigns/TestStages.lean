module

public import OrdinaryDesigns.TestTable
public import OrdinaryDesigns.TestConstants
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Fourier Signed Cut Pattern
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

abbrev Pick (n t : ℕ) :=
  Face n (2*t) × (Face n t → Site n) × (Site n → Site n)

def width (k t : ℕ) := 3*t + 2^(3*t)*(k-t) + (k+t)

def keys (t : ℕ) (R S : Site n) :=
  (tile t (R ∪ S)).filter fun y => ¬Disjoint y.val R

def extra (F : Face n t → Site n) (y : Face n t) := F y \ y.val

def stage (R S : Site n) (F : Face n t → Site n) :=
  R ∪ S ∪ (keys t R S).biUnion (extra F)

def finish (S : Site n) (i : Pick n t) :=
  i.2.2 (stage i.1.val S i.2.1)

def replaceAt (k : ℕ) (R : Site n) (F : Face n t → Site n) (y : Face n t) :
    Option (Face n k) :=
  if Disjoint y.val R then none else
    if h : (F y).card = k then some ⟨F y,h⟩ else none

def probe (k : ℕ) (i : Pick n t) : Probe n k t where
  R := i.1.val
  size := i.1.property.ge
  p := replaceAt k i.1.val i.2.1
  U e := stage i.1.val e.val i.2.1
  X e := finish e.val i

def finalOptions (G : Family n t) (k b : ℕ) (H : Site n) : Finset (Site n) :=
  if H.card+(k+t) ≤ b then completions G (H.card+(k+t)) H else {∅}

def ValidPick (G : Family n t) (k b : ℕ) (i : Pick n t) :=
  (∀ y, i.2.1 y ∈ completions G k y.val) ∧
    ∀ H, i.2.2 H ∈ finalOptions G k b H

variable {i : Pick n t} {F : Face n t → Site n} {y : Face n t}

theorem key_iff : y ∈ keys t R S ↔ y.val ⊆ R ∪ S ∧ ¬Disjoint y.val R := by
  simp [keys,tile]

theorem num_keys (R S : Site n) (t : ℕ) :
    (keys t R S).card ≤ 2^(R.card+S.card) :=
  (card_le_card (filter_subset _ _)).trans ((tile_size _ _).le.trans
    ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (card_union_le _ _))))

theorem stage_core (R S : Site n) (F : Face n t → Site n) : R ∪ S ⊆ stage R S F :=
  subset_union_left

theorem stage_block (F : Face n t → Site n) (hy : y ∈ keys t R S) : F y ⊆ stage R S F := by
  intro x m
  by_cases u : x ∈ y.val
  · exact stage_core R S F ((key_iff.mp hy).1 u)
  exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_sdiff.mpr ⟨m,u⟩⟩)

theorem card_extra (ok : ∀ y, F y ∈ completions G k y.val) (y : Face n t) :
    (extra F y).card = k-t := by
  obtain ⟨s,q,_⟩ := mem_completions.mp (ok y)
  rw [extra,card_sdiff_of_subset q,s,y.property]

theorem stage_bound (R S : Site n) (ok : ∀ y, F y ∈ completions G k y.val) :
    (stage R S F).card ≤ R.card+S.card+(keys t R S).card*(k-t) := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_union_le _ _)
  exact card_biUnion_le.trans_eq (by simp [card_extra ok])

theorem stage_width (r : R.card = 2*t) (s : S.card ≤ t)
    (ok : ∀ y, F y ∈ completions G k y.val) :
    (stage R S F).card + (k+t) ≤ width k t := by
  have le : R.card+S.card ≤ 3*t := by omega
  exact Nat.add_le_add_right ((stage_bound R S ok).trans (Nat.add_le_add le
    (Nat.mul_le_mul_right _ ((num_keys R S t).trans (Nat.pow_le_pow_right (by decide) le))))) _

end
end Designs.Testing
