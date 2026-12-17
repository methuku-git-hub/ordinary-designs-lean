module

public import OrdinaryDesigns.InfluenceBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} {n k t s b : ℕ} {S T I : Site n} {U V P : Finset (Site n)}
  {G A D Z : Family n t} {e : Face n t} {w : Face n t → ℝ}
  {a C L ξ ε r : ℝ} {τ : ℕ → ℝ} {v : Site n → ℝ} {K : Site n → Family n t}

variable {E F : Finset α} {Y : Finset β} {d : α → ℝ} {R : β → Finset α}

theorem nonneg (h : ∀ i, 0 ≤ d i) (E : Finset α) : 0 ≤ mass d E :=
  sum_nonneg fun _ _ => h _

theorem mono (p : ∀ i, 0 ≤ d i) (s : E ⊆ F) : mass d E ≤ mass d F :=
  sum_le_sum_of_subset_of_nonneg s (fun i _ _ => p i)

theorem union_mass [DecidableEq α] (p : ∀ i, 0 ≤ d i) (E F : Finset α) :
    mass d (E ∪ F) ≤ mass d E + mass d F := by
  exact le_trans (le_add_of_nonneg_right (nonneg p (E ∩ F))) sum_union_inter.le

theorem many_mass [DecidableEq α] (p : ∀ i, 0 ≤ d i) (Y : Finset β) (R : β → Finset α) :
    mass d (Y.biUnion R) ≤ ∑ j ∈ Y, mass d (R j) := by
  induction Y using Finset.induction_on with
  | empty => simp [mass]
  | @insert x Y h ih =>
    rw [biUnion_insert,sum_insert h]
    exact (union_mass p _ _).trans (add_le_add le_rfl ih)

theorem cover_mass [DecidableEq α] (p : ∀ i, 0 ≤ d i) (sub : E ⊆ F ∪ Y.biUnion R) :
    mass d E ≤ mass d F + ∑ j ∈ Y, mass d (R j) :=
  ((mono p sub).trans (union_mass p _ _)).trans (add_le_add le_rfl (many_mass p _ _))

theorem switch (p : ∀ i, 0 ≤ d i) (g : α → Site n) (sz : ∀ e ∈ E, (g e).card ≤ t)
    (U : Finset (Site n)) :
    ∑ S ∈ U, mass d (E.filter fun e => S ⊆ g e) ≤ 2^t * mass d E := by
  unfold mass
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i m
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have l : U.filter (fun S => S ⊆ g i) ⊆ (g i).powerset :=
    fun S h => mem_powerset.mpr (mem_filter.mp h).2
  apply mul_le_mul_of_nonneg_right _ (p i)
  exact_mod_cast (card_le_card l).trans ((card_powerset _).trans_le
    (Nat.pow_le_pow_right (by decide) (sz i m)))

theorem sum_stars (p : ∀ e, 0 ≤ w e) (D : Family n t) (U : Finset (Site n)) :
    ∑ S ∈ U, mass w (starRows D S) ≤ 2^t * mass w D := by
  have q := switch p Subtype.val (E := D) (t := t) (fun e _ => e.property.le) U
  exact q

/-- Earlier stages form a chain, even when individual deletions
have made some previous choices redundant. -/
def Nested (E : Finset α) (past : α → Finset β) :=
  ∀ i ∈ E, ∀ j ∈ E, past i ⊆ past j ∨ past j ⊆ past i

theorem Nested.latest {past : α → Finset β} (h : Nested E past)
    (s : F ⊆ E) (ne : F.Nonempty) :
    ∃ i ∈ F, ∀ j ∈ F, past j ⊆ past i := by
  obtain ⟨i,m,v⟩ := exists_mem_eq_sup F ne (fun i => (past i).card)
  refine ⟨i,m,?_⟩
  intro j l
  rcases h j (s l) i (s m) with q|q
  · exact q
  have a : (past j).card ≤ (past i).card := v ▸ le_sup (f := fun i => (past i).card) l
  exact (eq_of_subset_of_card_le q a).symm.subset

end
end Designs.Prune
