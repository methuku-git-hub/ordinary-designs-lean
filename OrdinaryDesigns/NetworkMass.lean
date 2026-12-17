module

public import OrdinaryDesigns.Networks
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Network
open Finset Real Polymer
open scoped Classical
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β] {s : α → Finset β}
  {X Y Z D : Finset α} {i : α}

def near (D : Finset α) (s : α → Finset β) (i : α) :=
  D.filter fun j => ¬Disjoint (s j) (s i)

def list (D : Finset α) (s : α → Finset β) (m : ℕ) :=
  D.powerset.filter fun X => X.card ≤ m ∧ Linked s X

variable {w b : α → ℝ}

omit [DecidableEq β] in
theorem forest_bound (F : Finset (Finset α)) (J : Finset α)
    (wp : ∀ i, 0 ≤ w i)
    (one : ∀ i ∈ J, ∑ X ∈ F with i ∈ X, ∏ j ∈ X, w j ≤ b i) :
    ∑ U ∈ (atRoots F id J).powerset, ∏ X ∈ U, ∏ j ∈ X, w j ≤
      exp (∑ i ∈ J, b i) := by
  refine (all_subsets _ _ (fun _ => prod_nonneg fun _ _ => wp _)).trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ ∑ X ∈ atRoots F id J, ∑ i ∈ J with i ∈ X, ∏ j ∈ X, w j := by
      apply sum_le_sum
      intro X h
      obtain ⟨i,a,c⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
      apply single_le_sum _ (show i ∈ J.filter (fun i => i ∈ X) from mem_filter.mpr ⟨c,a⟩)
      exact fun _ _ => prod_nonneg fun _ _ => wp _
    _ ≤ _ := by
      simp_rw [sum_filter (s := J)]
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      rw [← sum_filter]
      apply le_trans _ (one i hi)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
        (fun X _ _ => prod_nonneg fun _ _ => wp _)

theorem children {m : ℕ} {F : Finset (Finset α)}
    (h : X ∈ list D s (m+1)) (hit : i ∈ X)
    (a : components s (X.erase i) F) : F ⊆ atRoots (list D s m) id (near D s i) := by
  obtain ⟨x,size,conn⟩ := mem_filter.mp h
  have inside := mem_powerset.mp x
  intro Y mY
  have y := a.sub mY
  have sub := y.trans ((erase_subset _ _).trans inside)
  have le : Y.card ≤ m := (card_le_card y).trans (by rw [card_erase_of_mem hit]; omega)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr sub,le,a.2.1 _ mY⟩,?_⟩
  obtain ⟨x,hx,hi⟩ := not_disjoint_iff.mp (touches conn hit a mY)
  obtain ⟨j,mj,xj⟩ := mem_biUnion.mp hx
  exact fun d => disjoint_left.mp d mj (mem_filter.mpr ⟨sub mj,
    fun z => disjoint_left.mp z xj hi⟩)

/-- A weighted bound for connected sets of intersecting objects.
The budgets may differ from one object to the next. -/
theorem tree_bound (wp : ∀ i, 0 ≤ w i)
    (step : ∀ i ∈ D, w i * exp (∑ j ∈ near D s i, b j) ≤ b i)
    (m : ℕ) (i : α) (hi : i ∈ D) :
    ∑ X ∈ list D s m with i ∈ X, ∏ j ∈ X, w j ≤ b i := by
  induction m generalizing i with
  | zero =>
    have z : (list D s 0).filter (fun X => i ∈ X) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X h
      exact (card_pos.mpr ⟨_,(mem_filter.mp h).2⟩).not_ge (mem_filter.mp (mem_filter.mp h).1).2.1
    rw [z,sum_empty]
    exact (mul_nonneg (wp i) (exp_pos _).le).trans (step i hi)
  | succ m ih =>
    let F := (atRoots (list D s m) id (near D s i)).powerset
    let a (U : Finset (Finset α)) := w i * ∏ X ∈ U, ∏ j ∈ X, w j
    have nn (U) (_ : U ∈ F) : 0 ≤ a U := mul_nonneg (wp i)
      (prod_nonneg fun _ _ => prod_nonneg fun _ _ => wp _)
    refine (mass_bound nn (fun U => insert i (U.biUnion id)) ?_).trans ?_
    · intro X h
      obtain ⟨mX,m⟩ := mem_filter.mp h
      obtain ⟨U,u⟩ := split s (X.erase i)
      refine ⟨U,mem_powerset.mpr (children mX m u),by rw [u.1,insert_erase m],?_⟩
      unfold a
      rw [← u.product,mul_prod_erase _ w m]
    unfold a F
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (forest_bound _ _ wp
      (fun j h => ih j (mem_filter.mp h).1)) (wp i)).trans (step i hi)

end
end Designs.Network
