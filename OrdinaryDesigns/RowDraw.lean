module

public import OrdinaryDesigns.Greedy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Request
open Finset
open scoped Classical
noncomputable section

variable {n k t A m R : ℕ} {V W : Family n t} {Q F : Family n k} {e : Face n t}

theorem replace_count {ι : Type} [DecidableEq ι] [Fintype ι] {β : ι → Type}
    [∀ i, Fintype (β i)] (i : ι) (Z : Finset ((j : ι) → β j))
    (cnt : ∀ x, R * (univ.filter fun y => Function.update x i y ∈ Z).card ≤
      Fintype.card (β i)) :
    R * Z.card ≤ Fintype.card ((j : ι) → β j) := by
  by_cases hz : Z.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hz,card_empty,mul_zero]
    exact Nat.zero_le _
  let X := (j : ι) → β j
  let swap (z : X × β i) := (Function.update z.1 i z.2,z.1 i)
  have inv (z : X × β i) : swap (swap z) = z := by simp [swap]
  let U := univ.filter fun z : X × β i => Function.update z.1 i z.2 ∈ Z
  have eq : U.card = (Z ×ˢ (univ : Finset (β i))).card := by
    apply card_bij' (fun z _ => swap z) (fun z _ => swap z) _ _
      (fun z _ => inv z) (fun z _ => inv z)
    · intro z h
      exact mem_product.mpr ⟨(mem_filter.mp h).2,mem_univ _⟩
    intro z h
    have g : (swap (swap z)).1 ∈ Z := by rw [inv]; exact (mem_product.mp h).1
    exact mem_filter.mpr ⟨mem_univ _,g⟩
  have sum := sum_le_sum (s := univ) (fun x _ => cnt x)
  rw [← mul_sum,sum_const,card_univ,Nat.nsmul_eq_mul] at sum
  have pos : 0 < Fintype.card (β i) := Fintype.card_pos_iff.mpr ⟨hz.choose i⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc,← card_univ,← card_product,← eq]
  unfold U
  rw [card_filter,← univ_product_univ,sum_product,card_univ]
  simp only [card_filter] at sum
  exact sum

theorem all_bad {α : Type} [Fintype α] [DecidableEq α] (D : Finset α)
    (bnd : R * D.card ≤ Fintype.card α) :
    R^m * (univ.filter fun y : Fin m → α => ∀ i, y i ∈ D).card ≤ Fintype.card (Fin m → α) := by
  have eq : (univ.filter fun y : Fin m → α => ∀ i, y i ∈ D) =
      Fintype.piFinset (fun _ : Fin m => D) := by
    ext
    simp [Fintype.mem_piFinset]
  rw [eq,Fintype.card_piFinset,prod_const,card_fin,← mul_pow,Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_left bnd _

theorem unchanged (ew : e ∉ W) (x : Lists n k t m) (y : Fin m → Candidate k e) :
    State A V W F (Function.update x e y) Q ↔ State A V W F x Q := by
  have eq : available W (Function.update x e y) = available W x := by
    apply biUnion_congr rfl
    intro f hf
    have ne : f ≠ e := fun h => ew (h ▸ hf)
    rw [Function.update_of_ne ne]
  constructor <;> intro h <;> refine ⟨h.clean,?_,h.pack,h.root,h.cap⟩
  · exact h.present.trans eq.subset
  exact h.present.trans eq.symm.subset

def fail (A m : ℕ) (V W : Family n t) (F : Family n k) :=
  univ.filter fun x : Lists n k t m => ¬ ∃ Q, State A V W F x Q

/-- A first failure at this root requires all m independent draws to be
bad for a state determined without using this row. -/
theorem first_failure (hk : t < k) (hn : 2*k ≤ n) (ha : A ≤ n)
    (big : 2*R*cost k ≤ A) (hf : 2*R*degree F e.val ≤ B n k t) (ev : e ∈ V) (ew : e ∉ W) :
    R^m * (fail A m V (insert e W) F \ fail A m V W F).card ≤ Fintype.card (Lists n k t m) := by
  refine replace_count e _ ?_
  intro x
  by_cases ok : ∃ Q, State A V W F x Q
  · obtain ⟨Q,hq⟩ := ok
    have b := bad_count_at hk hn ha big hq.cap e hf
    have size : Fintype.card (Candidate k e) = B n k t := by
      unfold Candidate
      rw [Fintype.card_subtype]
      exact full_degree e hk.le
    rw [← size] at b
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (all_bad _ b)
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
    by_contra good
    have now := (unchanged ew x y).mpr hq
    have g : Function.update x e y e j ∉ bad A V (V \ W) Q F e := by
      rw [Function.update_self]
      exact good
    simp only [mem_filter,mem_univ,true_and,mem_sdiff] at hy
    exact (mem_filter.mp hy.1).2 ⟨_,extend now ev ew j g⟩
  have none (y : Fin m → Candidate k e) : Function.update x e y ∈ fail A m V W F := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨D,hd⟩
    exact ok ⟨D,(unchanged ew x y).mp hd⟩
  simp [none]

end
end Designs.Request
