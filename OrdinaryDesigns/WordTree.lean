module

public import OrdinaryDesigns.CoinTail
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Words
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] {E T : Finset (α × α)} {U : Finset α}

/-- Edges can be stored in either orientation. -/
def Touch (e : α × α) (B : Finset α) : Prop := e.1 ∈ B ∨ e.2 ∈ B

def Connected (E : Finset (α × α)) :=
  ∀ U : Finset α, U.Nonempty → U ≠ univ →
    ∃ e ∈ E, (e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.2 ∈ U ∧ e.1 ∉ U)

structure Tree (E T : Finset (α × α)) (U : Finset α) : Prop where
  sub : T ⊆ E
  endpoints : ∀ e ∈ T, e.1 ∈ U ∧ e.2 ∈ U
  size : T.card+1 = U.card
  hits : ∀ B, (U ∩ B).card ≤ (T.filter fun e => Touch e B).card + if U ⊆ B then 1 else 0

omit [Fintype α] in
theorem Tree.grow (h : Tree E T U) {x : α} (out : x ∉ U)
    {e : α × α} (he : e ∈ E)
    (edge : (e.1 ∈ U ∧ e.2 = x) ∨ (e.2 ∈ U ∧ e.1 = x)) :
    Tree E (insert e T) (insert x U) := by
  have fresh : e ∉ T := by
    intro g
    obtain ⟨a,b⟩ := h.endpoints _ g
    rcases edge with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> contradiction
  refine ⟨insert_subset he h.sub,?_,?_,?_⟩
  · intro f hf
    rcases mem_insert.mp hf with rfl | a
    · rcases edge with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;> simp [s]
    obtain ⟨a,b⟩ := h.endpoints _ a
    exact ⟨mem_insert_of_mem a,mem_insert_of_mem b⟩
  · rw [card_insert_of_notMem fresh,card_insert_of_notMem out,h.size]
  intro B
  have old := h.hits B
  have score : ((insert e T).filter fun f => Touch f B).card =
      (T.filter fun f => Touch f B).card + if Touch e B then 1 else 0 := by
    rw [filter_insert]
    split
    · rw [card_insert_of_notMem (fun a => fresh (mem_filter.mp a).1)]
    simp
  simp only [score,insert_subset_iff]
  by_cases hx : x ∈ B
  · have yes : Touch e B := by rcases edge with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [Touch,hx]
    have eq : insert x U ∩ B = insert x (U ∩ B) := by ext; simp [hx]
    rw [eq,card_insert_of_notMem (fun a => out (mem_inter.mp a).1),
      ite_eq_left yes]
    simp only [hx,true_and]
    omega
  have eq : insert x U ∩ B = U ∩ B := by ext; simp; grind
  rw [eq,ite_eq_right (show ¬(x ∈ B ∧ U ⊆ B) from fun a => hx a.1)]
  by_cases b : U ⊆ B
  · have yes : Touch e B := by
      rcases edge with ⟨u,_⟩ | ⟨u,_⟩
      · exact Or.inl (b u)
      exact Or.inr (b u)
    rw [ite_eq_left yes]
    rw [ite_eq_left b] at old
    omega
  rw [ite_eq_right b] at old
  omega

theorem spanning [Nonempty α] (conn : Connected E) : ∃ T, Tree E T univ := by
  have grow (m : ℕ) (U : Finset α) (ne : U.Nonempty)
      (le : Fintype.card α ≤ U.card + m) (T) (h : Tree E T U) : ∃ Z, Tree E Z univ := by
    induction m generalizing U T with
    | zero =>
      have eq : U = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using le)
      exact ⟨_,eq ▸ h⟩
    | succ m ih =>
      by_cases a : U = univ
      · exact ⟨_,a ▸ h⟩
      obtain ⟨e,he,edge⟩ := conn U ne a
      rcases edge with ⟨u,v⟩ | ⟨u,v⟩
      · exact ih _ (insert_nonempty _ _) (by rw [card_insert_of_notMem v]; omega) _
          (h.grow v he (Or.inl ⟨u,rfl⟩))
      exact ih _ (insert_nonempty _ _) (by rw [card_insert_of_notMem v]; omega) _
        (h.grow v he (Or.inr ⟨u,rfl⟩))
  let a := Classical.arbitrary α
  apply grow (Fintype.card α) {a} (singleton_nonempty _) (Nat.le_add_left _ _) ∅
  refine ⟨empty_subset _,by simp,by simp,?_⟩
  intro B
  by_cases h : a ∈ B <;> simp [h]

theorem meets (conn : Connected E) (p : 2 ≤ Fintype.card α) (x : α) :
    ∃ e ∈ E, e.1 = x ∨ e.2 = x := by
  have ne : ({x} : Finset α) ≠ univ := by
    intro h
    have a := congrArg card h
    rw [card_univ,card_singleton] at a
    omega
  obtain ⟨e,h,a⟩ := conn {x} (singleton_nonempty _) ne
  exact ⟨e,h,a.imp (fun b => mem_singleton.mp b.1) (fun b => mem_singleton.mp b.1)⟩

end
end Designs.Words
