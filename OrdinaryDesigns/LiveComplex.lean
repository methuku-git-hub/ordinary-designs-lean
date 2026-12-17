module

public import OrdinaryDesigns.InitialDebt
public import OrdinaryDesigns.UnsafeLinks
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n t k A m D : ℕ} {M H : Finset (Finset (Fin n))}
  {G : Family n t} {Q : Family n k} {U : Finset (Fin n)}

theorem loss (ht : 1 ≤ t) (hk : t ≤ k) (cap : Capacity A M H (G \ covered t Q) Q)
    (hu : U.card < t) (live : Live H U) (big : 3*D*(d k t+1) ≤ A) :
    3*D*(univ.filter fun x : Fin n => x ∉ U ∧ insert x U ∈
      (covered t Q).image Subtype.val).card ≤ n := by
  by_cases top : U.card = t-1
  · let e : Face n (t-1) := ⟨U,top⟩
    have cnt : (univ.filter fun x : Fin n => x ∉ U ∧ insert x U ∈
        (covered t Q).image Subtype.val).card ≤ degree (covered t Q) U := by
      let E := (covered t Q).filter fun f => U ⊆ f.val
      refine le_trans ?_ (card_image_le (s := E) (f := Subtype.val))
      apply card_le_card_of_injOn (fun x => insert x U)
      · intro x hx
        obtain ⟨f,hf,h⟩ := mem_image.mp (mem_filter.mp hx).2.2
        exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,h.symm ▸ subset_insert _ _⟩,h⟩
      intro x hx y _ h
      change insert x U = insert y U at h
      exact (mem_insert.mp (show x ∈ insert y U by rw [← h]; exact mem_insert_self _ _)).resolve_right
        (mem_filter.mp hx).2.1
    have b := cap U hu
    rw [weight,ite_eq_left live,top,show t-(t-1) = 1 by omega,pow_one,pow_one] at b
    have le : A*degree Q U ≤ n := (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans b
    have c := covered_degree_le (t := t) Q e (by omega)
    have eq : L k t (t-1) = d k t + 1 := by
      rw [L,show t-(t-1) = 1 by omega,Nat.choose_one_right]
      unfold d
      omega
    rw [eq] at c
    apply (Nat.mul_le_mul_left _ (cnt.trans c)).trans
    rw [Nat.mul_comm (degree Q _),← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ big).trans le
  have empty : (univ.filter fun x : Fin n => x ∉ U ∧ insert x U ∈
      (covered t Q).image Subtype.val) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨_,out,h⟩ := mem_filter.mp hx
    obtain ⟨e,_,a⟩ := mem_image.mp h
    have b := congrArg card a
    rw [e.property,card_insert_of_notMem out] at b
    omega
  rw [empty,card_empty,Nat.mul_zero]
  exact Nat.zero_le _

theorem density (ht : 1 ≤ t) (hk : t ≤ k) (host : Dense (3*D) G)
    (few : Few t m M) (small : 3*D*m ≤ n) (big : 3*D*(d k t+1) ≤ A)
    (inc : H ⊆ M) (pos : ∀ S ∈ M, S.Nonempty)
    (surv : ∀ e ∈ G \ covered t Q, Live H e.val)
    (cap : Capacity A M H (G \ covered t Q) Q) : Dense D (G \ covered t Q) := by
  obtain ⟨C,zero,down,rows,ext⟩ := host
  let R := (covered t Q).image Subtype.val
  let X := (C \ R).filter (Live H)
  have low (S : Finset (Fin n)) (h : S.card < t) : S ∉ R := by
    intro a
    obtain ⟨e,_,rfl⟩ := mem_image.mp a
    rw [e.property] at h
    exact Nat.lt_irrefl _ h
  have init : Live H ∅ := fun S hs a => (pos S (inc hs)).ne_empty (subset_empty.mp a)
  refine ⟨X,mem_filter.mpr ⟨mem_sdiff.mpr ⟨zero,low ∅ (by simpa)⟩,init⟩,?_,?_,?_⟩
  · intro U hu
    obtain ⟨z,l⟩ := mem_filter.mp hu
    obtain ⟨u,out⟩ := mem_sdiff.mp z
    refine ⟨(down U u).1,fun V hv => ?_⟩
    by_cases h : V = U
    · exact h.symm ▸ hu
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(down U u).2 _ hv,low V
      ((card_lt_card ⟨hv,fun a => h (Subset.antisymm hv a)⟩).trans_le (down U u).1)⟩,
        live_down l hv⟩
  · intro e
    have h : e.val ∈ R ↔ e ∈ covered t Q :=
      ⟨fun h => by
        obtain ⟨f,hf,a⟩ := mem_image.mp h
        exact (show f = e from Subtype.ext a) ▸ hf,fun h => mem_image_of_mem _ h⟩
    simp only [X,mem_filter,mem_sdiff,h,rows]
    exact ⟨fun a => ⟨a,surv _ (mem_sdiff.mpr ⟨(rows e).mpr a.1,a.2⟩)⟩,And.left⟩
  intro U hu top
  obtain ⟨z,l⟩ := mem_filter.mp hu
  let B := univ.filter fun x : Fin n => x ∈ U ∨ insert x U ∉ C
  let E := univ.filter fun x : Fin n => x ∉ U ∧ insert x U ∈ R
  have sub : (univ.filter fun x : Fin n => x ∈ U ∨ insert x U ∉ X) ⊆
      B ∪ closing M U ∪ E := by
    intro x hx
    by_cases b : x ∈ B
    · exact mem_union_left _ (mem_union_left _ b)
    have no : ¬(x ∈ U ∨ insert x U ∉ C) := fun h => b (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨out,p⟩ := not_or.mp no
    by_cases e : insert x U ∈ R
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,out,e⟩)
    have bad := (mem_filter.mp hx).2.resolve_left out
    have dead : ¬Live H (insert x U) := fun a =>
      bad (mem_filter.mpr ⟨mem_sdiff.mpr ⟨not_not.mp p,e⟩,a⟩)
    unfold Live at dead
    push Not at dead
    obtain ⟨S,hS,ok⟩ := dead
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,out,S,inc hS,ok,l S hS⟩))
  have a : 3*D*B.card ≤ n := ext U (mem_sdiff.mp z).1 top
  have b : 3*D*(closing M U).card ≤ n := (Nat.mul_le_mul_left _ (few U top)).trans small
  have c : 3*D*E.card ≤ n := loss ht hk cap top l big
  apply (Nat.mul_le_mul_left D (((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _))).trans
  rw [Nat.mul_add,Nat.mul_add]
  rw [Nat.mul_assoc] at a b c
  omega

end
end Designs.Link
