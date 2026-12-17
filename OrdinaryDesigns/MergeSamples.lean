module

public import OrdinaryDesigns.ArrivalBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Poisson
open Finset Real Filter Topology Draw
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} [DecidableEq β] {A B : Finset β} {i : β}
  {f g : Finset β → Prop} {x u p R : ℝ} {m : ℕ}

theorem insert_mean {γ : Type} [d : DecidableEq γ] {S : Finset γ} {x : γ} (hx : x ∉ S)
    (p : ℝ) (f : Finset γ → ℝ) :
    Coin.mean (insert x S) p f =
      (1-p)*Coin.mean S p f + p*Coin.mean S p (fun D => f (insert x D)) := by
  rw [show d = (fun a b => Classical.propDecidable (a=b)) from Subsingleton.elim _ _]
  exact Coin.insert_mean hx p f

theorem separate (h : Disjoint A B) (p : ℝ) (f : Finset β → Prop) :
    Coin.mean A p (fun U => pr B p (fun V => f (U ∪ V))) = pr (A ∪ B) p f := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [Coin.mean,atom]
  | @insert i A out ih =>
    obtain ⟨no,d⟩ := disjoint_insert_left.mp h
    rw [insert_mean out,insert_union,pr_insert (by simp [out,no]),ih d f]
    simp only [insert_union]
    congr 2
    exact ih d (place i f)

theorem restrict (hp : 0 ≤ p) (hp' : p ≤ 1) (d : Down f) (s : A ⊆ B) :
    pr B p f ≤ pr A p f := by
  have a := separate (show Disjoint (B \ A) A from sdiff_disjoint) p f
  rw [sdiff_union_of_subset s] at a
  rw [← a]
  apply le_trans _ (Coin.constant (B \ A) p (pr A p f)).le
  exact Coin.mono hp hp' fun U _ => pr_mono hp hp' fun V _ => d subset_union_right

omit [DecidableEq β] in
theorem exchange [Fintype α] [Nonempty α] (A : Finset β) (p : ℝ) (g : α → Finset β → Prop) :
    (𝔼 y, pr A p (g y)) = Coin.mean A p (fun U => Draw.chance fun y => g y U) := by
  simp only [← Coin.indicator,Coin.mean,Draw.chance,bit,expect_sum_comm,mul_expect]

theorem compose [Fintype α] [Nonempty α] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (d : Disjoint A B) (f : Finset β → Prop) (v : α → Finset β)
    (h : ∀ U, Draw.chance (fun y => f (U ∪ v y)) ≤ pr B p (fun V => f (U ∪ V)) + u) :
    (𝔼 y, pr A p (fun U => f (U ∪ v y))) ≤ pr (A ∪ B) p f + u := by
  rw [exchange]
  apply (Coin.mono hp hp' (g := fun U => pr B p (fun V => f (U ∪ V)) + u)
    (fun U _ => h U)).trans_eq
  rw [Coin.plus,Coin.constant,separate d]

theorem refresh {ι : Type} [Fintype ι] [DecidableEq ι] (V : ι → Type)
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (i : ι) (f : ((i : ι) → V i) → ℝ) :
    (𝔼 y, f y) = 𝔼 y, 𝔼 z, f (Function.update y i z) := by
  let e : (((j : ι) → V j) × V i) ≃ (((j : ι) → V j) × V i) :=
    { toFun := fun x => (Function.update x.1 i x.2,x.1 i)
      invFun := fun x => (Function.update x.1 i x.2,x.1 i)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  have a := Fintype.expect_equiv e
    (fun z => f (Function.update z.1 i z.2)) (fun z => f z.1) (fun _ => rfl)
  rw [← univ_product_univ,expect_product,expect_product] at a
  simpa only [Fintype.expect_const] using a.symm

end
end Designs.Poisson
