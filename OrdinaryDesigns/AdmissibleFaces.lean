module

public import OrdinaryDesigns.Capacity
public import OrdinaryDesigns.LocalCorrection
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section

variable {n k t j D A : ℕ} {G : Family n t} {F : Family n k}

variable {X : Finset (Finset (Fin n))} {V S : Finset (Fin n)}


structure Host (A t : ℕ) (X : Finset (Finset (Fin n))) (F : Family n k) : Prop where
  high : t < k
  pos : 2 ≤ A
  size : 2*(k+t) ≤ n
  down : ∀ V ∈ X, ∀ S ⊆ V, S ∈ X
  dense : ∀ S ∈ X, S.card < t →
    A * (univ.filter fun x : Fin n => x ∈ S ∨ insert x S ∉ X).card ≤ n
  sparse : A^(k-t+1) * delta t F ≤ B n k t

def permitted (A t : ℕ) (X : Finset (Finset (Fin n))) (F : Family n k)
    (S : Finset (Fin n)) :=
  (S.card ≤ t → S ∈ X) ∧
    (t ≤ S.card → S.card ≤ k → A^(k-S.card+1)*degree F S ≤ n^(k-S.card))

def good (A t : ℕ) (X : Finset (Finset (Fin n))) (F : Family n k)
    (V : Finset (Fin n)) := ∀ S ⊆ V, permitted A t X F S

theorem Host.at_row (host : Host A t X F) (e : Face n t) :
    A^(k-t+1)*degree F e.val ≤ n^(k-t) := by
  apply (Nat.mul_le_mul_left _ (degree_le_delta _ e)).trans
  apply host.sparse.trans
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

theorem Host.start (host : Host A t X F) (e : Face n t) (he : e.val ∈ X) :
    good A t X F e.val := by
  intro S sub
  refine ⟨fun _ => host.down e.val he S sub,?_⟩
  intro large _
  have size := le_antisymm ((card_le_card sub).trans_eq e.property) large
  rw [size]
  exact host.at_row ⟨S,size⟩

theorem Host.legal (host : Host A t X F) (hv : good A t X F V) (B : Face n k)
    (sub : B.val ⊆ V) : B ∉ F := by
  have bound := (hv B.val sub).2 (host.high.le.trans_eq B.property.symm) B.property.le
  rw [B.property,Nat.sub_self,pow_one,pow_zero] at bound
  intro h
  have p : 0 < degree F B.val := card_pos.mpr ⟨B,mem_filter.mpr ⟨h,Subset.refl _⟩⟩
  have := (Nat.le_mul_of_pos_right A p).trans bound
  exact (by have := host.pos; omega)

def losses (A t : ℕ) (X : Finset (Finset (Fin n))) (F : Family n k)
    (S : Finset (Fin n)) :=
  univ.filter fun x => x ∉ S ∧ ¬permitted A t X F (insert x S)

theorem Host.losses (host : Host A t X F) (ok : permitted A t X F S) :
    A * (Balance.losses A t X F S).card ≤ k*n := by
  have hk := host.high
  let U := Balance.losses A t X F S
  have miss (x) (h : x ∈ U) := (mem_filter.mp h).2
  by_cases small : S.card < t
  · apply le_trans _ (Nat.le_mul_of_pos_left n (by omega : 0 < k))
    apply le_trans _ (host.dense S (ok.1 small.le) small)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨out,no⟩ := miss x hx
    refine mem_filter.mpr ⟨mem_univ _,Or.inr ?_⟩
    intro present
    apply no
    refine ⟨fun _ => present,?_⟩
    intro big _
    have eq : (insert x S).card = t := by rw [card_insert_of_notMem out] at big ⊢; omega
    rw [eq]
    exact host.at_row ⟨_,eq⟩
  by_cases large : k ≤ S.card
  · have emp : U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨out,no⟩ := miss x hx
      apply no
      unfold permitted
      rw [card_insert_of_notMem out]
      exact ⟨fun _ => by omega,fun _ _ => by omega⟩
    rw [show Balance.losses A t X F S = U from rfl,emp,card_empty,mul_zero]
    exact Nat.zero_le _
  let j := k-S.card-1
  have size : k-S.card = j+1 := by unfold j; omega
  have each (x) (hx : x ∈ U) : n^j ≤ A^(j+1)*degree F (insert x S) := by
    obtain ⟨out,no⟩ := miss x hx
    apply le_of_not_ge
    intro le
    apply no
    unfold permitted
    rw [card_insert_of_notMem out,show k-(S.card+1)=j by unfold j; omega]
    exact ⟨fun _ => by omega,fun _ _ => le⟩
  have cnt := sum_le_sum each
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at cnt
  have upper : ∑ x ∈ U, degree F (insert x S) ≤ k * degree F S :=
    (sum_le_univ_sum_of_nonneg fun x => Nat.zero_le _).trans_eq (Request.degree_sum F S)
  have cap := ok.2 (le_of_not_gt small) (le_of_not_ge large)
  rw [size,pow_succ n] at cap
  have pn : 0 < n := by have := host.size; omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := j) pn)
  rw [Nat.mul_assoc A]
  apply (Nat.mul_le_mul_left A (cnt.trans (Nat.mul_le_mul_left _ upper))).trans
  rw [show A*(A^(j+1)*(k*degree F S)) = k*(A^(j+1+1)*degree F S) by rw [pow_succ A (j+1)]; ring]
  exact (Nat.mul_le_mul_left k cap).trans_eq (by ring)

end
end Designs.Balance
