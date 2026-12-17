module

public import OrdinaryDesigns.AdmissibleFaces
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section

variable {n k t j D A : ℕ} {G : Family n t} {F : Family n k}

variable {X : Finset (Finset (Fin n))} {V S : Finset (Fin n)}


def lossCost (k t : ℕ) := 2^(k+t)*k

def goodSets (A t j : ℕ) (X : Finset (Finset (Fin n))) (F : Family n k) : Family n j :=
  univ.filter fun Y => good A t X F Y.val

theorem Host.bad_points (host : Host A t X F) (ok : good A t X F V) (size : V.card ≤ k+t) :
    A * (univ.filter fun x => x ∉ V ∧ ¬good A t X F (insert x V)).card ≤ lossCost k t * n := by
  have inc : (univ.filter fun x => x ∉ V ∧ ¬good A t X F (insert x V)) ⊆
      V.powerset.biUnion (Balance.losses A t X F) := by
    intro x hx
    obtain ⟨_,out,bad⟩ := mem_filter.mp hx
    unfold good at bad
    push Not at bad
    obtain ⟨S,sub,fail⟩ := bad
    have mem : x ∈ S := by
      by_contra no
      exact fail (ok S (fun a ha =>
        (mem_insert.mp (sub ha)).resolve_left (fun he => no (he ▸ ha))))
    have old : S.erase x ⊆ V := fun a ha =>
      (mem_insert.mp (sub (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
    exact mem_biUnion.mpr ⟨S.erase x,mem_powerset.mpr old,
      mem_filter.mpr ⟨mem_univ _,notMem_erase _ _,by rwa [insert_erase mem]⟩⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card inc).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum (fun S hs => host.losses (ok S (mem_powerset.mp hs)))).trans
  rw [sum_const,Nat.nsmul_eq_mul,card_powerset,lossCost,Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) size)

theorem Host.successors (host : Host A t X F) (hj : j < k+t)
    (V : Face n j) (ok : good A t X F V.val) :
    A*(n-j) ≤ A*degree (goodSets A t (j+1) X F) V.val + 2*lossCost k t*(n-j) := by
  let bad := univ.filter fun x => x ∉ V.val ∧ ¬good A t X F (insert x V.val)
  let U := univ \ V.val
  have le : (U \ bad).card ≤ degree (goodSets A t (j+1) X F) V.val := by
    have size (x : Fin n) (h : x ∈ U \ bad) : (insert x V.val).card = j+1 := by
      rw [card_insert_of_notMem (mem_sdiff.mp (mem_sdiff.mp h).1).2,V.property]
    let f (x : ↥(U \ bad)) : Face n (j+1) := ⟨_,size x x.property⟩
    rw [← Fintype.card_coe,← card_univ]
    apply card_le_card_of_injOn f
    · intro x _
      have hx := mem_sdiff.mp x.property
      have goodX : good A t X F (insert x.val V.val) := Classical.byContradiction fun no =>
        hx.2 (mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hx.1).2,no⟩)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,goodX⟩,subset_insert _ _⟩
    intro x _ y _ eq
    have h : insert x.val V.val = insert y.val V.val := congrArg Subtype.val eq
    apply Subtype.ext
    exact (mem_insert.mp (show x.val ∈ insert y.val V.val from h ▸ mem_insert_self _ _)).resolve_right
      (mem_sdiff.mp (mem_sdiff.mp x.property).1).2
  have cnt : n - j ≤ degree (goodSets A t (j+1) X F) V.val + bad.card := by
    have a : U.card = n-j := by
      rw [show U = univ \ V.val from rfl,card_sdiff_of_subset (subset_univ _),card_univ,
        Fintype.card_fin,V.property]
    have b := (le_card_sdiff bad U).trans le
    omega
  apply (Nat.mul_le_mul_left A cnt).trans
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  have bd := host.bad_points ok (V.property.le.trans hj.le)
  apply bd.trans
  rw [Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by have := host.size; omega)

end
end Designs.Balance
