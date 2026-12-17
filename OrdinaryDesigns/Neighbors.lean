module

public import OrdinaryDesigns.Roots
public import OrdinaryDesigns.Incidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

variable {n k t h C : ℕ} {e f r : Face n t} {E : Family n t}
    {G X : Family n k} {R : Face n t → Family n k}

def star (X : Family n k) (e : Face n t) := X.filter fun T => e.val ⊆ T.val

def joint (G : Family n k) (e r : Face n t) := (star G e).filter fun T => r.val ⊆ T.val

def Codegrees (C t : ℕ) (X : Family n k) :=
  ∀ e r : Face n t, e ≠ r → (joint X e r).card ≤ C

/-- Two blocks give a walk of length at most two, including a one-block walk. -/
def near (X : Family n k) (e f : Face n t) :=
  ∃ T ∈ star X e, ∃ U ∈ star X f, ∃ r : Face n t, r.val ⊆ T.val ∧ r.val ⊆ U.val

theorem near_symm (p : near X e f) : near X f e := by
  obtain ⟨T,ht,U,hu,r,r1,r2⟩ := p
  exact ⟨U,hu,T,ht,r,r2,r1⟩

theorem near_one {T : Face n k} (ht : T ∈ X) (et : e.val ⊆ T.val) (ft : f.val ⊆ T.val) :
    near X e f :=
  ⟨T,mem_filter.mpr ⟨ht,et⟩,T,mem_filter.mpr ⟨ht,ft⟩,e,et,et⟩

def neighbors (E : Family n t) (X : Family n k) (e : Face n t) :=
  E.filter fun f => f ≠ e ∧ near X e f

def LocalBound (C : ℕ) (E : Family n t) (X : Family n k) :=
  ∀ e, (neighbors E X e).card ≤ C

def threshold (k t h C : ℕ) := C * ((h * b k t + 1) * C) + h

theorem rows_bound (G : Family n k) : (covered t G).card ≤ G.card * b k t := by
  let z : Face n 0 := ⟨∅,rfl⟩
  simpa [z,degree,L,b] using covered_degree_le (t := t) G z (Nat.zero_le _)

def costAt (G : Family n k) (e f : Face n t) (R : Face n t → Family n k) :=
  ((insert f (covered t (R f))).erase e).biUnion (joint G e)

theorem cost_card (sub : G ⊆ X) (co : Codegrees C t X) (sz : (R f).card ≤ h) :
    (costAt G e f R).card ≤ (h * b k t + 1) * C := by
  let A := (insert f (covered t (R f))).erase e
  have count : A.card ≤ h * b k t + 1 := by
    apply (card_le_card (erase_subset _ _)).trans
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add ((rows_bound (R f)).trans (Nat.mul_le_mul_right _ sz)) le_rfl
  have bd (r : Face n t) (hr : r ∈ A) : (joint G e r).card ≤ C :=
    (card_le_card (filter_subset_filter _ (filter_subset_filter _ sub))).trans
      (co e r (mem_erase.mp hr).1.symm)
  exact card_biUnion_le.trans ((sum_le_sum bd).trans (by
    rw [sum_const,Nat.nsmul_eq_mul]; exact Nat.mul_le_mul_right _ count))

def loss (G X : Family n k) (E : Family n t) (e : Face n t) (R : Face n t → Family n k) :=
  (neighbors E X e).biUnion fun f => costAt G e f R

theorem supply (sub : G ⊆ X) (co : Codegrees C t X) (nb : LocalBound C E X)
    (sz : ∀ f, (R f).card ≤ h) (large : threshold k t h C ≤ degree G e.val) :
    ∃ A ⊆ star G e \ loss G X E e R, A.card = h := by
  have bd (f : Face n t) (_ : f ∈ neighbors E X e) :
      (costAt G e f R).card ≤ (h * b k t + 1) * C := cost_card sub co (sz f)
  have small : (loss G X E e R).card ≤ C * ((h * b k t + 1) * C) :=
    card_biUnion_le.trans ((sum_le_sum bd).trans (by
      rw [sum_const,Nat.nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (nb e)))
  apply exists_subset_card_eq
  have le := card_le_card (show star G e ⊆ loss G X E e R ∪ (star G e \ loss G X E e R)
    from fun _ hT => mem_union.mpr ((em _).imp_right fun he => mem_sdiff.mpr ⟨hT,he⟩))
  have bnd := (show C * ((h * b k t + 1) * C) + h ≤ (star G e).card from large).trans
    (le.trans (card_union_le _ _))
  omega

theorem loss_mem {T : Face n k} (ht : T ∈ star G e) (ne : f ≠ e) (hf : f ∈ E)
    (path : near X e f) (nr : r ≠ e) (rT : r.val ⊆ T.val)
    (hr : r ∈ insert f (covered t (R f))) : T ∈ loss G X E e R :=
  mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨hf,ne,path⟩,mem_biUnion.mpr
    ⟨r,mem_erase.mpr ⟨nr,hr⟩,mem_filter.mpr ⟨ht,rT⟩⟩⟩

end
end Designs.Draw
