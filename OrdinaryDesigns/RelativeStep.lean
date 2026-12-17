module

public import OrdinaryDesigns.SignedLink
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section

variable {n t k j r : ℕ} {X U : Finset (Fin n)}
  {v : Face n t → ℤ} {z : Face n k → ℤ} {x : Fin n}

def reduce (U : Finset (Fin n)) (x : Fin n) (j : ℕ) := j - if x ∈ U then 1 else 0

theorem inter_limit (u : Finset (Fin n)) (no : x ∉ u) :
    ((insert x u) ∩ U).card < j ↔ (u ∩ U).card < reduce U x j := by
  unfold reduce
  by_cases h : x ∈ U
  · have eq : insert x u ∩ U = insert x (u ∩ U) := by ext; simp [h]
    rw [eq,card_insert_of_notMem (fun a => no (mem_inter.mp a).1),ite_eq_left h]
    omega
  have eq : insert x u ∩ U = u ∩ U := by ext; simp; grind
  rw [eq,ite_eq_right h,Nat.sub_zero]

theorem On.link {v : Face n (t+1) → ℤ} (a : On X U j v) (x : Fin n) :
    On (X.erase x) U (reduce U x j) (Signed.link x v) := by
  intro e ne
  unfold Signed.link at ne
  split at ne
  · rename_i no
    obtain ⟨s,b⟩ := a _ ne
    exact ⟨subset_erase.mpr ⟨subset_insert x e.val |>.trans s,no⟩,(inter_limit _ no).mp b⟩
  contradiction

theorem On.lift (hx : x ∈ X) (a : On (X.erase x) U (reduce U x j) z) :
    On X U j (Signed.lift x z) := by
  intro e ne
  unfold Signed.lift at ne
  split at ne
  · rename_i hit
    obtain ⟨s,b⟩ := a _ ne
    have eq : insert x (remove e hit).val = e.val := insert_erase hit
    rw [← eq]
    exact ⟨insert_subset hx (s.trans (erase_subset _ _)),
      (inter_limit _ (notMem_erase _ _)).mpr b⟩
  contradiction

theorem eliminate {v : Face n (t+1) → ℤ} (hx : x ∈ X) (a : On X U j v)
    (z' : On (X.erase x) U (reduce U x j) z) (eq : shadow t z = link x v) :
    On (X.erase x) U j (v - shadow (t+1) (lift x z)) := by
  intro e ne
  obtain ⟨s,b⟩ := (a.sub ((z'.lift hx).shadow _)) _ ne
  refine ⟨subset_erase.mpr ⟨s,?_⟩,b⟩
  intro hit
  have no : x ∉ (remove e hit).val := notMem_erase _ _
  apply ne
  rw [Pi.sub_apply,shadow_lift z' e hit,eq,link,dite_eq_left no,insert_remove,sub_self]

theorem zero_case {v : Face n 0 → ℤ} (a : On X U j v) (size : k ≤ (X \ U).card) :
    ∃ z : Face n k → ℤ, On X U j z ∧ shadow 0 z = v := by
  obtain ⟨V,sub,b⟩ := exists_subset_card_eq size
  let B : Face n k := ⟨V,b⟩
  let e : Face n 0 := ⟨∅,card_empty⟩
  refine ⟨fun T => if T = B then v e else 0,?_,?_⟩
  · intro T ne
    dsimp only at ne
    split at ne
    · rename_i eq
      subst T
      have dj : Disjoint V U := sdiff_disjoint.mono_left sub
      have p := (a e ne).2
      exact ⟨sub.trans sdiff_subset,by
        change (V ∩ U).card < j
        rw [disjoint_iff_inter_eq_empty.mp dj,card_empty]
        omega⟩
    contradiction
  funext f
  have eq : f = e := Subtype.ext (card_eq_zero.mp f.property)
  subst f
  simp [shadow,moment,e]

theorem removable (size : k ≤ (X \ U).card) (lt : k < X.card) :
    ∃ x ∈ X, k ≤ (X.erase x \ U).card := by
  obtain ⟨W,s,c⟩ := exists_subset_card_eq size
  have out : ¬X ⊆ W := fun h => lt.not_ge ((card_le_card h).trans_eq c)
  obtain ⟨x,h,a⟩ := not_subset.mp out
  refine ⟨x,h,c.ge.trans (card_le_card ?_)⟩
  intro i hi
  obtain ⟨b,d⟩ := mem_sdiff.mp (s hi)
  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun eq => a (eq ▸ hi),b⟩,d⟩

end
end Designs.Signed
