module

public import OrdinaryDesigns.Overwrite
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

variable {n k t h d l C m : ℕ} {a : Schedule h}

def numbering (t : ℕ) (T : Face n k) :
    {e : Face n t // e.val ⊆ T.val} ≃ Fin (b k t) := by
  apply Fintype.equivFinOfCardEq
  rw [Fintype.card_subtype]
  let z : Face n 0 := ⟨∅,rfl⟩
  simpa [z, b, T.property] using interval_card (t := t) z T.val (Nat.zero_le _) (empty_subset _)

/-- A uniform label on the rows of a block. This bijection is applied
independently at each draw and does not inspect future blocks. -/
def flagEquiv (n k t : ℕ) : (Face n k × Fin (b k t)) ≃ Flag n k t where
  toFun z := ⟨(((numbering t z.1).symm z.2).val,z.1),((numbering t z.1).symm z.2).property⟩
  invFun z := (block z,numbering t (block z) ⟨row z,flag_inc z⟩)
  left_inv := by rintro ⟨T,r⟩; simp [row,block]; exact (numbering t T).apply_symm_apply r
  right_inv := by rintro ⟨⟨e,T⟩,p⟩; simp [row,block]; exact congrArg Subtype.val ((numbering t T).symm_apply_apply ⟨e,p⟩)

set_option synthInstance.maxSize 512

abbrev Raw (n k t d m : ℕ) (a : Schedule h) := Word n k t d × Pair n k t m a
abbrev Label (n k t d m : ℕ) (a : Schedule h) :=
  (Fin d → Fin (b k t)) × Pair n k t m a
abbrev Count (n k t d m : ℕ) (a : Schedule h) := Fintype.card (Label n k t d m a)
abbrev Input (n k t d m : ℕ) (a : Schedule h) := Sample (Count n k t d m a) n k

def encode (z : Raw n k t d m a) : Input n k t d m a :=
  (Fintype.equivFin (Label n k t d m a)
    (fun j => ((flagEquiv n k t).symm (z.1 j)).2,z.2),history z.1)

def decode (T : Face n k) (z : Input n k t d m a) : Raw n k t d m a :=
  let v := (Fintype.equivFin (Label n k t d m a)).symm z.1
  (fun j => flagEquiv n k t ((z.2[j.val]?).getD T,v.1 j),v.2)

theorem encode_mem (z : Raw n k t d m a) : encode z ∈ tapes (Count n k t d m a) n k d :=
  mem_product.mpr ⟨mem_univ _,mem_words.mpr (List.length_ofFn)⟩

theorem decode_encode (T : Face n k) (z : Raw n k t d m a) : decode T (encode z) = z := by
  simp only [decode,encode,Equiv.symm_apply_apply]
  refine Prod.ext (funext fun j => ?_) rfl
  simp only [history,List.getElem?_ofFn,dite_eq_left j.isLt,Option.getD_some]
  exact (flagEquiv n k t).apply_symm_apply (z.1 j)

theorem encode_decode (T : Face n k) {z : Input n k t d m a}
    (hz : z ∈ tapes (Count n k t d m a) n k d) : encode (decode T z) = z := by
  have len := mem_words.mp (mem_product.mp hz).2
  apply Prod.ext
  · simp [encode,decode]
  change history (decode T z).1 = z.2
  apply List.ext_getElem (by simp [history,len])
  intro i hi hi'
  simp only [history,List.getElem_ofFn]
  change (z.2[i]?).getD T = _
  rw [List.getElem?_eq_getElem hi']
  rfl

theorem decode_history (T : Face n k) {z : Input n k t d m a}
    (hz : z ∈ tapes (Count n k t d m a) n k d) : history (decode T z).1 = z.2 :=
  congrArg Prod.snd (encode_decode T hz)

theorem decode_before (T : Face n k) (z : Input n k t d m a)
    {y : History n k} {s : ℕ} (eq : y.take s = z.2.take s) :
    (decode (a := a) (t := t) (d := d) (m := m) T (z.1,y)).2 = (decode T z).2 ∧
    ∀ j : Fin d, j.val < s →
      (decode (a := a) (t := t) (d := d) (m := m) T (z.1,y)).1 j = (decode T z).1 j := by
  refine ⟨rfl,fun j hj => ?_⟩
  have e : y[j.val]? = z.2[j.val]? := by
    rw [← List.getElem?_take_of_lt hj,eq,List.getElem?_take_of_lt hj]
  simp only [decode,e]

theorem tape_count (T : Face n k) (p : Word n k t d → Prop) (a : Schedule h) (m : ℕ) :
    ((tapes (Count n k t d m a) n k d).filter
      (fun z => p (decode (a := a) (m := m) T z).1)).card =
    (univ.filter p).card * Fintype.card (Pair n k t m a) := by
  rw [← card_univ,← card_product]
  apply card_bij' (fun z _ => decode T z) (fun z _ => encode z)
  · exact fun z hz => mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩,mem_univ _⟩
  · intro z hz
    refine mem_filter.mpr ⟨encode_mem z,?_⟩
    rw [decode_encode]
    exact (mem_filter.mp (mem_product.mp hz).1).2
  · exact fun _ hz => encode_decode T (mem_filter.mp hz).1
  · exact fun z _ => decode_encode T z

end
end Designs.Draw
