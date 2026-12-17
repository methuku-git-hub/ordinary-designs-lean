module

public import OrdinaryDesigns.Marks
import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

variable {n k t h d l C m : ℕ} {a : Schedule h} {x y : Word n k t d}
    {e f : Face n t} {E : Family n t} {i i' : Stage a} {r r' : Fin m} {j : Fin d}

abbrev Locations (n t d : ℕ) := Face n t → Finset (Fin d)
abbrev Index (n t m : ℕ) (a : Schedule h) := Face n t × Stage a × Fin m

/-- A fixed injection, chosen using just the list of available positions. -/
def designates (a : Schedule h) (A : Finset (Fin d))
    (i : Stage a) (r : Fin m) (j : Fin d) : Prop :=
  if p : Nonempty ((Stage a × Fin m) ↪ ↥A) then (Classical.choice p (i,r)).val = j else False

theorem designates_mem {A : Finset (Fin d)} (p : designates a A i r j) : j ∈ A := by
  unfold designates at p
  split at p
  · subst j; exact Subtype.property _
  contradiction

theorem designates_unique {A : Finset (Fin d)} (p : designates a A i r j)
    (q : designates a A i' r' j) : (i,r) = (i',r') := by
  unfold designates at p q
  split at p
  · rename_i s
    rw [dite_eq_left s] at q
    exact (Classical.choice s).injective (Subtype.ext (p.trans q.symm))
  contradiction

theorem designates_total {A : Finset (Fin d)} (size : h*m ≤ A.card)
    (i : Stage a) (r : Fin m) : ∃ j, designates a A i r j := by
  have yes : Nonempty ((Stage a × Fin m) ↪ ↥A) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_fin m,Fintype.card_coe]
    exact (Nat.mul_le_mul_right m (show Fintype.card (Stage a) ≤ h by
      rw [Fintype.card_fin]; exact Nat.le_of_lt_succ a.val.1.isLt)).trans size
  unfold designates
  simp only [dite_eq_left yes]
  exact ⟨_,rfl⟩

def Slot (E : Family n t) (A : Locations n t d) (a : Schedule h) (m : ℕ)
    (u : Index n t m a) (j : Fin d) : Prop :=
  u.1 ∉ E ∧ designates a (A u.1) u.2.1 u.2.2 j

variable {u v : Index n t m a} {A : Locations n t d}

theorem Slot.info (p : Slot E (free l E x) a m u j) :
    j.val < l ∧ row (x j) = u.1 ∧ hidden E (block (x j)) := by
  obtain ⟨h,hid⟩ := mem_filter.mp (designates_mem p.2)
  exact ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2,hid⟩

theorem Slot.unique (p : Slot E (free l E x) a m u j) (q : Slot E (free l E x) a m v j) :
    u = v := by
  obtain ⟨e,i,r⟩ := u
  obtain ⟨f,i',r'⟩ := v
  have eq : e = f := p.info.2.1.symm.trans q.info.2.1
  subst f
  exact Prod.ext rfl (designates_unique p.2 q.2)

def letter (Y : Batch n k t m a) (u : Index n t m a) : Flag n k t :=
  ⟨(u.1,(Y u.2.1 u.1 u.2.2).val),(Y u.2.1 u.1 u.2.2).property⟩

def patch (E : Family n t) (A : Locations n t d) (x : Word n k t d)
    (Y : Batch n k t m a) : Word n k t d :=
  fun j => if p : ∃ u, Slot E A a m u j then letter Y p.choose else x j

theorem patch_at (Y : Batch n k t m a) (p : Slot E (free l E x) a m u j) :
    patch E (free l E x) x Y j = letter Y u := by
  have ex : ∃ v, Slot E (free l E x) a m v j := ⟨_,p⟩
  rw [patch,dite_eq_left ex,ex.choose_spec.unique p]

/-- Extraction only tests equalities of flags. At exceptional rows
we use the auxiliary array instead. -/
def extract (E : Family n t) (A : Locations n t d) (x : Word n k t d)
    (Y : Batch n k t m a) : Batch n k t m a :=
  fun i e r => if p : ∃ j, Slot E A a m (e,i,r) j ∧ row (x j) = e
    then ⟨block (x p.choose),(congrArg Subtype.val p.choose_spec.2).ge.trans (flag_inc _)⟩ else Y i e r

theorem extract_at (Y : Batch n k t m a) (p : Slot E (free l E x) a m (e,i,r) j) :
    (extract E (free l E x) x Y i e r).val = block (x j) := by
  have ex : ∃ j, Slot E (free l E x) a m (e,i,r) j ∧ row (x j) = e := ⟨j,p,p.info.2.1⟩
  have uniq {o : Fin d} (q : Slot E (free l E x) a m (e,i,r) o) : o = j := by
    have g := p.2
    have f := q.2
    unfold designates at f g
    split at f
    · rename_i s
      rw [dite_eq_left s] at g
      exact f.symm.trans g
    contradiction
  rw [extract,dite_eq_left ex]
  exact congrArg (fun j => block (x j)) (uniq ex.choose_spec.1)

theorem extract_fresh (Y : Batch n k t m a) (he : e ∈ E) :
    extract E A x Y i e r = Y i e r := by
  rw [extract,dite_eq_right]
  rintro ⟨_,⟨ne,_⟩,_⟩
  exact ne he

theorem extract_early (Y : Batch n k t m a) (room : Room h l m E x)
    (F : Family n k) (i : Stage a) (e : Face n t) (r : Fin m) (he : e ∉ E)
    (ok : (extract E (free l E x) x Y i e r).val ∉ F) :
    (extract E (free l E x) x Y i e r).val ∈ through F (history x) l := by
  obtain ⟨j,hj⟩ := designates_total (room e he) i r
  have p : Slot E (free l E x) a m (e,i,r) j := ⟨he,hj⟩
  exact mem_sdiff.mpr ⟨mem_history.mpr ⟨j,p.info.1,(extract_at Y p).symm⟩,ok⟩

theorem extract_reserved (Y : Batch n k t m a) (room : Room h l m E x) :
    reserved E (extract E (free l E x) x Y) := by
  intro i e r
  by_cases he : e ∈ E
  · exact Or.inl he
  obtain ⟨j,hj⟩ := designates_total (room e he) i r
  have p : Slot E (free l E x) a m (e,i,r) j := ⟨he,hj⟩
  right
  rw [extract_at Y p]
  exact p.info.2.2

end
end Designs.Draw
