module

public import OrdinaryDesigns.FlagLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

variable {n k t d l q : ℕ} {x : Word n k t d} {S : Family n t} {V : Family n k}

def marked (S : Family n t) (l : ℕ) (x : Word n k t d) :=
  univ.filter fun j => j.val < l ∧ row (x j) ∈ S

def gained (V : Family n k) (l : ℕ) (x : Word n k t d) := V ∩ H (history x) l

/-- A single score works for several exceptional marks, for distinct
allowed blocks at one row, and for their joint lower tail. -/
def score (S : Family n t) (V : Family n k) (l : ℕ) (x : Word n k t d) :=
  (marked S l x).card + (gained V l x).card

theorem marked_union (S : Family n t) (l : ℕ) (x : Word n k t d) :
    marked S l x = S.biUnion (marks l x) := by
  ext j
  simp [marked,marks,and_left_comm]

theorem marked_single (e : Face n t) (l : ℕ) (x : Word n k t d) :
    marked {e} l x = marks l x e := by simp [marked_union]

theorem marks_low {h m C : ℕ} (small : S ⊆ exceptional l h m C x) :
    (marked S l x).card ≤ S.card * quota h m C := by
  rw [marked_union]
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => quota h m C)
    fun e he => (mem_filter.mp (small he)).2.le).trans_eq ?_)
  rw [sum_const,Nat.nsmul_eq_mul]

theorem gained_star (F : Family n k) (e : Face n t) (l : ℕ) (x : Word n k t d) :
    (gained (star (allowed F) e) l x).card = degree (through F (history x) l) e.val := by
  apply congrArg Finset.card
  ext T
  simp [gained,star,allowed,through,and_comm,and_assoc]

theorem update_marked (S : Family n t) (x : Word n k t d) (j : Fin d) (u : Flag n k t) :
    (marked S (j.val+1) (Function.update x j u)).card =
    (marked S j.val x).card + if row u ∈ S then 1 else 0 := by
  have eq : marked S (j.val+1) (Function.update x j u) =
      if row u ∈ S then insert j (marked S j.val x) else marked S j.val x := by
    ext i
    by_cases ij : i = j
    · subst i; split <;> simp_all [marked]
    split <;> simp [marked,ij,Function.update_of_ne,le_iff_lt_or_eq,Fin.val_inj]
  rw [eq]
  split
  · exact card_insert_of_notMem (by simp [marked])
  rfl

theorem update_blocks (x : Word n k t d) (j : Fin d) (u : Flag n k t) :
    H (history (Function.update x j u)) (j.val+1) = insert (block u) (H (history x) j.val) := by
  ext T
  rw [mem_history,mem_insert,mem_history]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases ij : i = j
    · left; simp [ij]
    have lt : i.val < j.val := lt_of_le_of_ne (Nat.le_of_lt_succ hi) fun e => ij (Fin.ext e)
    exact Or.inr ⟨i,lt,by rw [Function.update_of_ne ij]⟩
  rintro (rfl|⟨i,hi,rfl⟩)
  · exact ⟨j,Nat.lt_succ_self _,by simp⟩
  exact ⟨i,hi.trans (Nat.lt_succ_self _),by rw [Function.update_of_ne (Fin.ne_of_val_ne hi.ne)]⟩

theorem update_gained (V : Family n k) (x : Word n k t d) (j : Fin d) (u : Flag n k t) :
    (gained V (j.val+1) (Function.update x j u)).card = (gained V j.val x).card +
      if block u ∈ V \ H (history x) j.val then 1 else 0 := by
  rw [gained,update_blocks]
  split
  · rename_i h
    obtain ⟨ok,no⟩ := mem_sdiff.mp h
    rw [show V ∩ insert (block u) (H (history x) j.val) = insert (block u) (gained V j.val x) by
      ext T; by_cases eq : T = block u <;> simp [eq,ok,gained]]
    exact card_insert_of_notMem (fun h => no (mem_inter.mp h).2)
  rename_i h
  have eq : V ∩ insert (block u) (H (history x) j.val) = gained V j.val x := by
    ext T
    by_cases e : T = block u
    · subst T
      simp [gained]
      exact fun ht => Classical.byContradiction fun hn => h (mem_sdiff.mpr ⟨ht,hn⟩)
    simp [gained,e]
  rw [eq,add_zero]

theorem score_update (S : Family n t) (V : Family n k)
    (x : Word n k t d) (j : Fin d) (u : Flag n k t) :
    score S V j.val x ≤ score S V (j.val+1) (Function.update x j u) ∧
    (row u ∈ S ∨ block u ∈ V \ H (history x) j.val →
      score S V j.val x < score S V (j.val+1) (Function.update x j u)) := by
  simp only [score,update_marked,update_gained]
  split <;> split <;> simp_all
  omega

end
end Designs.Draw
