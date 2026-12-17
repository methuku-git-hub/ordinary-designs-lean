module

public import OrdinaryDesigns.DetectionParts
public import OrdinaryDesigns.JointAvoid
public import OrdinaryDesigns.WitnessTail
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

variable {K H : Family n k} {X : Finset (Tag n t k M)} {γ p η : ℝ}

open Lopsided

def around (K : Family n k) (A : Family n t) :=
  K.filter fun T => ¬Disjoint A (covered t {T})

theorem around_size (K : Family n k) (A : Family n t) :
    (around K A).card ≤ A.card * delta t K := by
  have sub : around K A ⊆ A.biUnion (Draw.star K) := by
    intro T h
    obtain ⟨m,o⟩ := mem_filter.mp h
    obtain ⟨e,i,j⟩ := not_disjoint_iff.mp o
    obtain ⟨x,mx,b⟩ := Thin.cover_mem.mp j
    rw [mem_singleton.mp mx] at b
    exact mem_biUnion.mpr ⟨e,i,mem_filter.mpr ⟨m,b⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  exact (sum_le_sum (s := A) (fun e _ => show (Draw.star K e).card ≤ delta t K from
    degree_le_delta K e)).trans_eq (by rw [sum_const,Nat.nsmul_eq_mul])

omit [NeZero M] in
theorem test_size (K : Family n k) (f : Word n t M) :
    (detects K f).card ≤ wt f * delta t K := by
  apply le_trans _ (around_size K (supp f))
  exact card_le_card fun T h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,fun d => (mem_filter.mp h).2 (zero_pair d)⟩

def collisions (t : ℕ) (K : Family n k) :=
  (K.powersetCard 2).filter fun E => ¬IsPacking t E

def chooseBoth (E Q : Family n k) := E ⊆ Q

theorem avoid_pairs (q : Q ⊆ K) (h : Local.avoid chooseBoth (collisions t K) Q) :
    IsPacking t Q := by
  apply Finset.sup_le
  intro e _
  apply card_le_one.mpr
  intro T m W j
  obtain ⟨tm,s⟩ := mem_filter.mp m
  obtain ⟨wm,r⟩ := mem_filter.mp j
  by_contra ne
  have bad : ¬IsPacking t ({T,W} : Family n k) := by
    intro pack
    exact ne (card_le_one.mp ((degree_le_delta {T,W} e).trans pack) T
      (mem_filter.mpr ⟨by simp,s⟩) W (mem_filter.mpr ⟨by simp,r⟩))
  have sm : ({T,W} : Family n k) ⊆ Q := insert_subset tm (singleton_subset_iff.mpr wm)
  exact h _ (mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨sm.trans q,by simp [ne]⟩,bad⟩) sm

theorem single_size (t : ℕ) (T : Face n k) : (covered t {T}).card ≤ b k t := by
  simpa using Draw.rows_bound (t := t) ({T} : Family n k)

theorem pair_count (K : Family n k) (t : ℕ) (T : Face n k) :
    ((collisions t K).filter fun E => T ∈ E).card ≤ b k t * delta t K := by
  have bound := (around_size K (covered t {T})).trans
    (Nat.mul_le_mul_right _ (single_size _ _))
  apply le_trans _ bound
  apply le_trans _ (card_image_le (f := fun W => ({T,W} : Family n k)))
  apply card_le_card
  intro E m
  obtain ⟨z,mem⟩ := mem_filter.mp m
  obtain ⟨sub,ne⟩ := mem_filter.mp z
  obtain ⟨sub,c⟩ := mem_powersetCard.mp sub
  obtain ⟨W,eq⟩ := card_eq_one.mp (show (E.erase T).card = 1 from by
    rw [card_erase_of_mem mem,c])
  have he : E = {T,W} := by rw [← eq,insert_erase mem]
  refine mem_image.mpr ⟨W,mem_filter.mpr ⟨sub (by rw [he]; simp),?_⟩,he.symm⟩
  intro dis
  apply ne
  apply Finset.sup_le
  intro e _
  by_cases h : e.val ⊆ T.val
  · have out : ¬ e.val ⊆ W.val := fun b => disjoint_left.mp dis
      (Thin.cover_mem.mpr ⟨T,mem_singleton_self _,h⟩)
      (Thin.cover_mem.mpr ⟨W,mem_singleton_self _,b⟩)
    simp [degree,he,filter_insert,filter_singleton,h,out]
  simp [degree,he,filter_insert,h]
  exact (card_le_card (filter_subset _ _)).trans_eq (card_singleton _)

end
end Designs.Fourier
