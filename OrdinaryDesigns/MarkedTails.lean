module

public import OrdinaryDesigns.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Draw
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {n k t h d l C m z : ℕ} {F : Family n k} {e f : Face n t} {θ : ℝ}

def jointQuota (k t h C m : ℕ) := threshold k t h C + quota h m C

def tailCost (θ p : ℝ) (q l r : ℕ) :=
  exp (θ*q - (1-exp (-θ))*p*((l : ℝ)-r))

def markCost (n t h m C z l : ℕ) (θ : ℝ) :=
  tailCost θ (z / (N n t : ℝ)) (z*quota h m C + 1) l (2*z)

def pairCost (n k t h m C l : ℕ) (θ : ℝ) :=
  tailCost θ (((b k t : ℝ) + 1/2) / N n t) (jointQuota k t h C m) l 2

def finishCost (n k t h d : ℕ) (θ : ℝ) :=
  tailCost θ (((b k t : ℝ) - 1/4) / N n t) h d 0

theorem exceptional_tail (hk : t ≤ k) (hn : k ≤ n) (ld : l ≤ d) (ht : 0 ≤ θ)
    {S : Family n t} (size : S.card = z)
    (D : Fixing (Flag n k t) d) (locked : D.used.card ≤ 2*z) (h m C : ℕ) :
    D.prob (fun x => S ⊆ exceptional l h m C x) ≤ markCost n t h m C z l θ := by
  let : Nonempty (Flag n k t) := nonempty_flag hk hn
  subst z
  have g := mark_progress hk hn S d l (S.card*quota h m C+1)
  exact (D.prob_mono fun _ p => Nat.lt_succ_of_le (marks_low p)).trans
    (g.tail D ld ht (by positivity) locked)

theorem pair_tail (hk : t < k) (hn : k ≤ n) (ld : l ≤ d) (ht : 0 ≤ θ)
    (budget : 4*b k t*(delta t F + jointQuota k t h C m) ≤ B n k t)
    (sep : 4*b k t * Designs.d k t ≤ n-t) (ne : e ≠ f)
    (D : Fixing (Flag n k t) d) (locked : D.used.card ≤ 2) :
    D.prob (fun x => degree (through F (history x) l) e.val < threshold k t h C ∧
      f ∈ exceptional l h m C x) ≤ pairCost n k t h m C l θ := by
  let : Nonempty (Flag n k t) := nonempty_flag hk.le hn
  have g := double_progress hk hn budget sep ne l d
  apply le_trans _ (g.tail D ld ht (by positivity) locked)
  apply D.prob_mono
  intro x hx
  obtain ⟨lo,hf⟩ := hx
  have bnd := (mem_filter.mp hf).2
  rw [score,marked_single,gained_star,jointQuota]
  omega

def blank (α : Type) [Nonempty α] (d : ℕ) : Fixing α d :=
  ⟨∅,fun _ => Classical.choice inferInstance⟩

theorem blank_prob {α : Type} [Fintype α] [Nonempty α] (Q : (Fin d → α) → Prop) :
    (blank α d).prob Q = chance Q := by
  have eq (x : Fin d → α) : (blank α d).read x = x := by funext j; simp [blank,Fixing.read]
  simp only [Fixing.prob,eq]

theorem upper_tail (hk : t < k) (hn : k ≤ n) (ht : 0 ≤ θ)
    (budget : 4*b k t*(delta t F + h) ≤ B n k t)
    (e : Face n t) (d : ℕ) :
    chance (fun x : Word n k t d => degree (through F (history x) d) e.val < h) ≤
      finishCost n k t h d θ := by
  let : Nonempty (Flag n k t) := nonempty_flag hk.le hn
  have g := distinct_progress hk.le hn budget e d d
  have bpos : 1 ≤ (b k t : ℝ) := by exact_mod_cast (Nat.choose_pos hk.le : 1 ≤ k.choose t)
  have pos : 0 ≤ ((b k t : ℝ) - 1/4) / N n t :=
    div_nonneg (by linarith) (Nat.cast_nonneg _)
  have bound := g.tail (blank _ _) le_rfl ht pos (r := 0) (by simp [blank])
  simpa only [finishCost,tailCost,blank_prob,gained_star] using bound

end
end Designs.Draw
