module

public import OrdinaryDesigns.SampleCounts
public import OrdinaryDesigns.ProbeTiles
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {n k t b : ℕ} {G : Family n t}
  {P : Finset (Finset ι)} {U V E : Finset ι} {x : ι}
  {z f : ι → Fin n} {y : Fin n} {a ε δ : ℝ}

open Balance Extension Fourier Trimming
variable {A : Family n t} {e : Face n t} {Y : Finset (Fin n)}
  {M : Finset (Finset (Fin n))} {D J : ℕ} {c β : ℝ}

theorem row_options (A : Family n t) (k : ℕ) (e : Face n t) :
    (options A (∅ : Family n k) e).card = (completions A k e.val).card := by
  apply card_bij (fun B _ => B.val.val)
  · intro B m
    obtain ⟨_,_,s,r⟩ := mem_filter.mp m
    refine mem_completions.mpr ⟨B.val.property,s,?_⟩
    intro u h d
    exact (r u h).resolve_left (fun eq => d (eq ▸ Subset.refl _))
  · exact fun _ _ _ _ h => Subtype.ext (Subtype.ext h)
  intro W h
  obtain ⟨size,i,f⟩ := mem_completions.mp h
  refine ⟨⟨⟨W,size⟩,i⟩,mem_filter.mpr ⟨mem_univ _,notMem_empty _,i,?_⟩,rfl⟩
  intro u s
  by_cases sub : u.val ⊆ e.val
  · exact Or.inl (Subtype.ext (eq_of_subset_of_card_le sub (by rw [u.property,e.property])))
  exact Or.inr (f u s sub)

theorem row_blocks (m : e ∈ A) (k : ℕ) :
    degree (legal A (∅ : Family n k)) e.val = (completions A k e.val).card := by
  rw [← row_options,← offer_options,offer_star _ m]
  rfl

theorem Counts.upper_star (h : Counts G b a δ) (sub : A ⊆ G)
    (le : t ≤ b) (hn : t ≤ n) (dl : δ ≤ 1) (ap : 0 < a) : StarBound A a := by
  intro Y m
  have q := (h.stars (mem_filter.mp m).2 le hn).2
  have one : (1:ℝ) ≤ (t-Y.card).factorial := by exact_mod_cast Nat.factorial_pos _
  have l : ((starRows A Y).card:ℝ) ≤ degree G Y := Nat.cast_le.mpr (degree_mono sub Y)
  exact ((l.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) one)).trans q).trans
    (mul_le_mul_of_nonneg_right (by linarith only [dl]) (by positivity))

theorem Counts.upper_degree (h : Counts G b a δ) (sub : A ⊆ G)
    (ht : t ≤ k) (le : k ≤ b) (hn : k ≤ n) (dl : δ ≤ 1) (ap : 0 < a) :
    (Designs.delta t (legal A (∅ : Family n k)):ℝ) ≤ 2 * scale n k t t a := by
  have pos : 0 ≤ scale n k t t a := by unfold scale; positivity
  rcases (univ : Family n t).eq_empty_or_nonempty with no|ne
  · rw [Designs.delta,no,sup_empty,Nat.bot_eq_zero,Nat.cast_zero]; positivity
  obtain ⟨e,_,eq⟩ := exists_mem_eq_sup _ ne (fun e => degree (legal A (∅ : Family n k)) e.val)
  rw [Designs.delta,eq]
  have incl : legal A (∅ : Family n k) ⊆ legal G ∅ := by
    intro B m
    obtain ⟨i,j,u⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨i,j,fun l s => sub (u l s)⟩
  apply le_trans (Nat.cast_le.mpr (degree_mono incl e.val))
  by_cases m : e ∈ G
  · rw [row_blocks m]
    have q := (h.cliques (e.property.trans_le ht) le hn).2
    rw [e.property] at q
    have one : (1:ℝ) ≤ (k-t).factorial := by exact_mod_cast Nat.factorial_pos _
    exact ((le_mul_of_one_le_right (Nat.cast_nonneg _) one).trans q).trans
      (mul_le_mul_of_nonneg_right (by linarith only [dl]) pos)
  have z : degree (legal G (∅ : Family n k)) e.val = 0 :=
    card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ h =>
      m ((mem_filter.mp (mem_filter.mp h).1).2.2 _ (mem_filter.mp h).2))
  rw [z,Nat.cast_zero]
  positivity

end
end Designs.Pattern
