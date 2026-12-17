module

public import OrdinaryDesigns.Scores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Draw
open Finset
open scoped BigOperators Classical
noncomputable section

variable {n k t d l q : ℕ} {F : Family n k} {e f : Face n t}
    {S : Family n t} {V : Family n k} {x : Word n k t d}

theorem chance_bonferroni {α : Type} [Fintype α] {A B C : α → Prop}
    (h : ∀ u, A u → B u → C u) :
    chance A + chance B - chance C ≤ chance (fun u => A u ∨ B u) := by
  unfold chance
  rw [← expect_add_distrib,← expect_sub_distrib]
  apply expect_le_expect
  intro u _
  by_cases ha : A u
  · by_cases hb : B u
    · simp [ha,hb,h _ ha hb]
    simp [ha,hb,bit_pos]
  simp [ha,bit_pos]

theorem mark_progress (hk : t ≤ k) (hn : k ≤ n) (S : Family n t) (d l q : ℕ) :
    Progress l q (S.card / (N n t : ℝ))
      (fun j (x : Word n k t d) => (marked S j x).card) := by
  constructor
  · intro j _ x u
    rw [update_marked]; omega
  intro j _ x _
  rw [← row_mass hk hn S]
  apply chance_mono
  intro u hu
  rw [update_marked,ite_eq_left hu]
  omega

/-- While the score is small, there are still many unseen allowed blocks
at e. Counting only these blocks handles all repetitions. -/
theorem available_mass (hk : t ≤ k) (hn : k ≤ n)
    (budget : 4*b k t*(delta t F + q) ≤ B n k t) (e : Face n t)
    (small : (gained (star (allowed F) e) l x).card ≤ q) :
    ((b k t : ℝ) - 1/4) / N n t ≤ chance (fun u : Flag n k t =>
      block u ∈ star (allowed F) e \ H (history x) l) := by
  let V := star (allowed F) e
  let W := H (history x) l
  have vc : V.card = B n k t - degree F e.val := allowed_degree F e hk
  have bound : B n k t ≤ (V \ W).card + (delta t F + q) := by
    have d₁ := degree_le_delta F e
    have eq := card_sdiff_add_card_inter V W
    change (V ∩ W).card ≤ q at small
    omega
  have bnd : (B n k t : ℝ) ≤ ((V \ W).card : ℝ) + (delta t F + (q : ℝ)) := by
    exact_mod_cast bound
  have bg : (4 : ℝ)*b k t*(delta t F + (q : ℝ)) ≤ B n k t := by exact_mod_cast budget
  have bp : (0:ℝ) < B n k t := Nat.cast_pos.mpr (block_pos hn _)
  have np : (0:ℝ) < N n t := Nat.cast_pos.mpr (row_pos hk hn)
  rw [block_mass hk]
  change _ ≤ ((V \ W).card : ℝ) * b k t / _
  field_simp
  linarith only [mul_le_mul_of_nonneg_left bnd (Nat.cast_nonneg (α := ℝ) (b k t)),bg]

theorem distinct_progress (hk : t ≤ k) (hn : k ≤ n)
    (budget : 4*b k t*(delta t F + q) ≤ B n k t) (e : Face n t) (l d : ℕ) :
    Progress l q (((b k t : ℝ) - 1/4) / N n t)
      (fun j (x : Word n k t d) => (gained (star (allowed F) e) j x).card) := by
  constructor
  · intro j _ x u
    rw [update_gained]; omega
  intro j _ x small
  apply (available_mass hk hn budget e small.le).trans
  apply chance_mono
  intro u hu
  rw [update_gained,ite_eq_left hu]
  omega

theorem double_progress (hk : t < k) (hn : k ≤ n)
    (budget : 4*b k t*(delta t F + q) ≤ B n k t)
    (sep : 4*b k t * Designs.d k t ≤ n-t) (ne : e ≠ f) (l d : ℕ) :
    Progress (d := d) l q (((b k t : ℝ) + 1/2) / N n t)
      (score {f} (star (allowed F) e)) := by
  refine ⟨fun j _ x u => (score_update _ _ x j u).1,?_⟩
  intro j _ x small
  let V := star (allowed F) e \ H (history x) j.val
  have gain := available_mass hk.le hn budget e
    (x := x) (l := j.val) (le_trans (Nat.le_add_left _ _) small.le)
  have joint := chance_bonferroni (A := fun z : Flag n k t => row z ∈ ({f} : Family n t))
    (B := fun z => block z ∈ V) (C := together e f) (by
      intro u hu hv
      have eq := mem_singleton.mp hu
      exact ⟨(mem_filter.mp (mem_sdiff.mp hv).1).2,eq ▸ flag_inc u⟩)
  apply le_trans _ (joint.trans (chance_mono fun u => (score_update _ _ x j u).2))
  rw [row_mass hk.le hn,card_singleton,Nat.cast_one]
  have tp : (0 : ℝ) < (n-t : ℕ) := Nat.cast_pos.mpr (by omega)
  have np : (0 : ℝ) < N n t := Nat.cast_pos.mpr (row_pos hk.le hn)
  have s : 4 * (b k t : ℝ) * Designs.d k t ≤ ((n-t : ℕ) : ℝ) := by exact_mod_cast sep
  have smallJoint : chance (together (k := k) e f) ≤ 1/4 / (N n t : ℝ) := by
    apply (together_mass hk hn ne).trans
    field_simp
    linarith only [s]
  refine le_trans ?_ (sub_le_sub (add_le_add le_rfl gain) smallJoint)
  exact le_of_eq (by ring)

end
end Designs.Draw
