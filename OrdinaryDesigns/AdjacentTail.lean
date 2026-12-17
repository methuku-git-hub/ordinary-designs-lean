module

public import OrdinaryDesigns.FailureScale
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {κ M s : ℕ} {a : ℝ}

def close (C : ℕ) (E : Family n t) (x : Lists n k t m) (z : Bits n t m) :=
  ∀ e, (adjacent E (sample x z) e).card ≤ C

theorem local_close (ht : t ≤ k) (hn : k ≤ n) (mp : 0 < m) (pn : 0 < n)
    (law : Balanced G F w) (cheap : exp (cost k t m a * s) ≤ error n (M+t)) :
    prob w (fun (x : Lists n k t m) z => ¬close (s*b k t) (marked G a x z) x z) ≤
      error n M := by
  apply rows_union pn law _ (fun e x z => s*b k t < (adjacent (marked G a x z) (sample x z) e).card)
  · intro x z bad
    unfold close at bad
    push Not at bad
    exact bad
  exact fun e => (root_tail ht hn mp law s a e).trans cheap

theorem both_signs {x : Lists n k t m} {z : Bits n t m} {C C' : ℕ}
    (u : close C (marked G a x z) x z) (l : close C' (marked G (-a) x z) x z) :
    close (C+C') (atypical G a x z) x z := by
  intro e
  unfold adjacent atypical
  rw [union_inter_distrib_right]
  exact (card_union_le _ _).trans (Nat.add_le_add (u e) (l e))

theorem neighbor_bound (k t κ M : ℕ) (nz : a ≠ 0) :
    ∃ C m₀ : ℕ, ∀ m ≥ m₀, ∀ n : ℕ, 2 ≤ n → t ≤ k → k ≤ n → n ≤ 2^(κ*m) →
    ∀ {G : Family n t} {F : Family n k} {w : Face n k → ℝ}, Balanced G F w →
    prob w (fun (x : Lists n k t m) z => ¬close C (atypical G a x z) x z) ≤ error n M := by
  obtain ⟨s,u,up⟩ := choose_cost k t κ (M+1+t) nz
  obtain ⟨r,v,down⟩ := choose_cost k t κ (M+1+t) (neg_ne_zero.mpr nz)
  refine ⟨s*b k t+r*b k t,u+v+1,?_⟩
  intro m hm n big ht hn sz G F w law
  apply loose_union big law _
    (local_close ht hn (by omega) (by omega) law (up m (by omega) n (by omega) sz))
    (local_close ht hn (by omega) (by omega) law (down m (by omega) n (by omega) sz))
  exact fun x z bad => or_iff_not_imp_left.mpr fun h l => bad (both_signs (not_not.mp h) l)

end
end Designs.Thin
