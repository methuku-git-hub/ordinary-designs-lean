module

public import OrdinaryDesigns.JoinRepair
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {A L R κ M r : ℕ} {V W : Family n t} {Q : Family n k} {v : Face n t}

variable {C J H E Y : ℕ} {X Z : Family n k} {D₀ ε a : ℝ}

/-- The result of exposure up to §8.3. It gives one fixed packing and a
labelled near-regular family in the unused rows. -/
def Ready (C : ℕ) (ε D₀ : ℝ) (G : Family n t) (F X : Family n k) :=
  ∃ Q : Family n k, Q ⊆ legal G F ∧ Q ⊆ X ∧ IsPacking t Q ∧
    ∃ (ι : Type) (E : Finset ι) (p : ι → Face n k) (D : ℝ),
      D₀ ≤ D ∧ Regular C ε D (G \ covered t Q) F X E p

theorem ready_mono (sub : X ⊆ Z) (h : Ready C ε D₀ G F X) : Ready C ε D₀ G F Z := by
  obtain ⟨Q,ok,inc,pack,ι,E,p,D,le,reg⟩ := h
  exact ⟨Q,ok,inc.trans sub,pack,ι,E,p,D,le,reg.good,fun i hi => sub (reg.present i hi),
    reg.low,reg.high,reg.pairs⟩

theorem or_count {α : Type} [Fintype α] {P S T : α → Prop}
    [DecidablePred P] [DecidablePred S] [DecidablePred T]
    (hn : 2 ≤ n)
    (p : n^(M+1)*(univ.filter P).card ≤ Fintype.card α)
    (s : n^(M+1)*(univ.filter S).card ≤ Fintype.card α)
    (sub : ∀ x, T x → P x ∨ S x) :
    n^M*(univ.filter T).card ≤ Fintype.card α := by
  have le : univ.filter T ⊆ univ.filter P ∪ univ.filter S := by
    intro x hx
    obtain ⟨h,hx⟩ := mem_filter.mp hx
    exact mem_union.mpr ((sub x hx).imp (fun b => mem_filter.mpr ⟨h,b⟩)
      fun b => mem_filter.mpr ⟨h,b⟩)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← Nat.mul_assoc,Nat.mul_comm 2]
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn)
    ((card_le_card le).trans (card_union_le _ _))).trans
  rw [← pow_succ,Nat.mul_add,two_mul]
  exact Nat.add_le_add p s

theorem second_sample {x : Lists n k t m} {z : Bits n t m}
    (hk : t < k) (hn : 2*(k+t) ≤ n) (mp : 0 < m) (size : n ≤ 2^(κ*m))
    (host : Dense (need k t (speed t κ (M+1))) G)
    (sparse : need k t (speed t κ (M+1))*delta t F ≤ B n k t)
    (ha : budget k t κ (M+1) ≤ n)
    (pa : 0 < a) (up : exp a ≤ 1+ε) (down : 1-ε/2 ≤ exp (-a))
    (ph : 0 < H) (wide : 8*(C:ℝ) ≤ ε*H) (long : H*J ≤ m)
    (le : exp a * b k t * b k t ≤ (E:ℝ))
    (init : 2*budget k t κ (M+1)^t ≤ L)
    (large : exp (tilt κ (M+1+t) H) * b k t * coefficient k E ≤ (L:ℝ))
    (lp : 0 < L) (start : D₀ ≤ (m:ℝ)*b k t/2)
    (ok : sample x z ⊆ legal G F) (inc : sample x z ⊆ X)
    (control : Control G L C J a x z) (hr : r ≤ m) (sz : n ≤ 2^(κ*r)) :
    n^M * (univ.filter fun y : Lists n k t r =>
      ¬Ready C ε D₀ G F (X ∪ seen y)).card ≤ Fintype.card (Lists n k t r) := by
  let V := atypical G a x z
  let W := fringe G V x z
  have sub : V ⊆ G := union_subset (filter_subset _ _) (filter_subset _ _)
  have small := (Nat.mul_le_mul_right _ (init.trans (Nat.le_mul_of_pos_right _ mp))).trans
    control.small
  have first := serve hk hn host sparse ha small sub sz
  have second := all_visits hk (by omega) mp control.small W (fringe_disjoint G V x z)
    (fun v => fringe_size pa le v) hr size lp large
  apply or_count (by omega) first second
  intro y bad
  by_contra! success
  obtain ⟨Q,hQ,use,pack,served⟩ := success.1
  apply bad
  exact ⟨Q,hQ,use.trans ((available_mono y (subset_univ _)).trans subset_union_right),
    pack,_,_,_,_,start,regular_after hk.le pa up down ph wide long ok
      (inc.trans subset_union_left) control served use success.2⟩

end
end Designs.Repair
