module

public import OrdinaryDesigns.LocalService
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

def speed (t κ M : ℕ) := 2^(κ*(M+t))
def budget (k t κ M : ℕ) := 2*speed t κ M*Request.cost k + 1

def Served (G V : Family n t) (F : Family n k) (x : Lists n k t r) :=
  ∃ Q, Q ⊆ legal G F ∧ Q ⊆ available V x ∧ IsPacking t Q ∧ V ⊆ covered t Q

theorem serve (hk : t < k) (hn : 2*(k+t) ≤ n)
    (host : Dense (need k t (speed t κ M)) G)
    (sparse : need k t (speed t κ M)*delta t F ≤ B n k t)
    (ha : budget k t κ M ≤ n)
    (small : 2*budget k t κ M^t*delta (t-1) V ≤ n)
    (sub : V ⊆ G) (size : n ≤ 2^(κ*r)) :
    n^M * (univ.filter fun x : Lists n k t r => ¬Served G V F x).card ≤
      Fintype.card (Lists n k t r) := by
  let R := speed t κ M
  let A := budget k t κ M
  have big : 2*R*Request.cost k ≤ A := Nat.le_add_right _ _
  have f (e) (he : e ∈ V) := local_count hk hn host sparse e (sub he)
  have b := fail_count (m := r) hk (by omega) ha (by unfold budget; omega)
    big f small (Subset.refl _)
  have power : n^M * n^t ≤ R^r := by
    unfold R speed
    rw [← pow_add,← pow_mul]
    have z := Nat.pow_le_pow_left size (M+t)
    rw [← pow_mul,Nat.mul_assoc,Nat.mul_comm r,← Nat.mul_assoc] at z
    exact z
  have card : V.card ≤ n^t :=
    (card_le_univ _).trans ((face_count n t).le.trans (Nat.choose_le_pow _ _))
  have prob : n^M * (fail A r V V (ban G F)).card ≤ Fintype.card (Lists n k t r) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := t) (by omega : 0 < n))
    rw [← Nat.mul_assoc,Nat.mul_comm (n^t)]
    exact ((Nat.mul_le_mul_right _ power).trans b).trans (Nat.mul_le_mul_right _ card)
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) prob
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨Q,s⟩
  apply (mem_filter.mp hx).2
  refine ⟨Q,?_,s.present,s.pack,?_⟩
  · intro T hT
    by_contra h
    exact disjoint_left.mp s.clean hT (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,by rw [s.root _ he,ite_eq_left he]; exact Nat.one_pos⟩

end
end Designs.Repair
