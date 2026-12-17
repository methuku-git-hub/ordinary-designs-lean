module

public import OrdinaryDesigns.Ready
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

variable {C J H E : ℕ} {X : Family n k} {D₀ ε a : ℝ}

theorem capped (size : n ≤ 2^(κ*m)) {P : Family n k → Prop}
    (mono : ∀ {X Y}, X ⊆ Y → P X → P Y)
    (step : ∀ r, r ≤ m → n ≤ 2^(κ*r) →
      n^M * (univ.filter fun x : Lists n k t r => ¬ P (seen x)).card ≤
        Fintype.card (Lists n k t r)) : Reliable t κ M P := by
  intro l sz
  by_cases short : l ≤ m
  · exact step l short sz
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge short)
  refine Residual.prefix_count (appendLists n k t m s) _ _ (step m le_rfl size) ?_
  intro x y h
  exact mem_filter.mpr ⟨mem_univ _,fun hx => (mem_filter.mp h).2
    (mono (subset_union_left.trans (seen_append x y)) hx)⟩

theorem after_seed (hk : t < k) (hn : 2*(k+t) ≤ n)
    (host : Dense (need k t (speed t κ (M+1))) G)
    (sparse : need k t (speed t κ (M+1))*delta t F ≤ B n k t)
    (ha : budget k t κ (M+1) ≤ n)
    (pa : 0 < a) (up : exp a ≤ 1+ε) (down : 1-ε/2 ≤ exp (-a))
    (ph : 0 < H) (wide : 8*(C:ℝ) ≤ ε*H)
    (le : exp a * b k t * b k t ≤ (E:ℝ))
    (init : 2*budget k t κ (M+1)^t ≤ L)
    (large : exp (tilt κ (M+1+t) H) * b k t * coefficient k E ≤ (L:ℝ))
    (lp : 0 < L) (start : 2*D₀ ≤ r)
    (h : Seed G F κ (r+H*J+1) L C J a X) :
    Reliable t κ M (fun Z => Ready C ε D₀ G F (X ∪ Z)) := by
  obtain ⟨m,hm,sz,x,z,inc,ok,test⟩ := h
  have start' : D₀ ≤ (m:ℝ)*b k t/2 := by
    have cmp : r ≤ m*b k t := (show r ≤ m by omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.choose_pos hk.le))
    have h := Nat.cast_le (α := ℝ) |>.mpr cmp
    rw [Nat.cast_mul] at h
    linarith
  apply capped sz (fun sub => ready_mono (union_subset_union (Subset.refl _) sub))
  intro l le' sz'
  exact second_sample hk hn (by omega) sz host sparse ha pa up down ph wide (by omega)
    le init large lp start' ok inc test le' sz'

end
end Designs.Repair
