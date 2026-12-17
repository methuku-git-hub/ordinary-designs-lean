module

public import OrdinaryDesigns.DegreeTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {a : ℝ} {L : ℕ}

def marked (G : Family n t) (a : ℝ) (x : Lists n k t m) (z : Bits n t m) :=
  G.filter fun e => deviant a x z e

theorem star_penalty (n : ℕ) :
    ((2^(n+n) : ℕ) : ℝ) * exp (-3*n) ≤ exp (-(n:ℝ)) := by
  have le : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have big : ((2^(n+n) : ℕ) : ℝ) ≤ exp ((n+n : ℕ) : ℝ) := by
    have eq := exp_nat_mul 1 (n+n)
    rw [mul_one] at eq
    rw [eq,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_left₀ (by norm_num) le _
  apply (mul_le_mul_of_nonneg_right big (exp_pos _).le).trans_eq
  rw [← exp_add,Nat.cast_add]
  congr 1; ring

theorem star_tail (ht : t ≤ k) (hn : k ≤ n) (tp : 1 ≤ t)
    (law : Balanced G F w) (suff : 6*(L:ℝ) ≤ rate a * m) :
    prob w (fun (x : Lists n k t m) z => ¬ L*delta (t-1) (marked G a x z) ≤ n) ≤
      exp (-(n:ℝ)) := by
  let D := (Extension.tests n t L).filter fun S => S ⊆ G
  let E := fun S : Family n t => fun (x : Lists n k t m) (z : Bits n t m) =>
    ∀ f ∈ S, deviant a x z f
  have point (S) (hS : S ∈ D) : prob w (E S) ≤ exp (-3*(n:ℝ)) := by
    obtain ⟨mem,sub⟩ := mem_filter.mp hS
    obtain ⟨e,_,ok⟩ := mem_biUnion.mp mem
    have wide : (n:ℝ) ≤ (L:ℝ)*S.card := by exact_mod_cast (mem_filter.mp ok).2.le
    apply (all_deviate ht hn law sub m a).trans
    apply exp_le_exp.mpr
    have pay := mul_le_mul_of_nonneg_right suff (Nat.cast_nonneg (α := ℝ) S.card)
    linarith only [pay,wide]
  apply le_trans _ (star_penalty n)
  apply le_trans (b := ∑ S ∈ D, prob w (E S))
  · apply union law
    intro x z bad
    obtain ⟨S,hS,inc⟩ := Extension.witness _ bad
    exact ⟨S,mem_filter.mpr ⟨hS,inc.trans (filter_subset _ _)⟩,
      fun f hf => (mem_filter.mp (inc hf)).2⟩
  apply (sum_le_sum point).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_filter_le _ _).trans (Extension.tests_card tp))) (exp_pos _).le

def atypical (G : Family n t) (a : ℝ) (x : Lists n k t m) (z : Bits n t m) :=
  marked G a x z ∪ marked G (-a) x z

theorem sparse_atypical (ht : t ≤ k) (hn : k ≤ n) (tp : 1 ≤ t)
    (law : Balanced G F w) (up : 6*((2*L:ℕ):ℝ) ≤ rate a*m)
    (down : 6*((2*L:ℕ):ℝ) ≤ rate (-a)*m) :
    prob w (fun (x : Lists n k t m) z => ¬ L*delta (t-1) (atypical G a x z) ≤ n) ≤
      2*exp (-(n:ℝ)) := by
  rw [two_mul]
  apply le_trans _ (add_le_add (star_tail ht hn tp law up) (star_tail ht hn tp law down))
  apply or_bound law
  intro x z bad
  by_contra! h
  apply bad
  unfold atypical
  apply (Nat.mul_le_mul_left _ (delta_union _ _ _)).trans
  rw [Nat.mul_add]
  simp only [Nat.mul_assoc] at h
  omega

theorem typical {x : Lists n k t m} {z : Bits n t m} {e : Face n t}
    (p : 0 < a) (he : e ∈ G) (h : e ∉ atypical G a x z) :
    exp (-a)*((m:ℝ)*b k t/2) < count x z e ∧ count x z e < exp a*((m:ℝ)*b k t/2) := by
  have n1 : ¬ deviant a x z e := fun d => h (mem_union_left _ (mem_filter.mpr ⟨he,d⟩))
  have n2 : ¬ deviant (-a) x z e := fun d => h (mem_union_right _ (mem_filter.mpr ⟨he,d⟩))
  unfold deviant at n1 n2
  rw [mul_assoc] at n1 n2
  exact ⟨lt_of_not_ge (fun hle => n2 (mul_le_mul_of_nonpos_left hle (by linarith))),
    (mul_lt_mul_iff_right₀ p).mp (lt_of_not_ge n1)⟩

end
end Designs.Thin
