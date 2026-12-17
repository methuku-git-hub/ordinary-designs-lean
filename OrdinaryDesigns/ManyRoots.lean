module

public import OrdinaryDesigns.Reach
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Draw
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {n k t d C h m J K l A w : ℕ} {S : Family n t} {x : Word n k t d}
    {D : Fixing (Flag n k t) d} {θ r : ℝ}

def required (A l h m C : ℕ) (W : Face n (t-1)) (S : Family n t) (x : Word n k t d) :=
  S ⊆ exceptional l h m C x ∧ heavy A l h m C W x

def nextRoot (A l h m C : ℕ) (W : Face n (t-1)) (S : Family n t)
    (f : Face n t) (x : Word n k t d) := f ∉ S ∧ required A l h m C W (insert f S) x

theorem multiple (big : 2*A*S.card ≤ n) (W : Face n (t-1)) (l h m C : ℕ)
    (x : Word n k t d) :
    n * bit (required A l h m C W S x) ≤ (2*A : ℝ) * ∑ f : Face n t,
      bit (∃ j, throughFace W (x j) ∧ f ∈ facesAt t (block (x j)) ∧ nextRoot A l h m C W S f x) := by
  by_cases bad : required A l h m C W S x
  · let V := reach W (exceptional l h m C x) x \ S
    let R := fun f => bit (∃ j, throughFace W (x j) ∧ f ∈ facesAt t (block (x j)) ∧
      nextRoot A l h m C W S f x)
    have one (f) (hf : f ∈ V) : R f = 1 := by
      obtain ⟨h,fs⟩ := mem_sdiff.mp hf
      obtain ⟨fe,j,hj,inc⟩ := mem_filter.mp h
      exact bit_yes ⟨j,hj,inc,fs,insert_subset fe bad.1,bad.2⟩
    have sub : (V.card : ℝ) ≤ ∑ f, R f := by
      have eq : ∑ f ∈ V, R f = (V.card : ℝ) := by rw [sum_congr rfl one,sum_const,nsmul_eq_mul,mul_one]
      rw [← eq]
      exact sum_le_univ_sum_of_nonneg fun _ => bit_pos _
    rw [bit_yes bad,mul_one]
    have le : (n:ℝ) ≤ 2*A*V.card := by exact_mod_cast many_reached big bad.2
    exact le.trans (mul_le_mul_of_nonneg_left sub (by positivity))
  rw [bit_no bad,mul_zero]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => bit_pos _)

/-- A fixed factorial moment suffices. Every time we require one more
root the factor of n in the number of possible blocks is cancelled by
the number of witnesses on the event in question. -/
theorem more_roots (hk : t ≤ k) (hn : k ≤ n) (ht : 1 ≤ t)
    (W : Face n (t-1)) (big : 2*A*S.card ≤ n) (used : D.used.card ≤ 2*C)
    (hr : 0 ≤ r)
    (cost : ∀ f, ∀ D' : Fixing (Flag n k t) d, D'.used.card ≤ D.used.card+1 →
      D'.prob (nextRoot A l h m C W S f) ≤ r) :
    D.prob (required A l h m C W S) ≤ 2*A*price n k t d (2*C)*r := by
  let : Nonempty (Flag n k t) := nonempty_flag hk hn
  have np : (1:ℝ) ≤ n := by exact_mod_cast ht.trans (hk.trans hn)
  have count := D.search_sum hr (throughFace (t := t) W)
    (fun u => facesAt t (block u)) (nextRoot A l h m C W S)
    (b := b k t) (fun u => (faces_size _ _).le) cost
  have mass : D.used.card + (d:ℝ) * chance (throughFace (k := k) (t := t) W) ≤
      n * (((2*C:ℕ):ℝ) + d * ((b k t : ℝ)/N n t)) := by
    rw [mul_add,mul_left_comm (n : ℝ) d]
    exact add_le_add ((Nat.cast_le.mpr used).trans (le_mul_of_one_le_left (by positivity) np))
      (mul_le_mul_of_nonneg_left (lower_mass hk hn ht W) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le np)
  have e := expect_le_expect (s := univ) (fun x _ => multiple big W l h m C (D.read x))
  rw [← mul_expect,← mul_expect,expect_sum_comm] at e
  apply e.trans
  apply (mul_le_mul_of_nonneg_left (count.trans (mul_le_mul_of_nonneg_right mass
    (mul_nonneg (Nat.cast_nonneg _) hr))) (by positivity : (0:ℝ) ≤ 2*A)).trans
  exact le_of_eq (by unfold price; ring)

theorem roots_estimate (hk : t ≤ k) (hn : k ≤ n) (ht : 1 ≤ t)
    (ld : l ≤ d) (pos : 0 ≤ θ) (big : 2*A*C ≤ n)
    (W : Face n (t-1)) (size : S.card + w = C) (used : D.used.card + w ≤ 2*C) (h m : ℕ) :
    D.prob (required A l h m C W S) ≤
      (2*A*price n k t d (2*C))^w * markCost n t h m C C l θ := by
  induction w generalizing D S with
  | zero =>
    rw [pow_zero,one_mul]
    apply le_trans _ (exceptional_tail hk hn ld pos (S := S) (z := C)
      (by omega) D (by omega) h m C)
    exact D.prob_mono fun _ hx => hx.1
  | succ w ih =>
    rw [pow_succ',mul_assoc]
    have nn : 0 ≤ (2*A*price n k t d (2*C))^w * markCost n t h m C C l θ :=
      mul_nonneg (pow_nonneg (mul_nonneg (by positivity) (price_nonneg _ _ _ _ _)) _) (exp_pos _).le
    apply more_roots hk hn ht W ((Nat.mul_le_mul_left _ (by omega : S.card ≤ C)).trans big)
      (by omega) nn
    intro f D' lock
    by_cases fs : f ∈ S
    · simp only [Fixing.prob,chance,nextRoot,fs,not_true_eq_false,false_and,bit_no not_false,
        expect_const_zero]
      exact nn
    exact (D'.prob_mono fun _ h => h.2).trans
      (ih (D := D') (S := insert f S) (by rw [card_insert_of_notMem fs]; omega) (by omega))

def thinCost (n k t h m C l d A : ℕ) (θ : ℝ) :=
  (N n (t-1) : ℝ) * ((2*A*price n k t d (2*C))^C * markCost n t h m C C l θ)

theorem thin_estimate (hk : t ≤ k) (hn : k ≤ n) (ht : 1 ≤ t)
    (ld : l ≤ d) (pos : 0 ≤ θ) (big : 2*scale k t J K h*C ≤ n) (m : ℕ) :
    chance (fun x : Word n k t d =>
      ¬ Thin J K h (exceptional l h m C x) (H (history x) d)) ≤
      thinCost n k t h m C l d (scale k t J K h) θ := by
  let : Nonempty (Flag n k t) := nonempty_flag hk hn
  apply (union_chance (s := univ)
    (P := fun W => required (scale k t J K h) l h m C W ∅) ?_).trans
  · apply (sum_le_sum (fun W _ => ?_)).trans_eq
    · rw [sum_const,card_univ,face_count,nsmul_eq_mul]
      rfl
    rw [← blank_prob]
    exact roots_estimate hk hn ht ld pos big W (w := C) (by simp) (by simp [blank]; omega) h m
  intro x bad
  by_contra no
  exact bad (thin_of_reach hk ht fun W => le_of_not_gt fun h =>
    no ⟨W,mem_univ _,empty_subset _,h⟩)

end
end Designs.Draw
