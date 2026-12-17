module

public import OrdinaryDesigns.SearchSum
public import OrdinaryDesigns.Crowding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Draw
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {n k t d C h m J K l A : ℕ} {E S : Family n t} {x : Word n k t d}

def throughFace (W : Face n (t-1)) (u : Flag n k t) := W.val ⊆ (block u).val

theorem lower_mass (hk : t ≤ k) (hn : k ≤ n) (ht : 1 ≤ t) (W : Face n (t-1)) :
    chance (throughFace (k := k) (t := t) W) ≤ (n:ℝ) * ((b k t : ℝ)/N n t) := by
  let V := (univ : Family n t).filter fun e => W.val ⊆ e.val
  have size : V.card ≤ n := by
    change degree (univ : Family n t) W.val ≤ _
    rw [full_degree W (Nat.sub_le t 1),show t-(t-1) = 1 by omega,Nat.choose_one_right]
    omega
  have h (u : Flag n k t) (ok : throughFace W u) : ∃ e ∈ V, hits t e u := by
    obtain ⟨U,hU,i,s⟩ := exists_subsuperset_card_eq ok
      (show W.val.card ≤ t by rw [W.property]; omega)
      (show t ≤ (block u).val.card from hk.trans (block u).property.ge)
    exact ⟨⟨U,s⟩,mem_filter.mpr ⟨mem_univ _,hU⟩,i⟩
  apply (union_chance (P := hits t) h).trans
  simp only [hit_mass hk hn,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)

/-- Possible exceptional roots of a block through W, prior to making
any assignment of the blocks. -/
def reach (W : Face n (t-1)) (E : Family n t) (x : Word n k t d) :=
  E.filter fun e => ∃ j, throughFace W (x j) ∧ e ∈ facesAt t (block (x j))

def scale (k t J K h : ℕ) := J*K*h*(Designs.d k t+1)

theorem thin_of_reach (hk : t ≤ k) (ht : 1 ≤ t)
    (ok : ∀ W, scale k t J K h * (reach W E x).card ≤ n) :
    Thin J K h E (H (history x) d) := by
  intro R hr
  let D := E.biUnion R
  have each (W : Face n (t-1)) : degree D W.val ≤ (reach W E x).card*h := by
    have sub : D.filter (fun T => W.val ⊆ T.val) ⊆ (reach W E x).biUnion R := by
      intro T ht
      obtain ⟨hh,wt⟩ := mem_filter.mp ht
      obtain ⟨e,he,hs⟩ := mem_biUnion.mp hh
      obtain ⟨j,_,rfl⟩ := mem_history.mp ((hr e he).1 hs)
      exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,j,wt,mem_filter.mpr
        ⟨mem_univ _,(hr e he).2.2 _ hs⟩⟩,hs⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans
      ((sum_le_sum (g := fun _ => h) fun e he => (hr e (mem_filter.mp he).1).2.1).trans_eq ?_))
    rw [sum_const,Nat.nsmul_eq_mul]
    rfl
  by_cases has : Nonempty (Face n (t-1))
  · obtain ⟨W,_,max⟩ := exists_mem_eq_sup (univ : Family n (t-1)) univ_nonempty
      (fun W => degree D W.val)
    apply (Nat.mul_le_mul_left (J*K) (covered_delta ht hk D)).trans
    change J*K*((univ.sup fun W : Face n (t-1) => degree D W.val)*(Designs.d k t+1)) ≤ n
    rw [max]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (each W))).trans
    exact le_trans (le_of_eq (by unfold scale; ring)) (ok W)
  have z : (univ : Family n (t-1)) = ∅ := eq_empty_of_forall_notMem fun e _ => has ⟨e⟩
  simp [delta,z]

def heavy (A l h m C : ℕ) (W : Face n (t-1)) (x : Word n k t d) :=
  n < A * (reach W (exceptional l h m C x) x).card

theorem many_reached {W : Face n (t-1)} (big : 2*A*S.card ≤ n)
    (bad : heavy A l h m C W x) :
    n ≤ 2*A*(reach W (exceptional l h m C x) x \ S).card := by
  let V := reach W (exceptional l h m C x) x
  have h : n < A*V.card := bad
  have b := Nat.mul_le_mul_left (2*A) (card_le_card_sdiff_add_card (s := V) (t := S))
  rw [Nat.mul_add] at b
  change n ≤ 2*A*(V \ S).card
  simp only [Nat.mul_assoc] at b big ⊢
  omega

end
end Designs.Draw
