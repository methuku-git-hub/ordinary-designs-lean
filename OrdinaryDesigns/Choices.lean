module

public import OrdinaryDesigns.Capacity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Request
open Finset
open scoped Classical
noncomputable section

variable {n k t A R : ℕ} {V W : Family n t} {Q F : Family n k}

def Safe (A : ℕ) (V W : Family n t) (Q : Family n k) (e : Face n t) (T : Face n k) :=
  ∀ S ⊆ T.val, S.card ≤ t → ¬ S ⊆ e.val → Fits A V W Q S

/-- Delete a point outside the root and record one obstructing lower face. -/
def obstruction (A : ℕ) (V W : Family n t) (Q : Family n k) (U : Face n (k-1)) :=
  U.val.powerset.biUnion fun S => (blocked A V W Q S).image fun x => insert x U.val

theorem obstruction_size (hk : t ≤ k) (hn : 0 < n) (ha : A ≤ n)
    (budget : Budget A V W Q) (U : Face n (k-1)) :
    A * (obstruction A V W Q U).card ≤ 2^k * (2*k*n) := by
  unfold obstruction
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  apply (sum_le_sum (g := fun _ => 2*k*n) (fun S _ =>
    (Nat.mul_le_mul_left _ card_image_le).trans (blocked_bound hk hn ha budget S))).trans
  rw [sum_const,Nat.nsmul_eq_mul,card_powerset,U.property]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1))

theorem shadow_bound (hk : t < k) (hn : 2*k ≤ n) (e : Face n t) :
    degree (univ : Family n (k-1)) e.val * n ≤ B n k t * (2*k) := by
  rw [full_degree e (by omega)]
  let r := k-1-t
  have eq : B n k t = (n-t).choose (r+1) := by
    unfold B d r
    rw [show k-t = k-1-t+1 by omega]
  rw [eq]
  change (n-t).choose r * n ≤ _
  calc
    _ ≤ (n-t).choose r * (2 * (n-t-r)) := Nat.mul_le_mul_left _ (by unfold r; omega)
    _ = 2 * ((n-t).choose (r+1) * (r+1)) := by rw [Nat.choose_succ_right_eq]; ring
    _ = (n-t).choose (r+1) * (2*(r+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by unfold r; omega)

def cost (k : ℕ) := 2^k * (2*k) * (2*k)

theorem unsafe_count (hk : t < k) (hn : 2*k ≤ n) (ha : A ≤ n)
    (budget : Budget A V W Q) (e : Face n t) :
    A * (univ.filter fun T : Candidate k e => ¬ Safe A V W Q e T.val).card ≤
      cost k * B n k t := by
  let D := (univ : Family n (k-1)).filter fun U => e.val ⊆ U.val
  have count : (univ.filter fun T : Candidate k e => ¬ Safe A V W Q e T.val).card ≤
      (D.biUnion (obstruction A V W Q)).card := by
    apply card_le_card_of_injOn (fun T => T.val.val) _ (fun _ _ _ _ eq =>
      Subtype.ext (Subtype.ext eq))
    intro T h
    have no := (mem_filter.mp h).2
    unfold Safe at no
    push Not at no
    obtain ⟨S,hS,ss,ne,bad⟩ := no
    obtain ⟨x,hx,hxe⟩ := not_subset.mp ne
    have hxT := hS hx
    let U : Face n (k-1) := ⟨T.val.val.erase x,by rw [card_erase_of_mem hxT,T.val.property]⟩
    have hU : U ∈ D := mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨T.property,hxe⟩⟩
    have obs : x ∈ blocked A V W Q (S.erase x) := by
      have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
      refine mem_filter.mpr ⟨mem_univ _,?_,notMem_erase _ _,?_⟩
      · rw [card_erase_of_mem hx]
        omega
      rwa [insert_erase hx]
    exact mem_biUnion.mpr ⟨U,hU,mem_biUnion.mpr ⟨_,mem_powerset.mpr
      (erase_subset_erase x hS),mem_image.mpr ⟨x,obs,insert_erase hxT⟩⟩⟩
  apply (Nat.mul_le_mul_left _ (count.trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum (fun U _ => obstruction_size hk.le (by omega) ha budget U)).trans
  rw [sum_const,Nat.nsmul_eq_mul]
  have h : D.card * n ≤ B n k t * (2*k) := shadow_bound hk hn e
  calc
    _ = (2^k * (2*k)) * (D.card * n) := by ring
    _ ≤ (2^k * (2*k)) * (B n k t * (2*k)) := Nat.mul_le_mul_left _ h
    _ = _ := by unfold cost; ring

def bad (A : ℕ) (V W : Family n t) (Q F : Family n k) (e : Face n t) :=
  univ.filter fun T : Candidate k e => T.val ∈ F ∨ ¬ Safe A V W Q e T.val

theorem bad_count_at (hk : t < k) (hn : 2*k ≤ n) (ha : A ≤ n)
    (big : 2*R*cost k ≤ A) (budget : Budget A V W Q)
    (e : Face n t) (hf : 2*R*degree F e.val ≤ B n k t) :
    R * (bad A V W Q F e).card ≤ B n k t := by
  let X := univ.filter fun T : Candidate k e => T.val ∈ F
  let Y := univ.filter fun T : Candidate k e => ¬ Safe A V W Q e T.val
  have x : X.card ≤ degree F e.val := by
    apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ eq => Subtype.ext eq)
    intro T h
    exact mem_filter.mpr ⟨(mem_filter.mp h).2,T.property⟩
  have bx := (Nat.mul_le_mul_left (2*R) x).trans hf
  have by' : 2*R * Y.card ≤ B n k t := by
    have pos : 0 < cost k := Nat.mul_pos
      (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) (by omega)
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← Nat.mul_assoc,Nat.mul_comm (cost k)]
    exact (Nat.mul_le_mul_right _ big).trans (unsafe_count hk hn ha budget e)
  have sub : bad A V W Q F e ⊆ X ∪ Y := by
    intro T h
    exact mem_union.mpr ((mem_filter.mp h).2.imp
      (fun a => mem_filter.mpr ⟨mem_univ _,a⟩) (fun a => mem_filter.mpr ⟨mem_univ _,a⟩))
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le X Y))).trans
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at bx by'
  omega

theorem bad_count (hk : t < k) (hn : 2*k ≤ n) (ha : A ≤ n)
    (big : 2*R*cost k ≤ A) (budget : Budget A V W Q)
    (hf : 2*R*delta t F ≤ B n k t) (e : Face n t) :
    R * (bad A V W Q F e).card ≤ B n k t :=
  bad_count_at hk hn ha big budget e
    ((Nat.mul_le_mul_left _ (degree_le_delta F e)).trans hf)

end
end Designs.Request
