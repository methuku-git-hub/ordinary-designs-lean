module

public import OrdinaryDesigns.FaceBudget
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n t k A : ℕ} {w : Finset (Fin n) → ℕ} {R : Finset (Fin n)}

def Cap (A t : ℕ) (w : Finset (Fin n) → ℕ) :=
  ∀ U : Finset (Fin n), U.card < t → A^(t-U.card) * w U ≤ n^(t-U.card)

def Sums (k : ℕ) (w : Finset (Fin n) → ℕ) :=
  ∀ U, ∑ x : Fin n, w (insert x U) ≤ k * w U

def unsafeBlocks (A t k : ℕ) (w : Finset (Fin n) → ℕ) (R : Finset (Fin n)) : Family n k :=
  univ.filter fun T => ¬ Safe A t w R T

def blocked (A t : ℕ) (w : Finset (Fin n) → ℕ) (S : Finset (Fin n)) :=
  univ.filter fun x => S.card < t ∧ x ∉ S ∧ ¬ A^(t-(insert x S).card) * (w (insert x S)+1) ≤ n^(t-(insert x S).card)

/-- A deterministic bound on the number of forbidden next points for
each lower face. No random concentration estimate is required. -/
theorem blocked_bound (hn : 0 < n) (ha : A ≤ n)
    (budget : Cap A t w) (stepSum : Sums k w) (S : Finset (Fin n)) :
    A * (blocked A t w S).card ≤ 2*k*n := by
  by_cases h : S.card < t
  case neg => simp [blocked,h]
  let r := t - (S.card+1)
  have prev : t - S.card = r+1 := by unfold r; omega
  have pos : 0 < n^r := Nat.pow_pos hn
  have step (x : Fin n) (hx : x ∈ blocked A t w S) :
      n^r ≤ 2*A^r*w (insert x S) := by
    obtain ⟨_,_,new,bad⟩ := mem_filter.mp hx
    rw [card_insert_of_notMem new] at bad
    have lt : n^r < A^r*(w (insert x S)+1) := lt_of_not_ge bad
    have nz : 0 < w (insert x S) := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he,zero_add,mul_one] at lt
      exact lt.not_ge (Nat.pow_le_pow_left ha _)
    have le := Nat.mul_le_mul_left (A^r)
      (show w (insert x S)+1 ≤ 2*w (insert x S) by omega)
    exact (lt.le.trans le).trans_eq (by ring)
  have s := sum_le_sum step
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at s
  have bound := (sum_le_univ_sum_of_nonneg (s := blocked A t w S)
    (f := fun x => w (insert x S)) (fun _ => Nat.zero_le _)).trans
    (stepSum S)
  have b := budget S h
  rw [prev,pow_succ,pow_succ] at b
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = A * ((blocked A t w S).card * n^r) := Nat.mul_assoc ..
    _ ≤ A * (2*A^r*(k*w S)) :=
      Nat.mul_le_mul_left _ (s.trans (Nat.mul_le_mul_left _ bound))
    _ = 2*k*(A^r*A*w S) := by ring
    _ ≤ 2*k*(n^r*n) := Nat.mul_le_mul_left _ b
    _ = _ := by ring

def obstruction (A t : ℕ) (w : Finset (Fin n) → ℕ) (U : Face n (k-1)) :=
  U.val.powerset.biUnion fun S => (blocked A t w S).image fun x => insert x U.val

theorem obstruction_size (hn : 0 < n) (ha : A ≤ n)
    (budget : Cap A t w) (stepSum : Sums k w) (U : Face n (k-1)) :
    A * (obstruction A t w U).card ≤ 2^k * (2*k*n) := by
  unfold obstruction
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  apply (sum_le_sum (g := fun _ => 2*k*n) (fun S _ =>
    (Nat.mul_le_mul_left _ card_image_le).trans (blocked_bound hn ha budget stepSum S))).trans
  rw [sum_const,Nat.nsmul_eq_mul,card_powerset,U.property]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1))

theorem unsafe_count (hk : t < k) (hn : 2*k ≤ n) (ha : A ≤ n)
    (budget : Cap A t w) (stepSum : Sums k w) (e : Face n t) (se : R ⊆ e.val) :
    A * degree (unsafeBlocks A t k w R) e.val ≤
      Request.cost k * B n k t := by
  let D := (univ : Family n (k-1)).filter fun U => e.val ⊆ U.val
  have count : degree (unsafeBlocks A t k w R) e.val ≤
      (D.biUnion (obstruction A t w)).card := by
    apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ eq => Subtype.ext eq)
    intro T h
    obtain ⟨a,inc⟩ := mem_filter.mp h
    have no := (mem_filter.mp a).2
    unfold Safe at no
    push Not at no
    obtain ⟨S,hS,ss,big,bad⟩ := no
    have ne : ¬ S ⊆ e.val := by
      intro sub
      exact big.not_ge ((card_le_card (union_subset se sub)).trans e.property.le)
    obtain ⟨x,hx,hxe⟩ := not_subset.mp ne
    have hxT := hS hx
    let U : Face n (k-1) := ⟨T.val.erase x,by rw [card_erase_of_mem hxT,T.property]⟩
    have hU : U ∈ D := mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨inc,hxe⟩⟩
    have obs : x ∈ blocked A t w (S.erase x) := by
      have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
      refine mem_filter.mpr ⟨mem_univ _,?_,notMem_erase _ _,?_⟩
      · rw [card_erase_of_mem hx]
        omega
      rw [insert_erase hx]
      exact bad.not_ge
    exact mem_biUnion.mpr ⟨U,hU,mem_biUnion.mpr ⟨_,mem_powerset.mpr
      (erase_subset_erase x hS),mem_image.mpr ⟨x,obs,insert_erase hxT⟩⟩⟩
  apply (Nat.mul_le_mul_left _ (count.trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum (fun U _ => obstruction_size (by omega) ha budget stepSum U)).trans
  rw [sum_const,Nat.nsmul_eq_mul]
  have h : D.card * n ≤ B n k t * (2*k) := Request.shadow_bound hk hn e
  calc
    _ = (2^k * (2*k)) * (D.card * n) := by ring
    _ ≤ (2^k * (2*k)) * (B n k t * (2*k)) := Nat.mul_le_mul_left _ h
    _ = _ := by unfold Request.cost; ring

end
end Designs.Link
