module

public import OrdinaryDesigns.Layer
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Request
open Finset
open scoped Classical
noncomputable section

variable {n k t j A : ℕ} {V W : Family n t} {Q : Family n k}

/-- Charge all outstanding requests at their roots in advance. V contains
the protected rows. Its contribution prevents touching another root. -/
def load (V W : Family n t) (Q : Family n k) (S : Finset (Fin n)) :=
  degree V S + degree W S + degree Q S

def Budget (A : ℕ) (V W : Family n t) (Q : Family n k) : Prop :=
  ∀ S : Finset (Fin n), S.card < t →
    A^(t-S.card) * load V W Q S ≤ n^(t-S.card)

/-- Adding a block is safe at a newly covered face precisely when it fits
within its capacity. At size t this requires load zero. -/
def Fits (A : ℕ) (V W : Family n t) (Q : Family n k) (S : Finset (Fin n)) :=
  A^(t-S.card) * (load V W Q S + 1) ≤ n^(t-S.card)

theorem start (ha : 1 ≤ A) (sub : W ⊆ V)
    (b : 2*A^t * delta (t-1) V ≤ n) : Budget A V W (∅ : Family n k) := by
  intro S h
  let U : Face n S.card := ⟨S,rfl⟩
  have d : degree V S ≤ n^((t-1)-S.card)*delta (t-1) V :=
    lower_degree V U (by omega) (Nat.sub_le _ _)
  have h0 : degree (∅ : Family n k) S = 0 := by simp [degree]
  have sum : load V W (∅ : Family n k) S ≤ 2 * (n^((t-1)-S.card)*delta (t-1) V) := by
    rw [load,h0]
    have := degree_mono sub S
    omega
  calc
    _ ≤ A^t * (2 * (n^((t-1)-S.card)*delta (t-1) V)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right ha (Nat.sub_le _ _)) sum
    _ = n^((t-1)-S.card) * (2*A^t * delta (t-1) V) := by ring
    _ ≤ n^((t-1)-S.card) * n := Nat.mul_le_mul_left _ b
    _ = _ := by rw [← pow_succ,show (t-1)-S.card+1=t-S.card by omega]

theorem degree_sum (P : Family n j) (S : Finset (Fin n)) :
    ∑ x : Fin n, degree P (insert x S) = j * degree P S := by
  unfold degree
  simp only [card_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro T _
  by_cases h : S ⊆ T.val
  · simp only [insert_subset_iff,h,and_true,ite_true,mul_one]
    rw [← card_filter,filter_mem_eq_inter,univ_inter,T.property]
  simp [insert_subset_iff,h]

theorem load_sum (hk : t ≤ k) (V W : Family n t) (Q : Family n k) (S : Finset (Fin n)) :
    ∑ x : Fin n, load V W Q (insert x S) ≤ k * load V W Q S := by
  unfold load
  rw [sum_add_distrib,sum_add_distrib,degree_sum,degree_sum,degree_sum,Nat.mul_add,
    Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hk)
    (Nat.mul_le_mul_right _ hk)) le_rfl

def blocked (A : ℕ) (V W : Family n t) (Q : Family n k) (S : Finset (Fin n)) :=
  univ.filter fun x => S.card < t ∧ x ∉ S ∧ ¬ Fits A V W Q (insert x S)

/-- A deterministic bound on the number of forbidden next points for
each lower face. No random concentration estimate is required. -/
theorem blocked_bound (hk : t ≤ k) (hn : 0 < n) (ha : A ≤ n)
    (budget : Budget A V W Q) (S : Finset (Fin n)) :
    A * (blocked A V W Q S).card ≤ 2*k*n := by
  by_cases h : S.card < t
  case neg => simp [blocked,h]
  let r := t - (S.card+1)
  have prev : t - S.card = r+1 := by unfold r; omega
  have pos : 0 < n^r := Nat.pow_pos hn
  have step (x : Fin n) (hx : x ∈ blocked A V W Q S) :
      n^r ≤ 2*A^r*load V W Q (insert x S) := by
    obtain ⟨_,_,new,bad⟩ := mem_filter.mp hx
    unfold Fits at bad
    rw [card_insert_of_notMem new] at bad
    have lt : n^r < A^r*(load V W Q (insert x S)+1) := lt_of_not_ge bad
    have nz : 0 < load V W Q (insert x S) := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he,zero_add,mul_one] at lt
      exact lt.not_ge (Nat.pow_le_pow_left ha _)
    have le := Nat.mul_le_mul_left (A^r)
      (show load V W Q (insert x S)+1 ≤ 2*load V W Q (insert x S) by omega)
    exact (lt.le.trans le).trans_eq (by ring)
  have s := sum_le_sum step
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at s
  have bound := (sum_le_univ_sum_of_nonneg (s := blocked A V W Q S)
    (f := fun x => load V W Q (insert x S)) (fun _ => Nat.zero_le _)).trans
    (load_sum hk V W Q S)
  have b := budget S h
  rw [prev,pow_succ,pow_succ] at b
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = A * ((blocked A V W Q S).card * n^r) := Nat.mul_assoc .. 
    _ ≤ A * (2*A^r*(k*load V W Q S)) :=
      Nat.mul_le_mul_left _ (s.trans (Nat.mul_le_mul_left _ bound))
    _ = 2*k*(A^r*A*load V W Q S) := by ring
    _ ≤ 2*k*(n^r*n) := Nat.mul_le_mul_left _ b
    _ = _ := by ring

end
end Designs.Request
