module

public import OrdinaryDesigns.LinkState
public import OrdinaryDesigns.PadLists
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n t k r l A m C a D κ p : ℕ} {G : Family n t} {S : Finset (Fin n)}
  {M H : Finset (Finset (Fin n))} {F : Family n k}

def slice {α β : Type} [Fintype β] [DecidableEq α]
    (swap : α × β → α × β) (bad : Finset α) (x : α) :=
  univ.filter fun y => (swap (x,y)).1 ∈ bad

theorem mem_slice {α β : Type} [Fintype β] [DecidableEq α]
    {swap : α × β → α × β} {bad : Finset α} {x : α} {y : β} :
    y ∈ slice swap bad x ↔ (swap (x,y)).1 ∈ bad := by simp [slice]

/-- A fresh link trial can be paired with the original input by an
involution. The outcome needed from that trial may depend on the past. -/
theorem trial {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (swap : α × β → α × β) (inv : Function.Involutive swap) (pos : 0 < Fintype.card β)
    (bad : Finset α)
    (bound : ∀ x, p * (slice swap bad x).card ≤ Fintype.card β) :
    p * bad.card ≤ Fintype.card α := by
  let E := univ.filter fun z : α × β => (swap z).1 ∈ bad
  have eq : E.card = (bad ×ˢ (univ : Finset β)).card := by
    apply card_bij' (fun z _ => swap z) (fun z _ => swap z) _ _
      (fun z _ => inv z) (fun z _ => inv z)
    · intro z h
      exact mem_product.mpr ⟨(mem_filter.mp h).2,mem_univ _⟩
    intro z h
    exact mem_filter.mpr ⟨mem_univ _,by rw [inv z]; exact (mem_product.mp h).1⟩
  have h := sum_le_sum (s := univ) (fun x _ => bound x)
  rw [← mul_sum,sum_const,card_univ,Nat.nsmul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc,← card_univ,← card_product,← eq]
  unfold E
  rw [card_filter,← univ_product_univ,sum_product,card_univ]
  simp only [slice,card_filter] at h
  exact h

/-- The induction statement applies to arbitrary dense complexes, including
links with missing lower faces. -/
def DenseAt (n k t κ p D : ℕ) : Prop :=
  ∀ G : Family n t, Dense D G → Divisible k (loadOf G) →
    ∀ F : Family n k, D * delta t F ≤ B n k t → Reliable t κ p (Fill (loadOf G) F)

def DenseLaw (k t κ p : ℕ) : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, DenseAt n k t κ p D

def Lower (n k t κ p D : ℕ) : Prop :=
  ∀ r < t, 1 ≤ r → ∀ l ≤ k, r < l → DenseAt n l r κ p D

def fail (A m : ℕ) (M H : Finset (Finset (Fin n))) (G : Family n t) (F : Family n k) :=
  univ.filter fun x : Lists n k t m => ¬ ∃ Q, State A M H G F x Q

structure Ready (A C D κ p : ℕ) (M : Finset (Finset (Fin n))) (G : Family n t)
    (F : Family n k) : Prop where
  hk : t < k
  ht : 1 ≤ t
  hn : 2*(k+t) ≤ n
  ha : A ≤ n
  pos : 1 ≤ A
  big : 2*D*Request.cost k ≤ A
  room : 3*C*(d k t+1) ≤ A
  lower : Lower n k t κ p D
  dense : Dense (3*C) G
  target : D ≤ C
  enough : Repair.need k t D ≤ C
  div : Divisible k (loadOf G)
  sparse : Repair.need k t D * delta t F ≤ B n k t
  faces : ∀ S ∈ M, S.Nonempty ∧ S.card < t
  few : ∃ a, Few t a M ∧ 3*C*a ≤ n ∧ A^t*t*a ≤ n

theorem first_loss (h : Ready A C D κ p M G F) (sz : n ≤ 2^(κ*m))
    (sub : H ⊆ M) (hs : S ∈ M) (ht : S.card+r = t) (hl : S.card+l = k) :
    n^p * (fail A m M (insert S H) G F \ fail A m M H G F).card ≤
      Fintype.card (Lists n k t m) := by
  obtain ⟨ne,small⟩ := h.faces S hs
  have sp := card_pos.mpr ne
  have hk := h.hk
  have hn := h.hn
  have rl : r ≤ l := by omega
  have step := h.lower r (by omega) (by omega) l (by omega) (by omega)
  apply trial (exchange ht hl H) (exchange_inv ht hl H) (Pad.lists_pos rl (by omega))
  intro x
  by_cases old : ∃ Q, State A M H G F x Q
  case neg =>
    have z : slice (exchange ht hl H) (fail A m M (insert S H) G F \ fail A m M H G F) x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      have no := (mem_sdiff.mp (mem_slice.mp hy)).2
      apply no
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rintro ⟨Q,st⟩
      apply old
      refine ⟨Q,st.legalQ,?_,st.pack,st.surv,st.cap⟩
      intro T ht'
      obtain ⟨e,he,a⟩ := mem_biUnion.mp (st.use ht')
      obtain ⟨i,hi,eq⟩ := mem_image.mp a
      have out : ¬ (S ⊆ e.val ∧ Live H e.val) := fun b => (mem_filter.mp he).2 b.2
      exact mem_biUnion.mpr ⟨e,he,mem_image.mpr
        ⟨i,hi,by simpa only [exchange,give,dite_eq_right out] using eq⟩⟩
    rw [z,card_empty,Nat.mul_zero]
    exact Nat.zero_le _
  obtain ⟨Q,st⟩ := old
  let W := G \ covered t Q
  let w := weight M H W Q
  by_cases active : ∃ e ∈ W, S ⊆ e.val
  case neg =>
    have z : slice (exchange ht hl H) (fail A m M (insert S H) G F \ fail A m M H G F) x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      have a := (mem_filter.mp (mem_sdiff.mp (mem_slice.mp hy)).1).2
      have skip := st.skip hk.le hs active
      exact a ⟨Q,skip.legalQ,st.use.trans (old_pool ht hl x y H),skip.pack,skip.surv,skip.cap⟩
    rw [z,card_empty,Nat.mul_zero]
    exact Nat.zero_le _
  obtain ⟨a,few,small',_⟩ := h.few
  have dense : Dense C W := density h.ht hk.le h.dense few small' h.room sub
    (fun T a => (h.faces T a).1) st.surv st.cap
  have div : Divisible k (loadOf W) := (Repair.partial_pack st.legalQ st.use st.pack).divisible h.div
  have ban : D * delta r (bans A l r w S W F) ≤ B n l r :=
    ban_bound hk hn h.ha h.big (Repair.weaken h.enough dense) h.sparse st.cap
      (fun _ => weight_sum hk.le _) ht hl
  have b := step _ (through_dense ht (Repair.weaken h.target dense) active)
    (through_div ht hl div) _ ban m sz
  apply le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) b
  intro y hy
  have bad := (mem_filter.mp (mem_sdiff.mp (mem_slice.mp hy)).1).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨Z,clean,inc,eq⟩
  exact bad ⟨_,st.add hk.le hs (old_pool ht hl x y H)
    (lift ht hl (by omega) rl clean (new_pool ht hl st.surv inc eq) eq)⟩

end
end Designs.Link
