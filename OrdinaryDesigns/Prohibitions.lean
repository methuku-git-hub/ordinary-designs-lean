module

public import OrdinaryDesigns.Demands
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Designs
open Finset
noncomputable section

variable {n k t v j r J K : ℕ}

theorem full_degree_le (U : Face n j) (hj : j ≤ k) :
    degree (univ : Family n k) U.val ≤ n ^ (k-j) := by
  rw [full_degree U hj]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

/-- A degree estimate at smaller faces, keeping the incidence factor if needed. -/
theorem lower_degree (D : Family n k) (U : Face n j) (hjr : j ≤ r) (hrk : r ≤ k) :
    degree D U.val ≤ n ^ (r-j) * delta r D := by
  have pos : 0 < L k r j := Nat.choose_pos (Nat.sub_le_sub_right hrk j)
  apply (Nat.le_mul_of_pos_right (degree D U.val) pos).trans
  rw [← flag_count D U hjr]
  apply (sum_le_sum (fun e _ => degree_le_delta D e)).trans
  rw [sum_const, Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (full_degree_le U hjr)

theorem family_size_le (D : Family n k) (hrk : r ≤ k) :
    D.card ≤ n ^ r * delta r D := by
  let U : Face n 0 := ⟨∅, rfl⟩
  simpa [U, degree] using lower_degree D U (Nat.zero_le r) hrk

/-- Blocks meeting a covered row of the seed. -/
def touching (k : ℕ) (G : Family n t) : Family n k :=
  G.biUnion fun e => univ.filter fun T => e.val ⊆ T.val

theorem through_both (U : Face n 1) (e : Face n t) (ht : t < k) (hn : ¬ U.val ⊆ e.val) :
    ((univ : Family n k).filter fun T => e.val ⊆ T.val ∧ U.val ⊆ T.val).card ≤
      n ^ (k-(t+1)) := by
  obtain ⟨x,hx,hxe⟩ := not_subset.mp hn
  let V : Face n (t+1) := ⟨insert x e.val, by rw [card_insert_of_notMem hxe, e.property]⟩
  apply le_trans _ (full_degree_le V ht)
  apply card_le_card
  intro T hT
  obtain ⟨h, he, hu⟩ := mem_filter.mp hT
  exact mem_filter.mpr ⟨h, insert_subset (hu hx) he⟩

theorem touching_degree (G : Family n t) (U : Face n 1) (ht : t < k) :
    degree (touching k G) U.val ≤ degree G U.val * n^(k-t) + G.card * n^(k-(t+1)) := by
  unfold degree touching
  rw [filter_biUnion]
  apply card_biUnion_le.trans
  have bound (e : Face n t) (_ : e ∈ G) :
      (((univ : Family n k).filter fun T => e.val ⊆ T.val).filter
        fun T => U.val ⊆ T.val).card ≤
      (if U.val ⊆ e.val then n^(k-t) else 0) + n^(k-(t+1)) := by
    by_cases sub : U.val ⊆ e.val
    · rw [ite_eq_left sub]
      exact ((card_filter_le _ _).trans (full_degree_le e ht.le)).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right sub, zero_add, filter_filter]
      exact through_both U e ht sub
  apply (sum_le_sum bound).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul]

/-- Each covered row through a point costs B blocks. Other rows have one
extra specified point and cost at most n^(k-t-1) blocks. -/
theorem touching_bound (G : Family n t) (U : Face n 1) (ht : 2 ≤ t) (htk : t < k)
    (small : J * K * delta (t-1) G ≤ n) :
    J * K * degree (touching k G) U.val ≤ 2 * n^(k-1) := by
  have h1 : J*K*degree G U.val ≤ n^(t-1) := by
    apply (Nat.mul_le_mul_left _ (lower_degree G U (show 1 ≤ t-1 by omega)
      (Nat.sub_le t 1))).trans
    rw [Nat.mul_left_comm]
    apply (Nat.mul_le_mul_left _ small).trans
    rw [← Nat.pow_succ, show (t-1-1).succ = t-1 by omega]
  have h2 : J*K*G.card ≤ n^t := by
    apply (Nat.mul_le_mul_left _ (family_size_le G (Nat.sub_le t 1))).trans
    rw [Nat.mul_left_comm]
    apply (Nat.mul_le_mul_left _ small).trans
    rw [← Nat.pow_succ, show (t-1).succ = t by omega]
  apply (Nat.mul_le_mul_left _ (touching_degree G U htk)).trans
  rw [Nat.mul_add, ← Nat.mul_assoc (J*K), ← Nat.mul_assoc (J*K) G.card]
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)).trans
  rw [← Nat.pow_add, ← Nat.pow_add, show t-1 + (k-t) = k-1 by omega,
    show t + (k-(t+1)) = k-1 by omega, two_mul]

/-- Explicit constant 4 for the point-degree test of (2.1) in Section 5.3. -/
theorem prohibition_bound {S F : Family n k} (ht : 2 ≤ t) (htk : t < k)
    (hj : 4 ≤ J) (seed : SeedBounds t v J K S F) :
    K * delta 1 (F ∪ touching k (covered t S)) ≤ n^(k-1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < J by omega)
  rw [← Nat.mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right _ hj)
  have host (U : Face n 1) : J*K*degree F U.val ≤ 2*n^(k-1) := by
    apply (Nat.mul_le_mul_left _ (lower_degree F U (show 1 ≤ t by omega) htk.le)).trans
    rw [Nat.mul_left_comm]
    apply (Nat.mul_le_mul_left _ seed.2.2.2).trans
    have hB : B n k t ≤ n^(k-t) := (Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hB)).trans
    rw [Nat.mul_left_comm, ← Nat.pow_add, show t-1+(k-t) = k-1 by omega]
  let G := covered t S
  have aux (D : Family n k) (hD : ∀ U : Face n 1, J*K*degree D U.val ≤ 2*n^(k-1)) :
      J*K*delta 1 D ≤ 2*n^(k-1) := by
    by_cases e : (univ : Family n 1).Nonempty
    · obtain ⟨U,_,he⟩ := exists_mem_eq_sup (univ : Family n 1) e (fun V => degree D V.val)
      unfold delta
      rw [he]
      exact hD U
    · rw [delta, not_nonempty_iff_eq_empty.mp e, sup_empty]
      exact Nat.zero_le _
  apply (Nat.mul_le_mul_left _ (delta_union 1 F (touching k G))).trans
  rw [Nat.mul_add]
  have both := Nat.add_le_add (aux F host)
    (aux (touching k G) (fun U => touching_bound G U ht htk seed.2.2.1))
  omega

theorem choose_packings {S F : Family n k} {A : Set (Family n k)} (ht : 2 ≤ t)
    (htk : t < k) (hj : 4 ≤ J) (seed : SeedBounds t v J K S F)
    (hyp : PackingHyp t J K A) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ p : Fin l → Family n k,
      (∀ i, p i ∈ A ∧ Disjoint (p i) F ∧ Disjoint (covered t S) (covered t (p i))) ∧
      ListBound t J p := by
  obtain ⟨l, hl, p, ok, spread⟩ := hyp.2.2 ht _ (prohibition_bound ht htk hj seed)
  refine ⟨l, hl, p, ?_, spread⟩
  intro i
  obtain ⟨mem, dj⟩ := ok i
  obtain ⟨hf, hg⟩ := disjoint_union_right.mp dj
  refine ⟨mem, hf, disjoint_left.mpr ?_⟩
  intro e he hp
  obtain ⟨T,hT⟩ := card_pos.mp (mem_filter.mp hp).2
  obtain ⟨hi, hs⟩ := mem_filter.mp hT
  exact disjoint_left.mp hg hi (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _, hs⟩⟩)

end
end Designs
