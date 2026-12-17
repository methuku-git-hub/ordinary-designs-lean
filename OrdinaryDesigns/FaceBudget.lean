module

public import OrdinaryDesigns.RemoveRows
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n t k A : ℕ} {G : Family n t} {Q B : Family n k}
  {M H : Finset (Finset (Fin n))} {U S : Finset (Fin n)}

/-- H contains the faces already processed. -/
def Live (H : Finset (Finset (Fin n))) (U : Finset (Fin n)) :=
  ∀ S ∈ H, ¬ S ⊆ U

theorem live_down {V : Finset (Fin n)} (h : Live H U) (sub : V ⊆ U) : Live H V :=
  fun _ hs s => h _ hs (s.trans sub)

/-- Rows on which a future link may force the use of an extension of U. -/
def owing (M : Finset (Finset (Fin n))) (G : Family n t) (U : Finset (Fin n)) :=
  G.filter fun e => ∃ S ∈ M, S ⊆ e.val ∧ ¬ S ⊆ U

def weight (M H : Finset (Finset (Fin n))) (G : Family n t) (Q : Family n k)
    (U : Finset (Fin n)) :=
  if Live H U then degree Q U + degree (owing M G U) U else 0

def Capacity (A : ℕ) (M H : Finset (Finset (Fin n))) (G : Family n t) (Q : Family n k) :=
  ∀ U : Finset (Fin n), U.card < t → A^(t-U.card) * weight M H G Q U ≤ n^(t-U.card)

theorem weight_sum (hk : t ≤ k) (U : Finset (Fin n)) :
    ∑ x : Fin n, weight M H G Q (insert x U) ≤ k * weight M H G Q U := by
  by_cases hu : Live H U
  · have h (x : Fin n) (_ : x ∈ (univ : Finset (Fin n))) :
        weight M H G Q (insert x U) ≤
          degree Q (insert x U) + degree (owing M G U) (insert x U) := by
      rw [weight]
      split
      · refine Nat.add_le_add_left (degree_mono ?_ _) _
        intro e he
        obtain ⟨a,S,b,c,d⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨a,S,b,c,fun s => d (s.trans (subset_insert _ _))⟩
      exact Nat.zero_le _
    apply (sum_le_sum h).trans
    rw [sum_add_distrib,Request.degree_sum,Request.degree_sum,weight,ite_eq_left hu,Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
  have dead (x : Fin n) : ¬ Live H (insert x U) := fun h => hu (live_down h (subset_insert _ _))
  simp [weight,dead]

/-- Only faces U for which S and U do not fit into one row require a
capacity test. At such a face a whole link can add at most one block. -/
def Safe (A t : ℕ) (w : Finset (Fin n) → ℕ) (S : Finset (Fin n)) (T : Face n k) :=
  ∀ U ⊆ T.val, U.card < t → t < (S ∪ U).card →
    A^(t-U.card) * (w U + 1) ≤ n^(t-U.card)

theorem row_between (ht : t ≤ k) (T : Face n k) (sub : U ⊆ T.val) (le : U.card ≤ t) :
    ∃ e : Face n t, U ⊆ e.val ∧ e.val ⊆ T.val := by
  have eq := interval_card (t := t) (⟨U,rfl⟩ : Face n U.card) T.val le sub
  rw [T.property] at eq
  obtain ⟨e,h⟩ := card_pos.mp (lt_of_lt_of_eq (Nat.choose_pos (Nat.sub_le_sub_right ht U.card)) eq.symm)
  exact ⟨e,(mem_filter.mp h).2⟩

theorem one_through (pack : IsPacking t B) (big : t ≤ U.card) : degree B U ≤ 1 := by
  obtain ⟨V,vu,v⟩ := exists_subset_card_eq big
  let e : Face n t := ⟨V,v⟩
  refine le_trans ?_ ((degree_le_delta B e).trans pack)
  exact card_le_card fun T h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,vu.trans (mem_filter.mp h).2⟩

theorem mandatory (ht : t ≤ k) (hs : S ∈ M) (no : ¬ S ⊆ U) (le : (S ∪ U).card ≤ t)
    (legalB : ∀ T ∈ B, S ⊆ T.val ∧ ∀ e : Face n t, e.val ⊆ T.val → e ∈ G)
    (pack : IsPacking t B) :
    degree B U + degree (owing M (G \ covered t B) U) U ≤ degree (owing M G U) U := by
  let V := (owing M G U).filter fun e => U ⊆ e.val
  let R := V ∩ covered t B
  have lift (T : Face n k) (h : T ∈ B.filter fun T => U ⊆ T.val) :
      ∃ e ∈ R, e.val ⊆ T.val := by
    obtain ⟨hb,tu⟩ := mem_filter.mp h
    obtain ⟨ts,ok⟩ := legalB T hb
    obtain ⟨e,sub,inc⟩ := row_between ht T (union_subset ts tu) le
    exact ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨ok e inc,S,hs,subset_union_left.trans sub,no⟩,subset_union_right.trans sub⟩,
      Thin.cover_mem.mpr ⟨T,hb,inc⟩⟩,inc⟩
  have bound : degree B U ≤ R.card := by
    choose e mem inc using lift
    apply card_le_card_of_injective (f := fun T => ⟨e T.val T.property,mem T.val T.property⟩)
    rintro ⟨T,hT⟩ ⟨W,hW⟩ a
    apply Subtype.ext
    have eq : e T hT = e W hW := congrArg Subtype.val a
    have atMost := (degree_le_delta B (e T hT)).trans pack
    exact card_le_one.mp atMost T (mem_filter.mpr ⟨(mem_filter.mp hT).1,inc T hT⟩)
      W (mem_filter.mpr ⟨(mem_filter.mp hW).1,by rw [eq]; exact inc W hW⟩)
  have sub : ((owing M (G \ covered t B) U).filter fun e => U ⊆ e.val) ⊆ V \ covered t B := by
    intro e he
    obtain ⟨h,inc⟩ := mem_filter.mp he
    obtain ⟨g,s⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp g).1,s⟩,inc⟩,
      (mem_sdiff.mp g).2⟩
  exact (Nat.add_le_add bound (card_le_card sub)).trans_eq (card_inter_add_card_sdiff _ _)

/-- A simultaneous update of all capacities after one legal link.
The budget for mandatory uses comes from the disappearing rows themselves. -/
theorem pay (ht : t ≤ k) (hs : S ∈ M) (cap : Capacity A M H G Q)
    (leg : ∀ T ∈ B, S ⊆ T.val ∧ ∀ e : Face n t, e.val ⊆ T.val → e ∈ G)
    (pack : IsPacking t B) (dj : Disjoint Q B)
    (safe : ∀ T ∈ B, Safe A t (weight M H G Q) S T) :
    Capacity A M (insert S H) (G \ covered t B) (Q ∪ B) := by
  intro U hu
  by_cases live : Live (insert S H) U
  case neg => simp [weight,live]
  have old : Live H U := fun T h => live T (mem_insert_of_mem h)
  have no := live S (mem_insert_self _ _)
  have dec : degree (owing M (G \ covered t B) U) U ≤ degree (owing M G U) U := by
    apply degree_mono
    intro e h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_sdiff.mp a).1,b⟩
  rw [weight,ite_eq_left live,degree_union dj]
  have prev := cap U hu
  rw [weight,ite_eq_left old] at prev
  by_cases le : (S ∪ U).card ≤ t
  · rw [Nat.add_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (mandatory ht hs no le leg pack) _)).trans prev
  by_cases pos : 0 < degree B U
  · obtain ⟨T,hT⟩ := card_pos.mp pos
    obtain ⟨hb,sub⟩ := mem_filter.mp hT
    have bound := safe T hb U sub hu (lt_of_not_ge le)
    rw [weight,ite_eq_left old] at bound
    have eq : degree B U = degree B (S ∪ U) := by
      unfold degree
      congr 1
      ext T
      simp only [mem_filter,union_subset_iff]
      exact ⟨fun h => ⟨h.1,(leg T h.1).1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    have atMost := one_through pack (lt_of_not_ge le).le
    exact (Nat.mul_le_mul_left _ (by omega : degree Q U + degree B U +
      degree (owing M (G \ covered t B) U) U ≤ degree Q U + degree (owing M G U) U + 1)).trans bound
  rw [Nat.eq_zero_of_not_pos pos,Nat.add_zero]
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left dec _)).trans prev

end
end Designs.Link
