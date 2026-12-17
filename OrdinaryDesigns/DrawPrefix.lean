module

public import OrdinaryDesigns.Shuffle

@[expose] public section
namespace Designs.Draw
open Finset
noncomputable section

variable {n k t m : ℕ} {F : Family n k} {T : Face n k} {x w : History n k}

/-- Raw positions count draws with replacement. This set removes forbidden
blocks and repetitions before taking its cardinal to obtain a rank. -/
def through (F : Family n k) (x : History n k) (j : ℕ) := H x j \ F

theorem through_mono (F : Family n k) (x : History n k) {i j : ℕ} (h : i ≤ j) :
    through F x i ⊆ through F x j := sdiff_subset_sdiff (H_mono _ h) (Subset.refl _)

theorem through_old (h : T ∈ F) (x : History n k) (j : ℕ) :
    through F (T :: x) (j+1) = through F x j := by
  ext U
  by_cases e : U = T <;> simp [through,H,h,e]

theorem through_new (h : T ∉ F) (x : History n k) (j : ℕ) :
    through F (T :: x) (j+1) = insert T (through (insert T F) x j) := by
  ext U
  by_cases e : U = T <;> simp [through,H,h,e]

/-- The observed blocks are precisely a prefix of w. Replaying the same
tape with only that prefix reproduces every draw through the specified cut. -/
theorem replay (hw : w ∈ orders F) (x : History n k) (j : ℕ) :
    let r := (through F (shuffle F x w).1 j).card
    r ≤ w.length ∧ H w r = through F (shuffle F x w).1 j ∧
      (shuffle F x (w.take r)).1.take j = (shuffle F x w).1.take j := by
  induction x generalizing w F j with
  | nil => simp [shuffle,through,H]
  | cons U x ih =>
    cases j with
    | zero => simp [through,H]
    | succ j =>
      by_cases hu : U ∈ F
      · simp only [shuffle,hu,ite_true,through_old hu,List.take_succ_cons,List.cons.injEq,
          true_and]
        exact ih hw j
      obtain ⟨T,v,rfl⟩ := front hw hu
      obtain ⟨ht,hv⟩ := cons_order.mp hw
      have no : T ∉ through (insert T F) (shuffle (insert T F) x v).1 j :=
        fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
      simp only [shuffle,hu,ite_false,through_new ht,card_insert_of_notMem no,
        List.length_cons, Nat.succ_le_succ_iff,List.take_succ_cons,List.cons.injEq,true_and]
      obtain ⟨le,eq,rep⟩ := ih hv j
      refine ⟨le,?_,?_⟩
      · unfold H
        rw [List.take_succ_cons,List.toFinset_cons]
        exact congrArg (insert T) eq
      exact rep

theorem one_more (F : Family n k) (x : History n k) (j : ℕ) :
    (through F x (j+1)).card ≤ (through F x j).card + 1 := by
  by_cases h : j < x.length
  · have sub : through F x (j+1) ⊆ insert x[j] (through F x j) := by
      intro V hv
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
      rw [H,List.take_succ_eq_append_getElem h,List.mem_toFinset,List.mem_append,
        List.mem_singleton] at ha
      exact ha.elim (fun hh => mem_insert_of_mem (mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh,hb⟩))
        (fun he => mem_insert.mpr (Or.inl he))
    exact (card_le_card sub).trans (card_insert_le _ _)
  have le := le_of_not_gt h
  simp [through,H,List.take_of_length_le le,List.take_of_length_le (le.trans (Nat.le_succ j))]

theorem early (hw : w ∈ orders F) {v j : ℕ}
    (before : ∀ i < j, ¬ MinDegree t v (through F (shuffle F x w).1 i))
    (r : ℕ) (hr : r < (through F (shuffle F x w).1 j).card) : ¬ MinDegree t v (H w r) := by
  cases j with
  | zero => simp [through,H] at hr
  | succ j =>
    have le := Nat.le_of_lt_succ (hr.trans_le (one_more F _ _))
    have sub := H_mono w le
    rw [(replay hw x j).2.1] at sub
    exact fun h => before j (Nat.lt_succ_self _) fun e => (h e).trans (degree_mono sub _)

/-- All words of independent uniform draws of the given length. -/
def words (n k : ℕ) : ℕ → Finset (History n k)
  | 0 => {[]}
  | d+1 => ((univ : Family n k) ×ˢ words n k d).image fun z => z.1 :: z.2

theorem mem_words : x ∈ words n k m ↔ x.length = m := by
  induction m generalizing x with
  | zero => simp [words]
  | succ m ih =>
    cases x <;> simp [words,ih]

theorem shuffle_bij (F : Family n k) (m : ℕ) :
    let W := words n k m ×ˢ orders F
    Set.BijOn (fun z : History n k × History n k => shuffle F z.1 z.2) W W := by
  intro W
  have mp : Set.MapsTo (fun z : History n k × History n k => shuffle F z.1 z.2) W W := by
    intro z hz
    obtain ⟨hx,hw⟩ := mem_product.mp hz
    obtain ⟨size,ok⟩ := preserves hw z.1
    exact mem_product.mpr ⟨mem_words.mpr (size.trans (mem_words.mp hx)),ok⟩
  have inj : Set.InjOn (fun z : History n k × History n k => shuffle F z.1 z.2) W := by
    intro z hz y hy eq
    obtain ⟨hx,hw⟩ := mem_product.mp hz
    obtain ⟨hx',hw'⟩ := mem_product.mp hy
    obtain ⟨e1,e2⟩ := recover hw hw' ((mem_words.mp hx).trans (mem_words.mp hx').symm) eq
    exact Prod.ext e1 e2
  exact ⟨mp,inj,surjOn_of_injOn_of_card_le _ mp inj le_rfl⟩

end
end Designs.Draw
