module

public import OrdinaryDesigns.PadLists

@[expose] public section
namespace Designs.Pad
open Finset Residual
open scoped Classical
noncomputable section

variable {n z k t L : ℕ} {P F : Family n k} {D : Family z k}
  {V : Family n t}

theorem restrict_le (h : n ≤ z) (D : Family z k) (U : Face n t) :
    degree (restrict h D) U.val ≤ degree D (up h t U).val := by
  rw [← degree_up h]
  apply degree_mono
  intro T ht
  obtain ⟨S,hs,rfl⟩ := mem_map.mp ht
  exact (mem_filter.mp hs).2

theorem lost_rows (h : n ≤ z) (ht : 1 ≤ t) (hk : t ≤ k) (pack : IsPacking t D) :
    delta (t-1) (restrict h (covered t (lostBlocks h D))) ≤ (z-n)*(d k t+1) := by
  apply Finset.sup_le
  intro S _
  have cnt := (restrict_le h (covered t (lostBlocks h D)) S).trans
    (covered_degree_le (t := t) _ (up h _ S) (Nat.sub_le _ _))
  have eq : Designs.L k t (t-1) = d k t + 1 := by
    unfold Designs.L d
    rw [show t - (t-1) = 1 by omega,Nat.choose_one_right]
    omega
  rw [eq] at cnt
  exact cnt.trans (Nat.mul_le_mul_right _ (lost_degree h ht pack S))

theorem missed (h : n ≤ z)
    (exactly : ∀ e : Face z t, degree D e.val = remaining 1 (P.map (up h k)) e) :
    holes V (restrict h D) ⊆ covered t P ∪ restrict h (covered t (lostBlocks h D)) := by
  intro e he
  by_cases hp : 0 < degree P e.val
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
  have full := exactly (up h t e)
  rw [remaining,degree_up, Nat.eq_zero_of_not_pos hp,Nat.sub_zero] at full
  obtain ⟨T,hT⟩ := card_pos.mp (show 0 < degree D (up h t e).val by omega)
  obtain ⟨hd,inc⟩ := mem_filter.mp hT
  by_cases sub : T.val ⊆ old h
  · obtain ⟨U,rfl⟩ := (old_face h).mp sub
    have pos : 0 < degree (restrict h D) e.val := card_pos.mpr
      ⟨U,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,(up_subset h).mp inc⟩⟩
    exact ((mem_sdiff.mp he).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,pos⟩))).elim
  have lost : 0 < degree (lostBlocks h D) (up h t e).val :=
    card_pos.mpr ⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨hd,sub⟩,inc⟩⟩
  exact mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,lost⟩⟩)

theorem restrict_fill (h : n ≤ z) (ht : 1 ≤ t) (hk : t ≤ k)
    (room : 2*L*((z-n)*(d k t+1)) ≤ n)
    (small : 2*L * delta (t-1) (covered t P) ≤ n)
    (serve : ∀ e ∈ V, degree P e.val = 1)
    {X : Family n k} {Y : Family z k}
    (coupled : ∀ T, up h k T ∈ Y → T ∈ X)
    (fill : Fill (remaining (t := t) 1 (P.map (up h k))) (F.map (up h k)) Y) :
    Near L V F X := by
  obtain ⟨R,clean,sub,exactly⟩ := fill
  have pack : IsPacking t R := Finset.sup_le fun e _ => (exactly e).le.trans (Nat.sub_le _ _)
  refine ⟨restrict h R,?_,?_,?_,?_,?_⟩
  · exact disjoint_left.mpr fun T hT f => disjoint_left.mp clean
      (mem_filter.mp hT).2 (mem_map.mpr ⟨T,f,rfl⟩)
  · exact fun T hT => coupled T (sub (mem_filter.mp hT).2)
  · exact Finset.sup_le fun e _ => (restrict_le h _ e).trans
      ((degree_le_delta R (up h t e)).trans pack)
  · intro e he
    apply Nat.eq_zero_of_le_zero
    apply (restrict_le h _ e).trans
    rw [exactly,remaining,degree_up,serve e he,Nat.sub_self]
  have loss := (Nat.mul_le_mul_left (2*L) (lost_rows h ht hk pack)).trans room
  have le : delta (t-1) (holes V (restrict h R)) ≤
      delta (t-1) (covered t P ∪ restrict h (covered t (lostBlocks h R))) :=
    Finset.sup_le fun e _ => (degree_mono (missed h exactly) _).trans (degree_le_delta _ e)
  exact (Nat.mul_le_mul_left L le).trans (combine_sparse small loss)

end
end Designs.Pad
