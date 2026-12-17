module

public import OrdinaryDesigns.Exchange

@[expose] public section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n t k r l A m : ℕ} {G : Family n t} {S : Finset (Fin n)}
  {M H : Finset (Finset (Fin n))} {Q F B : Family n k} {D : Family n l}
  {x x' : Lists n k t m} {y : Lists n l r m}

/-- List rows inspected after processing H. -/
def used (t : ℕ) (H : Finset (Finset (Fin n))) : Family n t :=
  univ.filter fun e => ¬ Live H e.val

def pool (H : Finset (Finset (Fin n))) (x : Lists n k t m) :=
  Request.available (used t H) x

theorem enlarge (H : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (x : Lists n k t m) : pool H x ⊆ pool (insert S H) x := by
  apply Request.available_mono
  intro e h
  exact mem_filter.mpr ⟨mem_univ _,fun a => (mem_filter.mp h).2
    (fun T hT => a _ (mem_insert_of_mem hT))⟩

theorem old_pool (ht : S.card+r = t) (hl : S.card+l = k)
    (x : Lists n k t m) (y : Lists n l r m) (H : Finset (Finset (Fin n))) :
    pool H x ⊆ pool (insert S H) (give ht hl H x y) := by
  refine Subset.trans ?_ (enlarge H S _)
  intro T h
  obtain ⟨e,he,a⟩ := mem_biUnion.mp h
  obtain ⟨i,hi,eq⟩ := mem_image.mp a
  have no : ¬ (S ⊆ e.val ∧ Live H e.val) := fun h => (mem_filter.mp he).2 h.2
  exact mem_biUnion.mpr ⟨e,he,mem_image.mpr ⟨i,hi,by simp only [give,dite_eq_right no,eq]⟩⟩

theorem new_pool (ht : S.card+r = t) (hl : S.card+l = k)
    (surv : ∀ e ∈ G, Live H e.val)
    (inc : D ⊆ seen y) (eq : ∀ u, degree D u.val = loadOf (through r S G) u) :
    extendBy k S D ⊆ pool (insert S H) (give ht hl H x y) := by
  intro T h
  obtain ⟨V,hV,a⟩ := (mem_filter.mp h).2
  obtain ⟨u,_,b⟩ := mem_biUnion.mp (inc hV)
  obtain ⟨i,hi,c⟩ := mem_image.mp b
  have sub : u.val ⊆ V.val := c ▸ (y u i).property
  obtain ⟨e,he,z⟩ := (mem_filter.mp (rows_present eq hV u sub)).2
  have live := surv e he
  have hit : e ∈ used t (insert S H) := mem_filter.mpr ⟨mem_univ _,fun f =>
    f S (mem_insert_self _ _) (subset_union_left.trans z.symm.subset)⟩
  have d : Disjoint S (y u i).val.val := by rw [c]; exact separate hl a
  refine mem_biUnion.mpr ⟨e,hit,mem_image.mpr ⟨i,hi,Subtype.ext ?_⟩⟩
  rw [give_hit ht hl (show matched H S e u from ⟨z,live⟩) i d,c,a]

structure State (A : ℕ) (M H : Finset (Finset (Fin n))) (G : Family n t) (F : Family n k)
    (x : Lists n k t m) (Q : Family n k) : Prop where
  legalQ : Q ⊆ legal G F
  use : Q ⊆ pool H x
  pack : IsPacking t Q
  surv : ∀ e ∈ G \ covered t Q, Live H e.val
  cap : Capacity A M H (G \ covered t Q) Q

theorem union_cover (t : ℕ) (Q B : Family n k) :
    covered t (Q ∪ B) = covered t Q ∪ covered t B := by
  ext e
  rw [mem_union,Thin.cover_mem,Thin.cover_mem,Thin.cover_mem]
  simp only [mem_union]
  grind

theorem State.add (hk : t ≤ k) (hs : S ∈ M) (h : State A M H G F x Q)
    (old : pool H x ⊆ pool (insert S H) x')
    (b : Cover A (weight M H (G \ covered t Q) Q) S (G \ covered t Q)
      F (pool (insert S H) x') B) : State A M (insert S H) G F x' (Q ∪ B) := by
  have dj : Disjoint Q B := by
    apply disjoint_left.mpr
    intro T a c
    let e := Sampling.root hk T
    have ue := Sampling.incident hk T
    exact (mem_sdiff.mp ((mem_filter.mp (b.leg c)).2.2 e ue)).2
      (Thin.cover_mem.mpr ⟨T,a,ue⟩)
  have lg : B ⊆ legal G F := by
    intro T ht
    obtain ⟨z,f,p⟩ := mem_filter.mp (b.leg ht)
    exact mem_filter.mpr ⟨z,f,fun e he => (mem_sdiff.mp (p e he)).1⟩
  have rest : G \ covered t (Q ∪ B) = (G \ covered t Q) \ covered t B := by
    rw [union_cover]
    ext
    simp [and_assoc]
  refine ⟨union_subset h.legalQ lg,union_subset (h.use.trans old) b.use,?_,?_,?_⟩
  · apply Finset.sup_le
    intro e _
    rw [degree_union dj]
    by_cases a : 0 < degree B e.val
    · have live := Repair.legal_rows b.leg (mem_filter.mpr ⟨mem_univ e,a⟩)
      have no : ¬ 0 < degree Q e.val := fun p =>
        (mem_sdiff.mp live).2 (mem_filter.mpr ⟨mem_univ _,p⟩)
      rw [Nat.eq_zero_of_not_pos no,Nat.zero_add]
      exact (degree_le_delta B e).trans b.pack
    rw [Nat.eq_zero_of_not_pos a,Nat.add_zero]
    exact (degree_le_delta Q e).trans h.pack
  · rw [rest]
    intro e he T hT
    obtain ⟨live,no⟩ := mem_sdiff.mp he
    rcases mem_insert.mp hT with rfl | a
    · exact fun s => no (b.done _ live s)
    exact h.surv _ live T a
  rw [rest]
  exact pay hk hs h.cap (fun T ht => ⟨b.root _ ht,(mem_filter.mp (b.leg ht)).2.2⟩) b.pack dj b.safe

theorem State.skip (hk : t ≤ k) (hs : S ∈ M) (h : State A M H G F x Q)
    (no : ¬ ∃ e ∈ G \ covered t Q, S ⊆ e.val) : State A M (insert S H) G F x Q := by
  rw [← union_empty Q]
  have h' : State A M (insert S H) G F x (Q ∪ ∅) := by
    exact h.add hk hs (enlarge _ _ _) ⟨empty_subset _,empty_subset _,by simp [IsPacking],
      by simp,by simp,fun e he inc => False.elim (no ⟨e,he,inc⟩)⟩
  exact h'

end
end Designs.Link
