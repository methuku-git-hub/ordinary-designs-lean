module

public import OrdinaryDesigns.Choices

@[expose] public section
namespace Designs.Request
open Finset
open scoped Classical
noncomputable section

variable {n k t A m : ℕ} {V W : Family n t} {Q F : Family n k} {e : Face n t} {T : Face n k}

theorem insert_degree {j : ℕ} {D : Family n j} {U : Face n j} (hu : U ∉ D)
    (S : Finset (Fin n)) :
    degree (insert U D) S = degree D S + if S ⊆ U.val then 1 else 0 := by
  unfold degree
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hu (mem_filter.mp h).1)]
  simp

theorem budget_insert (ev : e ∈ V) (ew : e ∉ W) (et : e.val ⊆ T.val) (fresh : T ∉ Q)
    (cap : Budget A V (V \ W) Q) (ok : Safe A V (V \ W) Q e T) :
    Budget A V (V \ insert e W) (insert T Q) := by
  have decomp : V \ W = insert e (V \ insert e W) := by
    ext f
    by_cases eq : f = e <;> simp [eq,ev,ew]
  have no : e ∉ V \ insert e W := by simp
  intro S hs
  by_cases h : S ⊆ T.val ∧ ¬ S ⊆ e.val
  · have b := ok S h.1 hs.le h.2
    unfold Fits load at b
    rw [decomp,insert_degree no,ite_eq_right h.2,add_zero] at b
    rw [load,insert_degree fresh,ite_eq_left h.1,← Nat.add_assoc]
    exact b
  have eq : (S ⊆ T.val) ↔ (S ⊆ e.val) :=
    ⟨fun s => Classical.byContradiction (fun a => h ⟨s,a⟩),fun s => s.trans et⟩
  have b := cap S hs
  rw [load,decomp,insert_degree no] at b
  simp only [load,insert_degree fresh,eq]
  rw [← Nat.add_assoc,Nat.add_right_comm _ (degree Q S),
    Nat.add_assoc (degree V S)]
  exact b

def available (W : Family n t) (x : Lists n k t m) : Family n k :=
  W.biUnion fun f => univ.image fun j => (x f j).val

theorem available_mono (x : Lists n k t m) {U : Family n t} (h : W ⊆ U) :
    available W x ⊆ available U x := by
  intro T ht
  obtain ⟨f,hf,hh⟩ := mem_biUnion.mp ht
  exact mem_biUnion.mpr ⟨f,h hf,hh⟩

/-- The packing uses only the lists at roots already served. -/
structure State (A : ℕ) (V W : Family n t) (F : Family n k)
    (x : Lists n k t m) (Q : Family n k) : Prop where
  clean : Disjoint Q F
  present : Q ⊆ available W x
  pack : IsPacking t Q
  root : ∀ f ∈ V, degree Q f.val = if f ∈ W then 1 else 0
  cap : Budget A V (V \ W) Q

theorem extend {x : Lists n k t m} (s : State A V W F x Q) (ev : e ∈ V) (ew : e ∉ W)
    (j : Fin m) (good : x e j ∉ bad A V (V \ W) Q F e) :
    State A V (insert e W) F x (insert (x e j).val Q) := by
  let T := (x e j).val
  have et : e.val ⊆ T.val := (x e j).property
  have safe : Safe A V (V \ W) Q e T := Classical.byContradiction fun h =>
    good (mem_filter.mpr ⟨mem_univ _,Or.inr h⟩)
  have tf : T ∉ F := fun h => good (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩)
  have de : degree Q e.val = 0 := by simpa [ew] using s.root e ev
  have fresh : T ∉ Q := by
    intro h
    exact de.not_gt (card_pos.mpr ⟨T,mem_filter.mpr ⟨h,et⟩⟩)
  have avoid (f : Face n t) (ne : f ≠ e) (sub : f.val ⊆ T.val) :
      f ∉ V ∧ degree Q f.val = 0 := by
    have ns : ¬ f.val ⊆ e.val := fun h => ne (Subtype.ext
      (eq_of_subset_of_card_le h (e.property.trans f.property.symm).le))
    have h := safe f.val sub f.property.le ns
    simp only [Fits,f.property,Nat.sub_self,pow_zero,one_mul,load] at h
    refine ⟨fun hf => ?_,by omega⟩
    have pos : 0 < degree V f.val :=
      card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,Subset.refl _⟩⟩
    omega
  refine ⟨disjoint_insert_left.mpr ⟨tf,s.clean⟩,?_,?_,?_,
    budget_insert ev ew et fresh s.cap safe⟩
  · exact insert_subset (mem_biUnion.mpr ⟨e,mem_insert_self _ _,
      mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩)
      (s.present.trans (available_mono x (subset_insert _ _)))
  · apply Finset.sup_le
    intro f _
    rw [insert_degree fresh]
    split
    · rename_i sub
      by_cases eq : f = e
      · rw [eq,de]
      rw [(avoid f eq sub).2]
    rw [add_zero]
    exact (degree_le_delta Q f).trans s.pack
  intro f hf
  rw [insert_degree fresh]
  by_cases eq : f = e
  · simp [eq,de,et]
  have no : ¬ f.val ⊆ T.val := fun h => (avoid f eq h).1 hf
  rw [ite_eq_right no,add_zero,s.root f hf]
  simp [eq]

end
end Designs.Request
