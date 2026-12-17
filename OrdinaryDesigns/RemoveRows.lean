module

public import OrdinaryDesigns.TileAssembly

@[expose] public section
namespace Designs.Reserve
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n k t D : ℕ} {G V W R P : Family n t} {X Y F : Family n k}
  {g : Face n t → ℕ}

theorem lost_le (S : Finset (Fin n)) (R : Family n t) :
    (univ.filter fun x : Fin n => x ∉ S ∧ insert x S ∈ R.image Subtype.val).card ≤
      delta (t-1) R := by
  by_cases eq : S.card = t-1
  · let s : Face n (t-1) := ⟨S,eq⟩
    refine le_trans ?_ (degree_le_delta R s)
    let E := R.filter fun e => S ⊆ e.val
    refine le_trans ?_ (card_image_le (s := E) (f := Subtype.val))
    apply card_le_card_of_injOn (fun x => insert x S)
    · intro x hx
      obtain ⟨e,he,h⟩ := mem_image.mp (mem_filter.mp hx).2.2
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,h.symm ▸ subset_insert _ _⟩,h⟩
    intro x hx y _ h
    change insert x S = insert y S at h
    exact (mem_insert.mp (show x ∈ insert y S by rw [← h]; exact mem_insert_self _ _)).resolve_right
      (mem_filter.mp hx).2.1
  have zero : (univ.filter fun x : Fin n => x ∉ S ∧ insert x S ∈ R.image Subtype.val) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨_,no,h⟩ := mem_filter.mp hx
    obtain ⟨e,_,h⟩ := mem_image.mp h
    have size := congrArg card h
    rw [e.property,card_insert_of_notMem no] at size
    omega
  rw [zero]
  exact Nat.zero_le _

/-- Removing sparse top rows preserves the extension bound at all lower faces. -/
theorem dense_remove (ht : 1 ≤ t) (host : Dense (2*D) G)
    (small : 2*D*delta (t-1) R ≤ n) : Dense D (G \ R) := by
  obtain ⟨C,zero,down,rows,ext⟩ := host
  let H := C \ R.image Subtype.val
  have low (S : Finset (Fin n)) (h : S.card < t) : S ∉ R.image Subtype.val := by
    intro a
    obtain ⟨e,_,rfl⟩ := mem_image.mp a
    rw [e.property] at h
    exact Nat.lt_irrefl _ h
  refine ⟨H,mem_sdiff.mpr ⟨zero,low ∅ (by simpa)⟩,?_,?_,?_⟩
  · intro U hu
    obtain ⟨u,out⟩ := mem_sdiff.mp hu
    refine ⟨(down U u).1,fun S hs => ?_⟩
    by_cases h : S = U
    · exact h.symm ▸ hu
    exact mem_sdiff.mpr ⟨(down U u).2 _ hs,low S
      ((card_lt_card ⟨hs,fun hu => h (Subset.antisymm hs hu)⟩).trans_le (down U u).1)⟩
  · intro e
    have h : e.val ∈ R.image Subtype.val ↔ e ∈ R :=
      ⟨fun h => by
        obtain ⟨f,hf,a⟩ := mem_image.mp h
        exact (show f = e from Subtype.ext a) ▸ hf,fun h => mem_image_of_mem _ h⟩
    simp only [H,mem_sdiff,h,rows]
  intro U hu _top
  let B := univ.filter fun x : Fin n => x ∈ U ∨ insert x U ∉ C
  let L := univ.filter fun x : Fin n => x ∉ U ∧ insert x U ∈ R.image Subtype.val
  have cover : (univ.filter fun x : Fin n => x ∈ U ∨ insert x U ∉ H) ⊆ B ∪ L := by
    intro x hx
    by_cases b : x ∈ B
    · exact mem_union_left _ b
    have no : ¬(x ∈ U ∨ insert x U ∉ C) := fun h => b (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨out,p⟩ := not_or.mp no
    have bad := (mem_filter.mp hx).2.resolve_left out
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,out,
      by_contra fun h => bad (mem_sdiff.mpr ⟨not_not.mp p,h⟩)⟩)
  have a : 2*D*B.card ≤ n := ext U (mem_sdiff.mp hu).1 _top
  have b : 2*D*L.card ≤ n := (Nat.mul_le_mul_left _ (lost_le U R)).trans small
  apply (Nat.mul_le_mul_left D ((card_le_card cover).trans (card_union_le _ _))).trans
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at a b
  omega

theorem chain (ht : t ≤ k) (one : ∀ e, g e ≤ 1)
    (h : Partial g (loadOf G) F X) (s : Partial (loadOf G) (loadOf W) F Y) :
    Partial g (loadOf W) F (X ∪ Y) := by
  let U := univ.filter fun e => g e = 1
  have eq : g = loadOf U := by
    funext e
    have := one e
    simp only [loadOf,U,mem_filter,mem_univ,true_and]
    split <;> omega
  rw [eq] at h ⊢
  rw [union_comm]
  exact Repair.combine ht h s

theorem absorbs_mono (h : Absorbs R P F X) (s : X ⊆ Y) : Absorbs R P F Y :=
  ⟨h.sub,fun U u d => fill_mono s (h.fill U u d)⟩

theorem pilot_mono {C : ℕ} (s : X ⊆ Y) (h : Pilot D C g F X) : Pilot D C g F Y := by
  obtain ⟨R,P,G,a,d,b,⟨Q,f,q,e⟩,m⟩ := h
  exact ⟨R,P,G,absorbs_mono a s,d,b,⟨Q,f,q.trans s,e⟩,m⟩

end
end Designs.Reserve
