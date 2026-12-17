module

public import OrdinaryDesigns.ProfileWalk
public import OrdinaryDesigns.Padding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Signed
open Finset Pad
open scoped Classical
noncomputable section

variable {n N t k m : ℕ} {h : n ≤ N} {U : Finset (Fin n)} {c : Face n t → ℕ}
  {V W : Family n t}

/-- Allocate private points in disjoint groups of size k-t. -/
structure Stock (h : n ≤ N) (k t m : ℕ) where
  new : Face n t × Fin m → Finset (Fin N)
  outside : ∀ a, Disjoint (new a) (old h)
  separate : ∀ a b, a ≠ b → Disjoint (new a) (new b)
  size : ∀ a, (new a).card = k-t

theorem allocate (n k t m : ℕ) : ∃ N, ∃ h : n ≤ N, Nonempty (Stock h k t m) := by
  let A := Face n t × Fin m
  let J := A × Fin (k-t)
  let N := n + Fintype.card J
  have h : n ≤ N := Nat.le_add_right _ _
  let f (a : J) : Fin N := Fin.natAdd n (Fintype.equivFin J a)
  have inj : Function.Injective f := by
    intro a b eq
    apply (Fintype.equivFin J).injective
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val eq : n + (Fintype.equivFin J a).val =
      n + (Fintype.equivFin J b).val)
  let g (a : A) : Fin (k-t) ↪ Fin N :=
    ⟨fun i => f (a,i),fun _ _ eq => congrArg Prod.snd (inj eq)⟩
  refine ⟨N,h,⟨⟨fun a => univ.map (g a),?_,?_,?_⟩⟩⟩
  · intro a
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨i,_,rfl⟩ := mem_map.mp u
    obtain ⟨j,_,eq⟩ := mem_map.mp v
    have z : j.val = n + (Fintype.equivFin J (a,i)).val := congrArg Fin.val eq
    omega
  · intro a b ne
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨i,_,rfl⟩ := mem_map.mp u
    obtain ⟨j,_,eq⟩ := mem_map.mp v
    exact ne (congrArg Prod.fst (inj eq.symm))
  intro a
  rw [card_map,card_univ,Fintype.card_fin]

namespace Stock
variable (s : Stock h k t m) (hk : t ≤ k)

def privateBlock (s : Stock h k t m) (hk : t ≤ k) (a : Face n t × Fin m) : Face N k :=
  ⟨(up h t a.1).val ∪ s.new a,by
    rw [card_union_of_disjoint ((s.outside a).symm.mono_left (up_old h _)),
      (up h t a.1).property,s.size,Nat.add_sub_of_le hk]⟩

def spare (s : Stock h k t m) (hk : t ≤ k) (a : Face n t × Fin m) :=
  (covered t {s.privateBlock hk a}).erase (up h t a.1)

theorem meets_old (a : Face n t × Fin m) :
    (s.privateBlock hk a).val ∩ old h = (up h t a.1).val := by
  change ((up h t a.1).val ∪ s.new a) ∩ _ = _
  rw [union_inter_distrib_right,inter_eq_left.mpr (up_old h _),
    disjoint_iff_inter_eq_empty.mp (s.outside a),union_empty]

theorem clean (a : Face n t × Fin m) {e : Face N t} (mem : e ∈ s.spare hk a) :
    ∃ x ∈ e.val, x ∈ s.new a := by
  obtain ⟨ne,r⟩ := mem_erase.mp mem
  have sub : e.val ⊆ (up h t a.1).val ∪ s.new a := by
    simpa only [Thin.cover_mem,mem_singleton,exists_eq_left,privateBlock] using r
  by_contra! no
  have inc : e.val ⊆ (up h t a.1).val := fun x hx =>
    (mem_union.mp (sub hx)).resolve_right (no x hx)
  exact ne (Subtype.ext (eq_of_subset_of_card_le inc
    ((up h t a.1).property.trans e.property.symm).le))

theorem spare_old (a : Face n t × Fin m) (W : Family n t) :
    Disjoint (s.spare hk a) (W.map (up h t)) := by
  apply disjoint_left.mpr
  intro e mem eW
  obtain ⟨x,hx,u⟩ := s.clean hk a mem
  obtain ⟨e,_,rfl⟩ := mem_map.mp eW
  exact disjoint_left.mp (s.outside a) u (up_old h _ hx)

theorem spare_apart (a b : Face n t × Fin m) (ne : a ≠ b) :
    Disjoint (s.spare hk a) (s.spare hk b) := by
  apply disjoint_left.mpr
  intro e ha hb
  obtain ⟨x,hx,u⟩ := s.clean hk a ha
  have sub : e.val ⊆ (up h t b.1).val ∪ s.new b := by
    simpa only [Thin.cover_mem,mem_singleton,exists_eq_left,privateBlock] using (mem_erase.mp hb).2
  rcases mem_union.mp (sub hx) with v | v
  · exact disjoint_left.mp (s.outside a) u (up_old h _ v)
  exact disjoint_left.mp (s.separate a b ne) u v

theorem old_trace (B : Face n k) :
    covered t {up h k B} = (covered t {B}).map (up h t) := by
  ext e
  simp only [Thin.cover_mem,mem_singleton,exists_eq_left]
  constructor
  · intro inc
    obtain ⟨u,rfl⟩ := (old_face h).mp (inc.trans (up_old h _))
    exact mem_map.mpr ⟨u,Thin.cover_mem.mpr ⟨B,mem_singleton_self _,(up_subset h).mp inc⟩,rfl⟩
  intro he
  obtain ⟨u,hu,rfl⟩ := mem_map.mp he
  exact (up_subset h).mpr (by simpa [Thin.cover_mem] using hu)

end Stock

end
end Designs.Signed
