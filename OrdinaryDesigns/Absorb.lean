module

public import OrdinaryDesigns.Cheap

@[expose] public section
namespace Designs.Residual
open Finset Extension
open scoped Classical
noncomputable section

variable {n k t J C : ℕ} {P R W : Family n t} {F X Q : Family n k} {g : Face n t → ℕ}


/-- Zero-one demand on the specified row set. -/
def loadOf (W : Family n t) (e : Face n t) := if e ∈ W then 1 else 0

/-- A packing already available in X that leaves exactly h unpaid. -/
def Partial (g h : Face n t → ℕ) (F X : Family n k) :=
  ∃ D : Family n k, Disjoint D F ∧ D ⊆ X ∧ ∀ e, degree D e.val + h e = g e

theorem Partial.divisible {h : Face n t → ℕ}
    (s : Partial g h F X) (div : Divisible k g) : Divisible k h := by
  obtain ⟨D,_,_,eq⟩ := s
  have le (e) : degree D e.val ≤ g e := by rw [← eq]; omega
  have d : debit g D = h := by
    funext e
    rw [debit,← eq,Nat.add_sub_cancel_left]
  exact d ▸ debit_divisible div le

theorem Partial.combine {h : Face n t → ℕ} {Y : Family n k} (ht : t ≤ k)
    (one : ∀ e, g e ≤ 1) (s : Partial g h F X) (fin : Fill h F Y) :
    Fill g F (X ∪ Y) := by
  obtain ⟨D,clean,sub,eq⟩ := s
  obtain ⟨B,good,inc,sat⟩ := fin
  have disj : Disjoint D B := by
    apply disjoint_left.mpr
    intro T hd hb
    let e := Sampling.root ht T
    have a : 0 < degree D e.val := card_pos.mpr
      ⟨T,mem_filter.mpr ⟨hd,Sampling.incident ht T⟩⟩
    have b : 0 < degree B e.val := card_pos.mpr
      ⟨T,mem_filter.mpr ⟨hb,Sampling.incident ht T⟩⟩
    have := eq e
    have := one e
    rw [sat] at b
    omega
  refine ⟨D ∪ B,disjoint_union_left.mpr ⟨clean,good⟩,union_subset_union sub inc,?_⟩
  intro e
  rw [degree_union disj,sat,eq]

/-- Part (b) of the reserve proposition. X already contains the reserve blocks. -/
structure Absorbs (R P : Family n t) (F X : Family n k) : Prop where
  sub : P ⊆ R
  fill : ∀ U ⊆ P, Divisible k (loadOf (R \ U)) → Fill (loadOf (R \ U)) F X

theorem debit_extension (dj : Disjoint W R) (inc : P ⊆ R) (ext : Routed P W F Q) :
    ∃ U ⊆ P, Partial (loadOf (R ∪ W)) (loadOf (R \ U)) F Q := by
  let U := P ∩ covered t Q
  refine ⟨U,inter_subset_left,Q,ext.fresh,Subset.refl _,?_⟩
  intro e
  by_cases w : e ∈ W
  · have no : e ∉ R := disjoint_left.mp dj w
    simp [loadOf,ext.serve e w,w,no]
  by_cases hit : 0 < degree Q e.val
  · have eq : degree Q e.val = 1 := le_antisymm
      ((degree_le_delta Q e).trans ext.pack) hit
    obtain ⟨B,hb⟩ := card_pos.mp hit
    obtain ⟨h,sub⟩ := mem_filter.mp hb
    obtain ⟨f,hf,tr⟩ := ext.trace _ h
    have p : e ∈ P := (tr.2 e sub).resolve_left (fun e' => w (e'.symm ▸ hf))
    have u : e ∈ U := mem_inter.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
    simp [loadOf,eq,inc p,u]
  have z : degree Q e.val = 0 := by omega
  have no : e ∉ U := fun h => hit (mem_filter.mp (mem_inter.mp h).2).2
  simp [loadOf,w,no,z]

theorem absorb (ht : t ≤ k) (one : ∀ e, g e ≤ 1) (div : Divisible k g)
    (reserve : Absorbs R P F X) (dj : Disjoint W R)
    (first : Partial g (loadOf (R ∪ W)) F X) (ext : Routed P W F Q) :
    Fill g F (X ∪ Q) := by
  obtain ⟨U,sub,step⟩ := debit_extension dj reserve.sub ext
  have ready := reserve.fill U sub (step.divisible (first.divisible div))
  have last := step.combine ht (fun e => by unfold loadOf; split <;> omega) ready
  exact fill_mono (union_subset subset_union_left (union_subset subset_union_right
    subset_union_left)) (first.combine ht one last)

end
end Designs.Residual
