module

public import OrdinaryDesigns.TestStages
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Fourier Signed Cut Pattern
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

variable {i : Pick n t} {F : Face n t → Site n} {y : Face n t}

theorem ValidPick.last (ok : ValidPick G k (width k t) i) (s : S.card ≤ t) :
    finish S i ∈ completions G ((stage i.1.val S i.2.1).card + (k+t))
      (stage i.1.val S i.2.1) := by
  have q := ok.2 (stage i.1.val S i.2.1)
  rw [finalOptions,ite_eq_left (stage_width i.1.property s ok.1)] at q
  exact q

theorem ValidPick.inside (ok : ValidPick G k (width k t) i) (s : S.card ≤ t) :
    stage i.1.val S i.2.1 ⊆ finish S i :=
  (mem_completions.mp (ok.last s)).2.1

theorem ValidPick.size (ok : ValidPick G k (width k t) i) (s : S.card ≤ t) :
    S ⊆ finish S i ∧ (finish S i).card ≤ width k t :=
  ⟨subset_union_right.trans ((stage_core _ _ _).trans (ok.inside s)),
    (mem_completions.mp (ok.last s)).1.trans_le (stage_width i.1.property s ok.1)⟩

theorem ValidPick.reach (ok : ValidPick G k (width k t) i) (s : S.card ≤ t)
    (h : (probe k i).Reaches S u) : u.val ⊆ finish S i := by
  obtain ⟨y,m,rfl|⟨B,q,h⟩⟩ := h
  · exact m.trans ((stage_core _ _ _).trans (ok.inside s))
  change replaceAt k i.1.val i.2.1 y = _ at q
  unfold replaceAt at q
  split at q
  · contradiction
  rename_i sep
  split at q
  · cases q
    exact h.trans ((stage_block _ (key_iff.mpr ⟨m,sep⟩)).trans (ok.inside s))
  contradiction

theorem sub_equal {u y : Face n t} (m : u.val ⊆ y.val) : u = y :=
  Subtype.ext (eq_of_subset_of_card_le m (y.property.trans u.property.symm).le)

theorem ValidPick.prepared (ok : ValidPick G k (width k t) i) (m : e ∈ A)
    (sep : Disjoint e.val i.1.val) (h : ¬spoiled G A (finish e.val i)) :
    (probe k i).Prepared A e := by
  have add : ∀ u ∈ G, u.val ⊆ finish e.val i → u ∈ A := by
    intro u mem sub
    by_contra no
    exact h ⟨u,mem,no,sub⟩
  have gone : (probe k i).p e = none := by simp [probe,replaceAt,sep]
  obtain ⟨z,sub,full⟩ := mem_completions.mp (ok.last e.property.le)
  refine ⟨sep,gone,?_,sub,?_,fun y l r => add _ (full _ l r) l⟩
  · intro y p
    by_cases a : Disjoint y.val i.1.val
    · have q : y = e := sub_equal fun x b => (mem_union.mp (p b)).resolve_left
        (disjoint_left.mp a b)
      subst y
      exact Or.inl ⟨gone,p.trans (stage_core _ _ _),m⟩
    obtain ⟨card,root,rows⟩ := mem_completions.mp (ok.1 y)
    have f := stage_block i.2.1 ((key_iff (R := i.1.val) (S := e.val) (y := y)).mpr ⟨p,a⟩)
    refine Or.inr ⟨⟨i.2.1 y,card⟩,?_,f,root,?_⟩
    · simp [probe,replaceAt,a,card]
    intro u mem
    obtain ⟨ne,c⟩ := mem_erase.mp mem
    have j : u.val ⊆ i.2.1 y := by simpa [Thin.cover_mem] using c
    exact add _ (rows u j (fun l => ne (sub_equal l))) (j.trans (f.trans sub))
  change k+t ≤ (finish e.val i \ stage i.1.val e.val i.2.1).card
  rw [card_sdiff_of_subset sub,z,Nat.add_sub_cancel_left]

end
end Designs.Testing
