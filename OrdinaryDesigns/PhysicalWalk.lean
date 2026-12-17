module

public import OrdinaryDesigns.PrivatePoints
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Signed
open Finset Pad
open scoped Classical
noncomputable section

variable {n N t k m : ℕ} {h : n ≤ N} {U : Finset (Fin n)} {c : Face n t → ℕ}
  {V W : Family n t}

open Residual

def Toggle (k : ℕ) (U : Finset (Fin n)) (V W : Family n t) :=
  ∃ B : Face n k, (B.val ∩ U).card ≤ t ∧ Disjoint V (covered t {B}) ∧ W = V ∪ covered t {B}

inductive Moves (k t : ℕ) (U : Finset (Fin n)) : Family n t → Family n t → Prop
  | same (W : Family n t) : Moves k t U W W
  | back {V W : Family n t} : Moves k t U V W → Moves k t U W V
  | join {V W Z : Family n t} : Moves k t U V W → Moves k t U W Z → Moves k t U V Z
  | change {V W : Family n t} : Toggle k U V W → Moves k t U V W

namespace Stock

def levels (c : Face n t → ℕ) (m : ℕ) :=
  univ.filter fun a : Face n t × Fin m => a.2.val < c a.1

def tokens (s : Stock h k t m) (hk : t ≤ k) (c : Face n t → ℕ) :=
  (levels c m).biUnion (s.spare hk)

def config (s : Stock h k t m) (hk : t ≤ k) (W : Family n t) (c : Face n t → ℕ) :=
  W.map (up h t) ∪ s.tokens hk c

variable (s : Stock h k t m) (hk : t ≤ k)

theorem clean_tokens (W : Family n t) (c : Face n t → ℕ) :
    Disjoint (s.tokens hk c) (W.map (up h t)) := by
  apply disjoint_left.mpr
  intro e ht he
  obtain ⟨a,_,i⟩ := mem_biUnion.mp ht
  exact disjoint_left.mp (s.spare_old hk _ _) i he

theorem old_move {B : Face n k} (size : (B.val ∩ U).card ≤ t) (dis : Disjoint W (covered t {B})) :
    Toggle k (U.map (Fin.castLEEmb h)) (s.config hk W c) (s.config hk (W ∪ covered t {B}) c) := by
  refine ⟨up h k B,?_,?_,?_⟩
  · rw [up_val,← map_inter,card_map]
    exact size
  · rw [old_trace]
    exact disjoint_union_left.mpr ⟨(disjoint_map _).mpr dis,s.clean_tokens hk _ _⟩
  rw [config,config,map_union,old_trace,union_right_comm]

theorem next_level {e : Face n t} (room : c e < m) :
    levels (c + loadOf {e}) m = insert (e,⟨c e,room⟩) (levels c m) := by
  ext ⟨f,i⟩
  by_cases a : f = e
  · subst f
    simp [levels,loadOf,Fin.ext_iff]
    omega
  simp [levels,loadOf,a]

theorem store_move {e : Face n t} (out : e ∉ W) (room : c e < m) :
    Toggle k (U.map (Fin.castLEEmb h)) (s.config hk W c)
      (s.config hk (insert e W) (c + loadOf {e})) := by
  let a : Face n t × Fin m := (e,⟨c e,room⟩)
  let B := s.privateBlock hk a
  have mem : up h t e ∈ covered t {B} :=
    Thin.cover_mem.mpr ⟨B,mem_singleton_self _,subset_union_left⟩
  have eq : covered t {B} = {up h t e} ∪ s.spare hk a := by
    rw [singleton_union]
    exact (insert_erase mem).symm
  have dj : Disjoint (s.tokens hk c) (s.spare hk a) := by
    apply disjoint_left.mpr
    intro f hf b
    obtain ⟨i,hi,q⟩ := mem_biUnion.mp hf
    have ne : i ≠ a := by
      rintro rfl
      exact Nat.lt_irrefl _ (mem_filter.mp hi).2
    exact disjoint_left.mp (s.spare_apart hk i a ne) q b
  refine ⟨B,?_,?_,?_⟩
  · have sub : U.map (Fin.castLEEmb h) ⊆ old h := map_subset_map.mpr (subset_univ _)
    apply (card_le_card (inter_subset_inter (Subset.refl _) sub)).trans
    rw [s.meets_old hk]
    exact (up h t e).property.le
  · rw [eq,config]
    refine disjoint_union_right.mpr ⟨disjoint_union_left.mpr ⟨?_,?_⟩,
      disjoint_union_left.mpr ⟨(s.spare_old hk _ _).symm,dj⟩⟩
    · simpa using out
    exact s.clean_tokens hk {e} c |>.mono_right (by simp)
  rw [config,config,eq,map_insert,tokens,tokens,next_level room,biUnion_insert]
  change insert (up h t e) (W.map (up h t)) ∪ (s.spare hk a ∪ s.tokens hk c) = _
  rw [← singleton_union]
  unfold tokens
  ac_rfl

theorem physical {d : Face n t → ℕ} (walk : Walk k t m U V c W d) :
    Moves k t (U.map (Fin.castLEEmb h)) (s.config hk V c) (s.config hk W d) := by
  induction walk with
  | same => exact .same _
  | back _ ih => exact .back ih
  | thenStep _ _ a b => exact .join a b
  | block _ _ _ size dj => exact .change (s.old_move hk size dj)
  | store _ _ _ out room => exact .change (s.store_move hk out room)

include s hk in
theorem realise (walk : Walk k t m U ∅ 0 W 0) :
    Moves k t (U.map (Fin.castLEEmb h)) ∅ (W.map (up h t)) := by
  simpa [config,tokens,levels] using s.physical hk walk

end Stock

end
end Designs.Signed
