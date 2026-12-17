module

public import OrdinaryDesigns.SecondMoment
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t w : ℕ}

abbrev Color (n k w : ℕ) := Face n k → Fin w

def markedAt (ht : t ≤ k) (S : Family n k) (a : Color n k w)
    (e : Face n t) (j : Fin w) (T : Candidate k e) :=
  atRow ht S e T ∧ a T.val = j

def paint (ht : t ≤ k) (S : Family n k) (a : Color n k w)
    (x : Lists n k t w) : Lists n k t w :=
  fun e j => if h : ∃ T, markedAt ht S a e j T then h.choose else x e j

def aligned (S T : Family n k) (a b : Color n k w) :=
  (S ∩ T).filter fun U => a U = b U

def Separate (ht : t ≤ k) (S : Family n k) (a : Color n k w) :=
  ∀ U ∈ S, ∀ V ∈ S, root ht U = root ht V → a U = a V → U = V

theorem paint_at {S : Family n k} (ht : t ≤ k) (a : Color n k w) (sep : Separate ht S a)
    (x : Lists n k t w) {T : Face n k} (hT : T ∈ S) :
    (paint ht S a x (root ht T) (a T)).val = T := by
  have h : ∃ V, markedAt ht S a (root ht T) (a T) V :=
    ⟨⟨T,incident ht T⟩,⟨hT,rfl⟩,rfl⟩
  rw [paint,dite_eq_left h]
  exact sep _ h.choose_spec.1.1 T hT h.choose_spec.1.2 h.choose_spec.2

theorem paint_overlap {S T : Family n k} {x y : Lists n k t w} {a b : Color n k w}
    (ht : t ≤ k) (sep : Separate ht T b) (eq : paint ht S a x = paint ht T b y) :
    T ⊆ seen x ∪ aligned S T a b := by
  intro V hv
  have ha : (paint ht S a x (root ht V) (b V)).val = V :=
    eq.symm ▸ paint_at ht b sep y hv
  by_cases h : ∃ U, markedAt ht S a (root ht V) (b V) U
  · rw [paint,dite_eq_left h] at ha
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_inter.mpr ⟨ha ▸ h.choose_spec.1.1,hv⟩,
        (congrArg a ha).symm.trans h.choose_spec.2⟩)
  rw [paint,dite_eq_right h] at ha
  exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_univ _,mem_image.mpr ⟨_,mem_univ _,ha⟩⟩)

/-- A common block frees a letter only when its designated slots agree. -/
theorem paint_collisions (ht : t ≤ k) (S T : Family n k) (a b : Color n k w) :
    (univ.filter fun z : Lists n k t w × Lists n k t w =>
      paint ht S a z.1 = paint ht T b z.2).card ≤
        Fintype.card (Lists n k t w) * B n k t ^ (aligned S T a b).card := by
  let W (z : Lists n k t w × Lists n k t w) : Lists n k t w :=
    fun e j => if ∃ U, markedAt ht T b e j U then z.2 e j else z.1 e j
  let V (z : Lists n k t w × Lists n k t w) : ↥(aligned S T a b) → Fin (B n k t) :=
    fun U => alphabet ht _ (z.1 (root ht U.val) (a U.val))
  let c := fun z => (W z,V z)
  have size : (univ : Finset (Lists n k t w × (↥(aligned S T a b) → Fin (B n k t)))).card =
      Fintype.card (Lists n k t w) * B n k t ^ (aligned S T a b).card := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  rw [← size]
  refine card_le_card_of_injOn c (fun _ _ => mem_univ _) ?_
  intro z hz y hy eq
  have ez := (mem_filter.mp hz).2
  have ey := (mem_filter.mp hy).2
  have localEq (e : Face n t) (j : Fin w) : z.1 e j = y.1 e j ∧ z.2 e j = y.2 e j := by
    have g : W z e j = W y e j := congrArg (fun p => p.1 e j) eq
    have f := congrFun (congrFun ez e) j
    have f' := congrFun (congrFun ey e) j
    by_cases t' : ∃ U, markedAt ht T b e j U
    · simp only [W,ite_eq_left t'] at g
      refine ⟨?_,g⟩
      by_cases s : ∃ U, markedAt ht S a e j U
      · rw [paint,paint,dite_eq_left t',dite_eq_left s] at f
        have hx : b s.choose.val = j := (congrArg (fun u => b u.val) f).trans t'.choose_spec.2
        have hu : s.choose.val ∈ aligned S T a b := mem_filter.mpr
          ⟨mem_inter.mpr ⟨s.choose_spec.1.1,f.symm ▸ t'.choose_spec.1.1⟩,
            s.choose_spec.2.trans hx.symm⟩
        have hg : V z ⟨_,hu⟩ = V y ⟨_,hu⟩ := congrArg (fun p => p.2 ⟨_,hu⟩) eq
        have e' := (alphabet ht _).injective hg
        change z.1 (root ht s.choose.val) (a s.choose.val) =
          y.1 (root ht s.choose.val) (a s.choose.val) at e'
        rwa [s.choose_spec.1.2,s.choose_spec.2] at e'
      rw [paint,paint,dite_eq_left t',dite_eq_right s] at f f'
      exact f.trans f'.symm
    simp only [W,ite_eq_right t'] at g
    refine ⟨g,?_⟩
    rw [paint,paint,dite_eq_right t'] at f f'
    rw [← f,← f',g]
  exact Prod.ext (funext fun e => funext fun j => (localEq e j).1)
    (funext fun e => funext fun j => (localEq e j).2)

end
end Designs.Sampling
