module

public import OrdinaryDesigns.Pools
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

abbrev Flag (n k t : ℕ) := {z : Face n t × Face n k // z.1.val ⊆ z.2.val}
abbrev Word (n k t d : ℕ) := Fin d → Flag n k t

variable {n k t h d l C m : ℕ} {a : Schedule h} {x y : Word n k t d}
    {e : Face n t} {E : Family n t} {T : Face n k}

def row (z : Flag n k t) := z.val.1
def block (z : Flag n k t) := z.val.2
theorem flag_inc (z : Flag n k t) : (row z).val ⊆ (block z).val := z.property

def history (x : Word n k t d) : History n k := List.ofFn fun j => block (x j)

theorem mem_history {i : ℕ} :
    T ∈ H (history x) i ↔ ∃ j, j.val < i ∧ block (x j) = T := by
  rw [H,List.mem_toFinset,List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have jd : j < d := by simpa [history] using (lt_min_iff.mp hj).2
    exact ⟨⟨j,jd⟩,(lt_min_iff.mp hj).1,by simp [history]⟩
  rintro ⟨j,hj,rfl⟩
  refine ⟨j.val,lt_min_iff.mpr ⟨hj,by simp [history]⟩,?_⟩
  exact List.getElem_ofFn _

def marks (l : ℕ) (x : Word n k t d) (e : Face n t) :=
  univ.filter fun j => j.val < l ∧ row (x j) = e

def quota (h m C : ℕ) := h*m + C*C

def exceptional (l h m C : ℕ) (x : Word n k t d) : Family n t :=
  univ.filter fun e => (marks l x e).card < quota h m C

def hidden (E : Family n t) (T : Face n k) : Prop := ∀ f ∈ E, ¬ f.val ⊆ T.val

def free (l : ℕ) (E : Family n t) (x : Word n k t d) (e : Face n t) :=
  (marks l x e).filter fun j => hidden E (block (x j))

def common (x : Word n k t d) (e f : Face n t) :=
  univ.filter fun j => e.val ⊆ (block (x j)).val ∧ f.val ⊆ (block (x j)).val

def Pairs (C : ℕ) (x : Word n k t d) :=
  ∀ e f, e ≠ f → (common x e f).card ≤ C

def Room (h l m : ℕ) (E : Family n t) (x : Word n k t d) :=
  ∀ e, e ∉ E → h * m ≤ (free l E x e).card

theorem room_of_marks (eq : E = exceptional l h m C x) (co : Pairs C x)
    (nb : LocalBound C E (H (history x) d)) : Room h l m E x := by
  intro e he
  let V := neighbors E (H (history x) d) e
  have b : quota h m C ≤ (marks l x e).card :=
    le_of_not_gt fun lt => he (eq.symm ▸ (mem_filter.mpr ⟨mem_univ _,lt⟩ :
      e ∈ exceptional l h m C x))
  have sub : marks l x e ⊆ free l E x e ∪ V.biUnion (common x e) := by
    intro j hj
    by_cases ok : hidden E (block (x j))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hj,ok⟩))
    unfold hidden at ok
    push Not at ok
    obtain ⟨f,hf,ft⟩ := ok
    have et : e.val ⊆ (block (x j)).val := (mem_filter.mp hj).2.2 ▸ flag_inc (x j)
    have path := near_one (mem_history.mpr ⟨j,j.isLt,rfl⟩) et ft
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨f,mem_filter.mpr
      ⟨hf,fun h => he (h ▸ hf),path⟩,mem_filter.mpr ⟨mem_univ _,et,ft⟩⟩))
  have sum : (V.biUnion (common x e)).card ≤ C*C := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => C)
      fun f hf => co e f (mem_filter.mp hf).2.1.symm).trans ?_)
    rw [sum_const,Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (nb e)
  exact Nat.le_of_add_le_add_right ((b.trans (card_le_card sub)).trans
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl sum)))

theorem pairs_codegrees (co : Pairs C x) {X : Family n k}
    (sub : X ⊆ H (history x) d) : Codegrees C t X := by
  intro e f ne
  have inc : joint X e f ⊆ (common x e f).image (fun i => block (x i)) := by
    intro T ht
    obtain ⟨hu,hf⟩ := mem_filter.mp ht
    obtain ⟨h,he⟩ := mem_filter.mp hu
    obtain ⟨j,_,rfl⟩ := mem_history.mp (sub h)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he,hf⟩,rfl⟩
  exact (card_le_card inc).trans (card_image_le.trans (co e f ne))

theorem first_congr (eq : ∀ j : Fin d, j.val < l → y j = x j) :
    marks l y = marks l x ∧ ∀ E, free l E y = free l E x := by
  have marks_eq : marks l y = marks l x := by
    funext f
    ext j
    by_cases jl : j.val < l <;> simp [marks,jl,eq j]
  refine ⟨marks_eq,fun E => ?_⟩
  funext f
  unfold free
  rw [marks_eq]
  exact filter_congr fun j hj => by rw [eq _ (mem_filter.mp hj).2.1]

end
end Designs.Draw
