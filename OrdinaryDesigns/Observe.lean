module

public import OrdinaryDesigns.FlagTape

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

variable {n k t h d l C m J K : ℕ} {a : Schedule h} {F : Family n k}
    {x y : Word n k t d} {E : Family n t} {T : Face n k}

def record (F : Family n k) (l h m C : ℕ) (x : Word n k t d) :=
  let E := exceptional l h m C x
  (E,trace E F (history x))

def checked (F : Family n k) (l h m C J K : ℕ) (x : Word n k t d) : Prop :=
  let E := exceptional l h m C x
  let g := trace E F (history x)
  Room h l m E x ∧ Ends h l d E g ∧ Geometry h C E (g l) (g d) ∧ Thin J K h E (g d)

/-- Probability bounds may refer to *all* blocks. This stronger event is
never used for conditioning. -/
def typical (F : Family n k) (l h m C J K : ℕ) (x : Word n k t d) : Prop :=
  let E := exceptional l h m C x
  let X := H (history x) d
  let g := trace E F (history x)
  Ends h l d E g ∧ Pairs C x ∧ LocalBound C E X ∧
    Isolated h C E (g l) X ∧ Thin J K h E X

theorem near_mono {X Y : Family n k} {e f : Face n t}
    (sub : X ⊆ Y) (p : near X e f) : near Y e f := by
  obtain ⟨T,ht,U,hu,pr⟩ := p
  exact ⟨T,filter_subset_filter _ sub ht,U,filter_subset_filter _ sub hu,pr⟩

theorem checked_of_typical (ld : l ≤ d) (p : typical F l h m C J K x) :
    checked F l h m C J K x := by
  obtain ⟨ends,co,nb,iso,thin⟩ := p
  let E := exceptional l h m C x
  have sub : trace E F (history x) d ⊆ H (history x) d :=
    (filter_subset _ _).trans sdiff_subset
  refine ⟨room_of_marks rfl co nb,ends,
    ⟨trace_mono _ _ _ ld,pairs_codegrees co sub,?_,?_⟩,thin.mono sub⟩
  · intro e
    refine le_trans (card_le_card ?_) (nb e)
    intro f hf
    obtain ⟨he,ne,w⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨he,ne,near_mono sub w⟩
  exact fun e he low f hf w => iso e he low f hf (near_mono sub w)

theorem Stable.exc (p : Stable E x y) (l h m C : ℕ) :
    exceptional l h m C y = exceptional l h m C x := by rw [exceptional,exceptional,p.marks_eq]

theorem stable_checked (p : Stable (exceptional l h m C x) x y)
    (ok : checked F l h m C J K x) :
    checked F l h m C J K y ∧ record F l h m C y = record F l h m C x := by
  simp only [checked,Room,record,p.exc l h m C,p.free_eq,p.trace_eq]
  exact ⟨ok,trivial⟩

def outputs (l C : ℕ) (z : Raw n k t d m a) : Pair n k t m a :=
  let E := exceptional l h m C z.1
  (z.2.1,extract E (free l E z.1) z.1 z.2.2)

def overwrite (l C : ℕ) (z : Raw n k t d m a) (Y : Pair n k t m a) : Raw n k t d m a :=
  let E := exceptional l h m C z.1
  (patch E (free l E z.1) z.1 Y.2,Y.1,amend E z.2.2 Y.2)

theorem overwrite_law {z : Raw n k t d m a} (ok : checked F l h m C J K z.1)
    (Y : Pair n k t m a) (hy : reserved (exceptional l h m C z.1) Y.2) :
    let w := overwrite l C z Y
    checked F l h m C J K w.1 ∧ record F l h m C w.1 = record F l h m C z.1 ∧
      outputs l C w = Y ∧ overwrite l C w (outputs l C z) = z := by
  intro w
  have p : Stable (exceptional l h m C z.1) z.1 w.1 := patch_stable hy l _
  obtain ⟨good,same⟩ := stable_checked p ok
  refine ⟨good,same,?_,?_⟩
  · unfold outputs
    rw [p.exc l h m C]
    refine Prod.ext rfl ?_
    have r := extract_patch (x := z.1) (l := l) hy z.2.2 ok.1
    dsimp only [w,overwrite] at *
    exact r
  unfold overwrite
  rw [p.exc l h m C]
  dsimp only [w,overwrite,outputs]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · exact patch_twice hy z.2.2 l z.1
  exact amend_twice (exceptional l h m C z.1) z.2.2 Y.2 l z.1

def chosen (F : Family n k) (a : Schedule h) (l m C : ℕ) (x : Word n k t d) :=
  let r := record F l h m C x
  seeds a C l r.1 r.2

theorem prefix_law {z w : Raw n k t d m a} (ok : checked F l h m C J K z.1)
    (i : Stage a) (aux : w.2 = z.2)
    (eq : ∀ j : Fin d, j.val < cut (record F l h m C z.1).1 (record F l h m C z.1).2
      (level a i) → w.1 j = z.1 j) :
    exceptional l h m C w.1 = exceptional l h m C z.1 ∧ outputs l C w = outputs l C z ∧
      ∀ j ≤ i, chosen F a l m C w.1 j = chosen F a l m C z.1 j := by
  let E := exceptional l h m C z.1
  let g := trace E F (history z.1)
  let r := cut E g (level a i)
  have c := ok.2.1
  have lt : l < r := c.after i
  have before : ∀ u : Fin d, u.val < l → w.1 u = z.1 u := fun u hu => eq u (hu.trans lt)
  have e : exceptional l h m C w.1 = exceptional l h m C z.1 := by
    rw [exceptional,exceptional,(first_congr before).1]
  refine ⟨e,?_,?_⟩
  · simp only [outputs,e,aux]
    exact Prod.ext rfl (extract_congr before z.2.2 ok.1)
  have same : (history w.1).take r = (history z.1).take r := by
    apply List.ext_getElem (by simp [history])
    intro j hj _
    have jlt : j < min r d := by simpa [history] using hj
    simp only [List.getElem_take, history,List.getElem_ofFn]
    exact congrArg block (eq ⟨j,(lt_min_iff.mp jlt).2⟩ (lt_min_iff.mp jlt).1)
  intro j ji
  simp only [chosen,record,e]
  exact seeds_congr c a C j (trace_congr E F same lt.le)
    fun v hv => trace_congr E F same (hv.trans (c.mono a ji))

end
end Designs.Draw
