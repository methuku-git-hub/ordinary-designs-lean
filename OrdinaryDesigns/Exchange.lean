module

public import OrdinaryDesigns.LiftLink

@[expose] public section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n t k r l m : ℕ} {G : Family n t} {S : Finset (Fin n)}
  {H : Finset (Finset (Fin n))} {e : Face n t} {u : Face n r}
  {x : Lists n k t m} {y : Lists n l r m}

/-- One matched pair of coordinates has the same set of legal outcomes
in the two experiments. The link experiment also allows hits on S. -/
def matched (H : Finset (Finset (Fin n))) (S : Finset (Fin n)) (e : Face n t) (u : Face n r) :=
  e.val = S ∪ u.val ∧ Live H e.val

def give (ht : S.card+r = t) (hl : S.card+l = k) (H : Finset (Finset (Fin n)))
    (x : Lists n k t m) (y : Lists n l r m) : Lists n k t m := fun e i =>
  if h : S ⊆ e.val ∧ Live H e.val then
    let V := y (cut ht e h.1) i
    if d : Disjoint S V.val.val then
      ⟨joinFace hl V.val d,(cut_spec ht e h.1).subset.trans
        (union_subset_union (Subset.refl _) V.property)⟩
    else x e i
  else x e i

def takeBack (ht : S.card+r = t) (hl : S.card+l = k) (H : Finset (Finset (Fin n)))
    (x : Lists n k t m) (y : Lists n l r m) : Lists n l r m := fun u i =>
  if h : Disjoint S u.val ∧ Live H (S ∪ u.val) ∧ Disjoint S (y u i).val.val then
    let e := joinFace ht u h.1
    let T := x e i
    ⟨cut hl T.val (subset_union_left.trans T.property),fun _ ha =>
      mem_sdiff.mpr ⟨T.property (mem_union_right _ ha),disjoint_right.mp h.1 ha⟩⟩
  else y u i

theorem give_hit (ht : S.card+r = t) (hl : S.card+l = k)
    (pair : matched H S e u) (i : Fin m) (ok : Disjoint S (y u i).val.val) :
    (give ht hl H x y e i).val.val = S ∪ (y u i).val.val := by
  have h : S ⊆ e.val ∧ Live H e.val :=
    ⟨subset_union_left.trans pair.1.symm.subset,pair.2⟩
  have eq := unique_cut ht h.1 pair.1
  subst u
  simp only [give,dite_eq_left h,dite_eq_left ok,joinFace]

theorem give_miss (ht : S.card+r = t) (hl : S.card+l = k)
    (pair : matched H S e u) (i : Fin m) (bad : ¬ Disjoint S (y u i).val.val) :
    give ht hl H x y e i = x e i := by
  have h : S ⊆ e.val ∧ Live H e.val :=
    ⟨subset_union_left.trans pair.1.symm.subset,pair.2⟩
  have eq := unique_cut ht h.1 pair.1
  subst u
  simp only [give,dite_eq_left h,dite_eq_right bad]

theorem take_hit (ht : S.card+r = t) (hl : S.card+l = k)
    (pair : matched H S e u) (i : Fin m) (ok : Disjoint S (y u i).val.val) :
    (x e i).val.val = S ∪ (takeBack ht hl H x y u i).val.val := by
  have h : Disjoint S u.val ∧ Live H (S ∪ u.val) ∧ Disjoint S (y u i).val.val :=
    ⟨separate ht pair.1,by rw [← pair.1]; exact pair.2,ok⟩
  have eq : e = joinFace ht u h.1 := Subtype.ext pair.1
  rw [eq]
  unfold takeBack
  rw [dite_eq_left h]
  exact cut_spec hl _ (subset_union_left.trans (x (joinFace ht u h.1) i).property)

theorem take_miss (ht : S.card+r = t) (hl : S.card+l = k) (i : Fin m)
    (bad : ¬ Disjoint S (y u i).val.val) : takeBack ht hl H x y u i = y u i := by
  simp [takeBack,bad]

theorem give_twice (ht : S.card+r = t) (hl : S.card+l = k)
    (x : Lists n k t m) (y : Lists n l r m) (H : Finset (Finset (Fin n))) :
    give ht hl H (give ht hl H x y) (takeBack ht hl H x y) = x := by
  funext e i
  by_cases h : S ⊆ e.val ∧ Live H e.val
  case neg => simp [give,h]
  let u := cut ht e h.1
  have pair : matched H S e u := ⟨cut_spec ht e h.1,h.2⟩
  by_cases d : Disjoint S (y u i).val.val
  · have eq := take_hit (x := x) ht hl pair i d
    exact Subtype.ext (Subtype.ext ((give_hit ht hl pair i (separate hl eq)).trans eq.symm))
  have b := take_miss (H := H) (x := x) ht hl i d
  have bad : ¬ Disjoint S (takeBack ht hl H x y u i).val.val := by rw [b]; exact d
  exact (give_miss ht hl pair i bad).trans (give_miss ht hl pair i d)

theorem take_twice (ht : S.card+r = t) (hl : S.card+l = k)
    (x : Lists n k t m) (y : Lists n l r m) (H : Finset (Finset (Fin n))) :
    takeBack ht hl H (give ht hl H x y) (takeBack ht hl H x y) = y := by
  funext u i
  by_cases h : Disjoint S u.val ∧ Live H (S ∪ u.val)
  case neg =>
    have f (V : Face n l) : ¬ (Disjoint S u.val ∧ Live H (S ∪ u.val) ∧ Disjoint S V.val) :=
      fun a => h ⟨a.1,a.2.1⟩
    simp only [takeBack,dite_eq_right (f _)]
  let e := joinFace ht u h.1
  have pair : matched H S e u := ⟨rfl,h.2⟩
  by_cases d : Disjoint S (y u i).val.val
  · have a := take_hit (x := x) ht hl pair i d
    have b := take_hit (x := give ht hl H x y) ht hl pair i (separate hl a)
    have c := give_hit (x := x) ht hl pair i d
    have inc : S ⊆ (give ht hl H x y e i).val.val := subset_union_left.trans b.symm.subset
    exact Subtype.ext ((unique_cut hl inc b).symm.trans (unique_cut hl inc c))
  have a := take_miss (H := H) (x := x) ht hl i d
  have bad : ¬ Disjoint S (takeBack ht hl H x y u i).val.val := by rw [a]; exact d
  exact (take_miss ht hl i bad).trans a

def exchange (ht : S.card+r = t) (hl : S.card+l = k) (H : Finset (Finset (Fin n)))
    (z : Lists n k t m × Lists n l r m) :=
  (give ht hl H z.1 z.2,takeBack ht hl H z.1 z.2)

theorem exchange_inv (ht : S.card+r = t) (hl : S.card+l = k) (H : Finset (Finset (Fin n))) :
    Function.Involutive (exchange (m := m) ht hl H) :=
  fun z => Prod.ext (give_twice ht hl z.1 z.2 H) (take_twice ht hl z.1 z.2 H)

end
end Designs.Link
