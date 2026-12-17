module

public import OrdinaryDesigns.Slots

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

variable {n k t h d l C m : ℕ} {a : Schedule h} {x y : Word n k t d}
    {e : Face n t} {E : Family n t} {Y W : Batch n k t m a}

/-- The two words agree on all marks and on all revealed blocks.
All other blocks avoid the exceptional rows in both words. -/
def Stable (E : Family n t) (x y : Word n k t d) : Prop :=
  ∀ j, row (y j) = row (x j) ∧ (y j = x j ∨
    hidden E (block (y j)) ∧ hidden E (block (x j)))

theorem Stable.symm (p : Stable E x y) : Stable E y x :=
  fun j => ⟨(p j).1.symm,(p j).2.imp Eq.symm And.symm⟩

theorem Stable.marks_eq (p : Stable E x y) (l : ℕ) : marks l y = marks l x := by
  funext f
  ext j
  simp [marks,(p j).1]

theorem Stable.free_eq (p : Stable E x y) (l : ℕ) : free l E y = free l E x := by
  funext f
  unfold free
  rw [p.marks_eq]
  apply filter_congr
  intro j _
  rcases (p j).2 with eq | ⟨h₁,h₂⟩
  · rw [eq]
  exact iff_of_true h₁ h₂

theorem Stable.trace_sub (p : Stable E x y) (F : Family n k) (i : ℕ) :
    trace E F (history y) i ⊆ trace E F (history x) i := by
  intro T ht
  obtain ⟨h,visible⟩ := mem_filter.mp ht
  obtain ⟨hh,hf⟩ := mem_sdiff.mp h
  obtain ⟨j,ji,rfl⟩ := mem_history.mp hh
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_history.mpr ⟨j,ji,?_⟩,hf⟩,visible⟩
  obtain ⟨e,he,et⟩ := visible
  rw [(p j).2.resolve_right fun hid => hid.1 e he et]

theorem Stable.trace_eq (p : Stable E x y) (F : Family n k) :
    trace E F (history y) = trace E F (history x) :=
  funext fun i => Subset.antisymm (p.trace_sub F i) (p.symm.trace_sub F i)

theorem patch_stable (ok : reserved E Y) (l : ℕ) (x : Word n k t d) :
    Stable E x (patch E (free l E x) x Y) := by
  intro j
  by_cases ex : ∃ u, Slot E (free l E x) a m u j
  · obtain ⟨u,p⟩ := ex
    rw [patch_at Y p]
    exact ⟨p.info.2.1.symm,Or.inr ⟨(ok u.2.1 u.1 u.2.2).resolve_left p.1,p.info.2.2⟩⟩
  rw [patch,dite_eq_right ex]
  exact ⟨rfl,Or.inl rfl⟩

theorem patch_twice (ok : reserved E Y) (W : Batch n k t m a) (l : ℕ)
    (x : Word n k t d) :
    let y := patch E (free l E x) x Y
    patch E (free l E y) y (extract E (free l E x) x W) = x := by
  intro y
  have eq : free l E y = free l E x := (patch_stable ok l x).free_eq _
  funext j
  by_cases ex : ∃ u, Slot E (free l E x) a m u j
  · obtain ⟨⟨e,i,r⟩,p⟩ := ex
    have p' : Slot E (free l E y) a m (e,i,r) j := eq.symm ▸ p
    rw [patch_at _ p']
    exact Subtype.ext (Prod.ext p.info.2.1.symm (extract_at W p))
  rw [eq,patch,dite_eq_right ex]
  exact dite_eq_right ex

def amend (E : Family n t) (W Y : Batch n k t m a) : Batch n k t m a :=
  fun i e r => if e ∈ E then Y i e r else W i e r

theorem amend_twice (E : Family n t) (W Y : Batch n k t m a) (l : ℕ) (x : Word n k t d) :
    amend E (amend E W Y) (extract E (free l E x) x W) = W := by
  funext i e r
  by_cases he : e ∈ E
  · simp [amend,he,extract_fresh W he]
  simp [amend,he]

theorem extract_patch (ok : reserved E Y) (W : Batch n k t m a)
    (room : Room h l m E x) :
    let y := patch E (free l E x) x Y
    extract E (free l E y) y (amend E W Y) = Y := by
  intro y
  have eq : free l E y = free l E x := (patch_stable ok l x).free_eq _
  funext i e r
  by_cases he : e ∈ E
  · rw [extract_fresh _ he,amend,ite_eq_left he]
  obtain ⟨j,hj⟩ := designates_total (room e he) i r
  have p : Slot E (free l E x) a m (e,i,r) j := ⟨he,hj⟩
  have p' : Slot E (free l E y) a m (e,i,r) j := eq.symm ▸ p
  apply Subtype.ext
  rw [extract_at _ p',show y j = _ from patch_at Y p]
  rfl

theorem extract_congr (eq : ∀ j : Fin d, j.val < l → y j = x j)
    (W : Batch n k t m a) (room : Room h l m E x) :
    extract E (free l E y) y W = extract E (free l E x) x W := by
  funext i e r
  by_cases he : e ∈ E
  · rw [extract_fresh _ he,extract_fresh _ he]
  obtain ⟨j,hj⟩ := designates_total (room e he) i r
  have p : Slot E (free l E x) a m (e,i,r) j := ⟨he,hj⟩
  have p' : Slot E (free l E y) a m (e,i,r) j := ((first_congr eq).2 E).symm ▸ p
  exact Subtype.ext ((extract_at W p').trans
    ((congrArg block (eq j p.info.1)).trans (extract_at W p).symm))

end
end Designs.Draw
