module

public import OrdinaryDesigns.Neighbors

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

variable {n k t h C : ℕ} {e f : Face n t} {E V : Family n t}
    {G X : Family n k} {R : Face n t → Family n k}

/-- Choose a stock of h blocks by the lower cut at each well-supplied
root. At a remaining root no blocks need to be chosen yet. -/
structure Stock (h : ℕ) (E V : Family n t) (G : Family n k) (R : Face n t → Family n k) : Prop where
  sep : Separated E R
  inc : ∀ e ∈ E, R e ⊆ G
  size : ∀ e, (R e).card = if e ∈ V then h else 0

theorem Stock.extend (sub : G ⊆ X) (s : Stock h E V G R)
    {A : Family n k} (good : A ⊆ star G e \ loss G X E e R) (size : A.card = h) :
    Stock h E (insert e V) G (fun f => if f = e then A else R f) := by
  have st {T : Face n k} (ht : T ∈ A) := (mem_sdiff.mp (good ht)).1
  have own {T : Face n k} (ht : T ∈ A) := (mem_filter.mp (st ht)).2
  have inc {T : Face n k} (ht : T ∈ A) := (mem_filter.mp (st ht)).1
  have excl {T : Face n k} (ht : T ∈ A) (f : Face n t) (hf : f ∈ E)
      (ft : f.val ⊆ T.val) : e = f := by
    by_contra ne
    exact (mem_sdiff.mp (good ht)).2 (loss_mem (st ht) (Ne.symm ne) hf
      (near_one (sub (inc ht)) (own ht) ft) (Ne.symm ne) ft (mem_insert_self _ _))
  have jointFree (he : e ∈ E) {T : Face n k} (ht : T ∈ A)
      (f : Face n t) (hf : f ∈ E) (U : Face n k) (hu : U ∈ R f)
      (r : Face n t) (rt : r.val ⊆ T.val) (ru : r.val ⊆ U.val) : e = f := by
    by_contra ne
    have nr : r ≠ e := by
      rintro rfl
      exact ne (s.sep.exclusive f hf U hu r he ru).symm
    have path : near X e f := ⟨T,mem_filter.mpr ⟨sub (inc ht),own ht⟩,U,
      mem_filter.mpr ⟨sub (s.inc f hf hu),s.sep.own f hf U hu⟩,r,rt,ru⟩
    have cov : r ∈ covered t (R f) :=
      mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨U,mem_filter.mpr ⟨hu,ru⟩⟩⟩
    exact (mem_sdiff.mp (good ht)).2 (loss_mem (st ht) (Ne.symm ne) hf path nr rt
      (mem_insert_of_mem cov))
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro f hf T ht
    split at ht
    · subst f; exact own ht
    exact s.sep.own f hf T ht
  · intro f hf T ht
    split at ht
    · subst f; exact excl ht
    exact s.sep.exclusive f hf T ht
  · intro f hf T ht g hg U hu r rt ru
    split at ht
    · subst f
      split at hu
      · exact Eq.symm ‹g = e›
      exact jointFree hf ht g hg U hu r rt ru
    split at hu
    · subst g; exact (jointFree hg hu f hf T ht r ru rt).symm
    exact s.sep.rows f hf T ht g hg U hu r rt ru
  · intro f hf T ht
    split at ht
    · exact inc ht
    exact s.inc f hf ht
  intro f
  by_cases eq : f = e <;> simp [eq,size,s.size]

def rich (h C : ℕ) (E : Family n t) (G : Family n k) :=
  E.filter fun e => threshold k t h C ≤ degree G e.val

theorem stock_exists (sub : G ⊆ X) (co : Codegrees C t X) (nb : LocalBound C E X)
    (ok : V ⊆ rich h C E G) : ∃ R, Stock h E V G R := by
  induction V using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ∅,⟨by simp,by simp,by simp⟩,fun _ _ => empty_subset _,by simp⟩
  | @insert e V he ih =>
    obtain ⟨R,s⟩ := ih ((subset_insert _ _).trans ok)
    have size (f) : (R f).card ≤ h := by rw [s.size]; split <;> omega
    obtain ⟨A,good,sz⟩ := supply sub co nb size (mem_filter.mp (ok (mem_insert_self e V))).2
    exact ⟨_,s.extend sub good sz⟩

/-- The stock is selected from the observable data at the lower cut.
Its definition has no argument representing a later draw. -/
def stock (h C : ℕ) (E : Family n t) (G : Family n k) : Face n t → Family n k :=
  if ok : ∃ R, Stock h E (rich h C E G) G R then Classical.choose ok else fun _ => ∅

theorem stock_spec (h : ℕ) (sub : G ⊆ X) (co : Codegrees C t X) (nb : LocalBound C E X) :
    Stock h E (rich h C E G) G (stock h C E G) := by
  have ex := stock_exists (h := h) sub co nb (Subset.refl _)
  rw [stock,dite_eq_left ex]
  exact Classical.choose_spec ex

end
end Designs.Draw
