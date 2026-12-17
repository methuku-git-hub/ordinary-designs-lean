module

public import OrdinaryDesigns.Patterns
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {n k t b : ℕ} {G : Family n t}
  {P : Finset (Finset ι)} {U V E : Finset ι} {x : ι}
  {z f : ι → Fin n} {y : Fin n} {a ε δ : ℝ}

theorem place_step {g : ι → Fin n} (hx : x ∉ V) (sub : U ⊆ V)
    (eq : ∀ i, i ≠ x → f i = g i) (gz : g x = z x) :
    Fits G P (insert x V) U z f ↔
      Fits G P V U z g ∧ f x ∈ extensions G (V.image g) (rowsAt P V x g) := by
  have a : Set.EqOn f g ↑V := fun i hi => eq i (fun e => hx (e ▸ hi))
  have b : V.image f = V.image g := image_congr a
  have inj : Set.InjOn f ↑(insert x V) ↔ Set.InjOn g ↑V ∧ f x ∈ fresh (V.image g) := by
    rw [coe_insert,Set.injOn_insert (show x ∉ (↑V : Set ι) from hx)]
    have e : f x ∈ f '' ↑V ↔ f x ∈ V.image g := by rw [← b,← mem_coe,coe_image]
    rw [e]
    exact and_congr ⟨fun i => i.congr a,fun i => i.congr a.symm⟩
      ⟨fun h => mem_sdiff.mpr ⟨mem_univ _,h⟩,fun h => (mem_sdiff.mp h).2⟩
  have step (F) (m : F ∈ req P (insert x V) V) :
      F.image f = insert (f x) ((F.erase x).image g) := by
    rw [← image_congr (f := f) (g := g)
      (show ∀ i ∈ F.erase x, f i = g i from fun i h => eq i (mem_erase.mp h).1)]
    rw [← image_insert,insert_erase (new_row m).1]
  unfold Fits extensions
  rw [inj,req_insert sub,mem_filter]
  constructor
  · rintro ⟨⟨i,d⟩,z',old⟩
    refine ⟨⟨i,?_,?_⟩,d,?_⟩
    · intro j hj
      by_cases e : j = x
      · rw [e,gz]
      rw [← eq _ e]
      exact z' _ (hj.imp_right fun no h => no ((mem_insert.mp h).resolve_left e))
    · intro F m
      rw [← image_congr (show ∀ j ∈ F, f j = g j from
        fun _ h => a ((mem_filter.mp m).2.1 h))]
      exact old F (mem_union_left _ m)
    intro Y h
    obtain ⟨H,l,rfl⟩ := mem_image.mp h
    obtain ⟨F,m,rfl⟩ := mem_image.mp l
    rw [← step F m]
    exact old _ (mem_union_right _ m)
  rintro ⟨⟨i,h,old⟩,d,s⟩
  refine ⟨⟨i,d⟩,?_,?_⟩
  · intro j hj
    have ne : j ≠ x := by
      rintro rfl
      exact hj.elim (fun e => hx (sub e)) (fun b => b (mem_insert_self _ _))
    rw [eq _ ne]
    exact h _ (hj.imp_right fun no m => no (mem_insert_of_mem m))
  intro F m
  rcases mem_union.mp m with q|q
  · rw [image_congr (show ∀ j ∈ F, f j = g j from fun _ h => a ((mem_filter.mp q).2.1 h))]
    exact old _ q
  rw [step F q]
  exact s _ (mem_image.mpr ⟨_,mem_image.mpr ⟨F,q,rfl⟩,rfl⟩)

variable [Fintype ι]

theorem placements_step (hx : x ∉ V) (sub : U ⊆ V) :
    (placements G P (insert x V) U z).card =
      ∑ f ∈ placements G P V U z, (extensions G (V.image f) (rowsAt P V x f)).card := by
  rw [← card_sigma]
  apply card_bij' (fun f _ => ⟨Function.update f x (z x),f x⟩)
    (fun a _ => Function.update a.1 x a.2)
  · intro f _
    simp
  · rintro ⟨f,y⟩ m
    have hz := (mem_placements.mp (mem_sigma.mp m).1).2.1 x (Or.inr hx)
    simp [← hz]
  · intro f m
    rw [mem_sigma,mem_placements]
    exact (place_step (g := Function.update f x (z x)) hx sub (fun i h => (Function.update_of_ne h _ _).symm)
      (Function.update_self _ _ _)).mp (mem_placements.mp m)
  rintro ⟨f,y⟩ m
  obtain ⟨h,h'⟩ := mem_sigma.mp m
  rw [mem_placements] at h ⊢
  rw [place_step hx sub (g := f) (fun i a => Function.update_of_ne a _ _)
    (h.2.1 x (Or.inr hx)),Function.update_self]
  exact ⟨h,h'⟩

theorem placements_root (hz : Set.InjOn z ↑U) :
    placements G P U U z = {z} := by
  ext f
  rw [mem_placements,mem_singleton]
  constructor
  · intro h
    exact funext fun i => h.2.1 i (em _)
  rintro rfl
  exact ⟨hz,fun _ _ => rfl,fun _ m =>
    ((mem_filter.mp m).2.2 (mem_filter.mp m).2.1).elim⟩

end
end Designs.Pattern
