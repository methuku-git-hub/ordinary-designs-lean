module

public import OrdinaryDesigns.StarCriterion
public import OrdinaryDesigns.TilePaths
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

open Signed
variable {m h : ℕ} {H Y : Finset (Fin n)} {T : Family n t}

/-- A supply of disjoint d-sets on one tile. -/
theorem groups (size : m*(k-t) ≤ H.card) :
    ∃ y : Fin m → Finset (Fin n), (∀ i, y i ⊆ H ∧ (y i).card = k-t) ∧
      ∀ i j, i ≠ j → Disjoint (y i) (y j) := by
  let X := Fin m × Fin (k-t)
  have b : Fintype.card X ≤ Fintype.card ↥H := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
    exact size
  let f : X → ↥H := fun a => (Fintype.equivFin ↥H).symm
    (Fin.castLE b (Fintype.equivFin X a))
  have inj : Function.Injective f :=
    (Fintype.equivFin _).symm.injective.comp
      ((Fin.castLE_injective _).comp (Fintype.equivFin _).injective)
  let g (i : Fin m) : Fin (k-t) ↪ Fin n :=
    ⟨fun j => (f (i,j)).val,fun _ _ e => congrArg Prod.snd (inj (Subtype.ext e))⟩
  refine ⟨fun i => univ.map (g i),?_,?_⟩
  · intro i
    refine ⟨?_,by rw [card_map,card_univ,Fintype.card_fin]⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact (f (i,j)).property
  intro i j ne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,_,rfl⟩ := mem_map.mp hx
  obtain ⟨v,_,eq⟩ := mem_map.mp hy
  exact ne (congrArg Prod.fst (inj (Subtype.ext eq.symm)))

def meet (Y : Finset (Fin n)) (f : Word n t M) :=
  (supp f).filter fun e => ¬Disjoint e.val Y

omit [NeZero M] in
theorem light_group {y : Fin m → Finset (Fin n)} (mp : 1 ≤ m)
    (sep : ∀ i j, i ≠ j → Disjoint (y i) (y j)) (f : Word n t M) :
    ∃ i, m * (meet (y i) f).card ≤ t * wt f := by
  have step (e : Face n t) (_ : e ∈ supp f) :
      (univ.filter fun i => ¬Disjoint e.val (y i)).card ≤ t := by
    let D := univ.filter fun i => ¬Disjoint e.val (y i)
    have each (i : ↥D) := not_disjoint_iff.mp (mem_filter.mp i.property).2
    choose x a b using each
    have bound : (univ : Finset ↥D).card ≤ e.val.card := by
      apply card_le_card_of_injOn x (fun i _ => a i)
      intro i _ j _ eq
      apply Subtype.ext
      exact by_contra fun h => disjoint_left.mp (sep _ _ h) (b i) (eq.symm ▸ b j)
    rw [card_univ,Fintype.card_coe,e.property] at bound
    exact bound
  have h := sum_le_sum step
  rw [sum_const,Nat.nsmul_eq_mul,mul_comm] at h
  simp_rw [card_filter] at h
  rw [sum_comm] at h
  have a : ∑ i, (meet (y i) f).card ≤ t*wt f := by
    simpa only [meet,card_filter,wt] using h
  have : Nonempty (Fin m) := ⟨⟨0,mp⟩⟩
  obtain ⟨i,_,least⟩ := exists_min_image univ (fun i => (meet (y i) f).card) univ_nonempty
  have le := (sum_le_sum least).trans a
  rw [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin] at le
  exact ⟨i,le⟩

omit [NeZero M] in
theorem tile_test (val : Valid k {tile t H} (tile t H) f)
    (B : Face n k) (sub : B.val ⊆ H) : pair f (covered t {B}) = 0 := by
  have inc : covered t {B} ⊆ tile t H := by
    intro e he
    obtain ⟨T,m,s⟩ := Thin.cover_mem.mp he
    obtain rfl := mem_singleton.mp m
    exact mem_filter.mpr ⟨mem_univ _,s.trans sub⟩
  apply val.2 _ inc
  intro T h
  rw [mem_singleton.mp h,inter_eq_left.mpr inc]
  exact single_div B

omit [NeZero M] in
theorem determined (ht : t ≤ k) (ys : Y ⊆ H) (yc : Y.card = k-t)
    (val : Valid k {tile t H} (tile t H) f) (good : Valid k {tile t H} (tile t H) g)
    (eq : ∀ e, ¬Disjoint e.val Y → f e = g e) : f = g := by
  funext e
  by_cases m : e ∈ tile t H
  case neg => rw [val.1 _ m,good.1 _ m]
  by_cases d : Disjoint e.val Y
  case neg => exact eq e d
  let B : Face n k := ⟨e.val ∪ Y,by rw [card_union_of_disjoint d,e.property,yc,Nat.add_sub_of_le ht]⟩
  have sub : B.val ⊆ H := union_subset (mem_filter.mp m).2 ys
  let D := covered t {B}
  have eD : e ∈ D := Thin.cover_mem.mpr ⟨_,mem_singleton_self _,subset_union_left⟩
  have part : ∑ u ∈ D.erase e, f u = ∑ u ∈ D.erase e, g u := by
    apply sum_congr rfl
    intro u hu
    obtain ⟨ne,a⟩ := mem_erase.mp hu
    obtain ⟨T,b,s⟩ := Thin.cover_mem.mp a
    obtain rfl := mem_singleton.mp b
    apply eq u
    intro no
    have inc : u.val ⊆ e.val :=
      fun x hx => (mem_union.mp (s hx)).resolve_right (disjoint_left.mp no hx)
    exact ne (Subtype.ext (eq_of_subset_of_card_le inc (e.property.trans u.property.symm).le))
  have h : ∑ u ∈ D, f u = ∑ u ∈ D, g u := (tile_test val B sub).trans (tile_test good B sub).symm
  rw [← add_sum_erase _ f eD,← add_sum_erase _ g eD,part] at h
  exact add_right_cancel h

end
end Designs.Fourier
