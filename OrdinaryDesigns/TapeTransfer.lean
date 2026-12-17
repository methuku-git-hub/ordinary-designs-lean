module

public import OrdinaryDesigns.Subsample
public import OrdinaryDesigns.OfferedTiles
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

open Pattern Poisson Real
variable {D q H a : ℕ} {U : Finset (Fin w)} {G : Family n t} {F : Family n k}
  {R : Finset (Family n t) → Family n t → Prop} {p x : ℝ}

def entries (w n : ℕ) : (Fin w ↪ Fin n) ↪ (Fin w → Fin n) :=
  ⟨fun f => f,fun _ _ e => Function.Embedding.ext (congrFun e)⟩

def Succeeds (D q H a : ℕ) (U : Finset (Fin w)) (G : Family n t) (F : Family n k)
    (R : Finset (Family n t) → Family n t → Prop) (X : Finset (Fin w ↪ Fin n)) :=
  ∃ S ⊆ X, Offers D q H a U G F R S

theorem read_positions {y : Fin m → Fin w → Fin n}
    (h : findSample (entries w n) (Succeeds D q H a U G F R) (univ.image y)) :
    Supplied D q H a U G F R (Function.uncurry y) := by
  obtain ⟨X,sub,S,s,ok⟩ := h
  have read (i : ↥S) : ∃ j, y j = i.val := by
    obtain ⟨j,_,e⟩ := mem_image.mp (sub (mem_map.mpr ⟨i.val,s i.property,rfl⟩))
    exact ⟨j,e⟩
  choose index eq using read
  have inj : Function.Injective index := fun i j b => Subtype.ext
    ((entries w n).injective ((eq i).symm.trans ((congrArg y b).trans (eq j))))
  exact ⟨S,⟨index,inj⟩,fun i j => (congrFun (eq i) j).symm,ok⟩

theorem half_of_chance {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (e : α ≃ β) (f : α → Prop) (g : β → Prop) (ok : ∀ i, f i → g (e i))
    (low : Draw.chance (fun i => ¬f i) ≤ 1/2) :
    Fintype.card β ≤ 2*(univ.filter g).card := by
  have num : 0 < (Fintype.card α:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Draw.chance_card,div_le_iff₀ num] at low
  have bad : 2*(univ.filter (fun i => ¬f i)).card ≤ Fintype.card α := by
    exact_mod_cast (show 2*((univ.filter (fun i => ¬f i)).card:ℝ) ≤ Fintype.card α by linarith)
  have sum := card_filter_add_card_filter_not f (s := univ)
  rw [card_univ] at sum
  have le : (univ.filter f).card ≤ (univ.filter g).card :=
    card_le_card_of_injOn e (fun i h => mem_filter.mpr ⟨mem_univ _,ok _ (mem_filter.mp h).2⟩)
      e.injective.injOn
  rw [← Fintype.card_congr e]
  omega

theorem tape_transfer (hn : 1 ≤ n) (hp : 0 ≤ p) (small : p ≤ tick x) (xp : 0 ≤ x)
    (cost : extra (n^w) m 2 x ≤ 1/4)
    (risk : pr univ p (fun X => ¬Succeeds D q H a U G F R X) ≤ 1/4) :
    Fintype.card (Tape n m w) ≤ 2*(univ.filter (Supplied (m := m) D q H a U G F R)).card := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have b := subsample (entries w n) (Succeeds D q H a U G F R) m hp small xp
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at b
  exact half_of_chance (Equiv.curry (Fin m) (Fin w) (Fin n)).symm _ _
    (fun _ => read_positions) (b.trans (by linarith))

end
end Designs.Trials
