module

public import OrdinaryDesigns.TileMass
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

def Shape (h : ℕ) (tiles : Finset (Family n t)) :=
  ∀ T ∈ tiles, ∃ H : Finset (Fin n), H.card = h ∧ T = tile t H

theorem touches (sep : SeparateTiles tiles) (B : Family n t) :
    (tiles.filter fun T => ¬Disjoint B T).card ≤ B.card := by
  let R := tiles.filter fun T => ¬Disjoint B T
  choose x a b using fun T : ↥R => not_disjoint_iff.mp (mem_filter.mp T.property).2
  rw [← Fintype.card_coe (s := R),← card_univ]
  apply card_le_card_of_injOn x (fun T _ => a T)
  intro S _ T _ eq
  apply Subtype.ext
  by_contra h
  exact disjoint_left.mp (sep _ (mem_filter.mp S.property).1 _
    (mem_filter.mp T.property).1 h) (b S) (eq.symm ▸ b T)

theorem expand_bound (sep : SeparateTiles tiles) (bound : ∀ T ∈ tiles, T.card ≤ h)
    (B : Family n t) : (expand tiles B).card ≤ (1+h)*B.card := by
  let R := tiles.filter fun T => ¬Disjoint B T
  have c : (R.biUnion id).card ≤ h*B.card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ R, h := sum_le_sum fun _ m => bound _ (mem_filter.mp m).1
      _ ≤ _ := by
        rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (touches sep _)
  rw [add_mul,one_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left c _)

theorem packing_tiles (p : IsPacking t Q) :
    SeparateTiles (Q.image fun B => covered t {B}) := by
  intro V v W w ne
  obtain ⟨B,a,rfl⟩ := mem_image.mp v
  obtain ⟨C,b,rfl⟩ := mem_image.mp w
  apply disjoint_left.mpr
  intro e x y
  have le := (degree_le_delta Q e).trans p
  have eq : B = C := card_le_one.mp le
    _ (mem_filter.mpr ⟨a,by simpa [Thin.cover_mem] using x⟩)
    _ (mem_filter.mpr ⟨b,by simpa [Thin.cover_mem] using y⟩)
  exact ne (by rw [eq])

theorem tile_size_bound (a : Shape h tiles) (m : T ∈ tiles) : T.card ≤ h^t := by
  obtain ⟨U,c,rfl⟩ := a _ m
  rw [tile_size,c]
  exact Nat.choose_le_pow _ _

theorem hood_bound (p : IsPacking t Q) (sep : SeparateTiles tiles) (a : Shape h tiles)
    (B : Family n t) : (hood tiles Q B).card ≤ (2+h^t+2^k)*B.card := by
  have size : ∀ V ∈ Q.image (fun B => covered t {B}), V.card ≤ 2^k := by
    intro V v
    obtain ⟨C,_,rfl⟩ := mem_image.mp v
    have eq : covered t {C} = tile t C.val := by ext; simp [tile,Thin.cover_mem]
    rw [eq,tile_size,C.property]
    exact Nat.choose_le_two_pow _ _
  refine (card_union_le _ _).trans ((Nat.add_le_add
    (expand_bound sep (fun _ m => tile_size_bound a m) B)
    (expand_bound (packing_tiles p) size B)).trans_eq ?_)
  ring

end
end Designs.Fourier
