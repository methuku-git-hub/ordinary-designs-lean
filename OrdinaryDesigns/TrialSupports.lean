module

public import OrdinaryDesigns.TrialPrice
public import OrdinaryDesigns.UniversalWords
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

open Words Residual Reserve

variable {F X : Family n k} {G : Family n t}
  {α ι : Type} [Fintype ι] {E : Finset (α × α)}
  {mask : ι → α → Family n t} {d : Layout E F mask} {z : Tape n m w}
  {S : Finset ι} {f : ι → α × α}
  {R : Finset (Family n t) → Family n t → Prop}

/-- Each auxiliary block lies entirely in the points drawn at its trial. -/
def Drawn (z : Tape n m w) (d : Layout E F mask) :=
  ∃ i : ι ↪ Fin m, ∀ j e, e ∈ E → ∀ u ∈ (d.aux j e).val, ∃ a, z (i j,a) = u

theorem drawn_test (draw : Drawn z d) (edges : ∀ i ∉ S, f i ∈ E)
    (sub : T ⊆ d.extra S f) : Can z T := by
  obtain ⟨i,h⟩ := draw
  choose j good using fun B : ↥T => mem_image.mp (sub B.property)
  refine ⟨fun B => i (j B),?_,?_⟩
  · intro B C e
    have eq := i.injective e
    exact Subtype.ext ((good B).2.symm.trans
      ((congrArg (fun a => d.aux a (f a)) eq).trans (good C).2))
  intro B u hu
  apply h _ _ (edges _ (mem_sdiff.mp (good B).1).2)
  rwa [(good B).2]

/-- R is a property of the surviving tiles and may impose further
requirements for the third sample. -/
def Prepared (G : Family n t) (F : Family n k)
    (R : Finset (Family n t) → Family n t → Prop) (X : Family n k) :=
  ∃ tiles A J, R tiles A ∧ A ⊆ G ∧ J ⊆ G ∧ Disjoint J A ∧ Universal tiles A J F X

theorem prepared_mono {Y : Family n k} (s : X ⊆ Y) (h : Prepared G F R X) :
    Prepared G F R Y := by
  obtain ⟨tiles,A,B,a,b,c,e,u⟩ := h
  exact ⟨tiles,A,B,a,b,c,e,fun V sub states => fill_mono s (u V sub states)⟩

theorem support_cost (draw : Drawn z d) {G' : Family n t} (inc : G' ⊆ G)
    (retained : R (S.image d.tile) (d.rows S)) (h : d.Supports G' X S) :
    PaidBy t Can (Prepared G F R) z X := by
  obtain ⟨f,edges,rows,B,b,dj,support⟩ := h
  refine ⟨_,(d.extra_ok S f edges).2.1,fun _ sub _ => drawn_test draw edges sub,
    _,_,_,retained,rows.trans inc,b.trans inc,dj,support⟩

open Real
variable {D H q κ M : ℕ}

/-- The dense input concerns only the first colour and the common host
after residual cells have been removed. -/
def Rich [Fintype α] (mask : ι → α → Family n t) (G : Family n t)
    (F : Family n k) (σ : ℝ) (D : ℕ) (B : Family n k) :=
  ∃ G' ⊆ G, ∃ L, Realises mask G' F B L ∧
    2^(n^t/D) * ((Fintype.card α : ℝ)^Fintype.card ι *
      exp (-(σ^2 * Fintype.card ι))) ≤ L.card

def Prunable (tile : ι → Family n t) (σ : ℝ)
    (R : Finset (Family n t) → Family n t → Prop) (Y : Finset ι) :=
  ∀ V ⊆ Y, ((Y \ V).card : ℝ) < 4*σ*Fintype.card ι →
    ∃ S ⊆ V, R (S.image tile) (S.biUnion tile)

theorem first_sample [Fintype α] {σ : ℝ}
    (ht : t ≤ k) (tp : 1 ≤ t) (hq : 1 ≤ q) (hd : 1 ≤ D) (hp : 1 ≤ H)
    (big : 2^(κ*(q*width H M (q*D))) < n)
    (draw : Drawn z d) (conn : Connected E) (card : 2 ≤ Fintype.card α)
    (pos : 0 < σ) (le : σ ≤ 1)
    (supply : SpreadSupply t q H (Rich mask G F σ D))
    (mark : exp (-(σ^2 * Fintype.card ι)) <
      pr univ (1 / Fintype.card α) (Prunable d.tile σ R)) :
    Reliable t κ M (PaidBy t Can (Prepared G F R) z) := by
  refine (approximate ht tp hq hd hp big supply).mono ?_
  rintro X ⟨B,⟨G',inc,L,h,size⟩,missing⟩
  have b : (2 : ℝ)^(B \ X).card ≤ 2^(n^t/D) :=
    pow_le_pow_right₀ (by norm_num) missing
  obtain ⟨Y,ok,V,sub,loss,valid⟩ := d.activate ht conn card pos le h
    ((mul_le_mul_of_nonneg_right b (by positivity)).trans size) mark
  obtain ⟨S,s,r⟩ := ok V sub loss
  exact support_cost draw inc r (valid S s)

end
end Designs.Trials
