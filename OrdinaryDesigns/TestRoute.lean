module

public import OrdinaryDesigns.TestDraw
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Fourier Signed Cut Pattern
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

variable {i : Pick n t} {F : Face n t → Site n} {y : Face n t}

variable {r : Face n (2*t)} {P : Pick n t → Prop} {D : ℝ} {q : ℕ}

def branch (S X : Site n) (P : Pick n t → Prop) (r : Face n (2*t)) (H : Site n)
    (i : Pick n t) :=
  finish S i = X ∧ P i ∧ i.1 = r ∧ stage i.1.val S i.2.1 = H

def cost (n k t b q h : ℕ) (a : ℝ) :=
  fee b / (n:ℝ)^(2*t) *
    ((fee b / scale n k t t a)^q * (fee b / scale n (h+(k+t)) t h a))

theorem Setup.branch_cost (h : Setup G k (width k t) a δ)
    (s : S.card ≤ t) (x : X.card ≤ width k t) (l : H.card+(k+t) ≤ width k t) :
    h.draw.prob (branch S X P r H) ≤
      cost n k t (width k t) (keys t r.val S).card H.card a := by
  let C := fun i : Pick n t =>
    i.1 = r ∧ (∀ y ∈ keys t r.val S, i.2.1 y ∈ X.powerset) ∧ i.2.2 H = X
  have m : h.draw.prob (branch S X P r H) ≤ h.draw.prob C := by
    apply Law.mono
    rintro i hi ⟨e,_,u,v⟩
    subst r X H
    exact ⟨rfl,fun y m => mem_powerset.mpr
      ((stage_block _ m).trans ((h.valid hi).inside s)),rfl⟩
  apply m.trans
  unfold C Setup.draw
  rw [Law.pair h.anchors (h.blocks.prod h.enlarge) (· = r)
        (fun j => (∀ y ∈ keys t r.val S, j.1 y ∈ X.powerset) ∧ j.2 H = X),
      Law.pair h.blocks h.enlarge (fun f => ∀ y ∈ keys t r.val S, f y ∈ X.powerset)
        (fun f => f H = X),cost]
  exact mul_le_mul (h.root_chance r)
    (mul_le_mul (h.block_chance _ x) (h.last_chance l x)
      (Law.prob_nn _ _) (pow_nonneg (div_nonneg (fee_pos _).le (scale_pos h.ap h.np _ _ _).le) _))
    (mul_nonneg (Law.prob_nn _ _) (Law.prob_nn _ _))
    (div_nonneg (fee_pos _).le (by positivity))

def multiplicity (b : ℕ) : ℝ := 2^b * 2^b

theorem Setup.routes (h : Setup G k (width k t) a δ) (s : S.card ≤ t)
    (x : X.card ≤ width k t) (dp : 0 ≤ D)
    (bound : ∀ i, ValidPick G k (width k t) i → finish S i = X → P i →
      cost n k t (width k t) (keys t i.1.val S).card (stage i.1.val S i.2.1).card a ≤ D) :
    h.draw.prob (fun i => finish S i = X ∧ P i) ≤ multiplicity (width k t)*D := by
  let T := tile (2*t) X ×ˢ X.powerset
  let V := fun j : Face n (2*t) × Site n => branch S X P j.1 j.2
  have nT : (T.card:ℝ) ≤ multiplicity (width k t) := by
    unfold T multiplicity
    rw [card_product,tile_size,card_powerset]
    exact_mod_cast Nat.mul_le_mul ((Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) x)) (Nat.pow_le_pow_right (by decide) x)
  apply le_trans _ (mul_le_mul_of_nonneg_right nT dp)
  apply Law.cover_bound (V := V)
  · rintro i m ⟨e,p⟩
    subst X
    have j := (h.valid m).inside s
    exact ⟨⟨i.1,stage i.1.val S i.2.1⟩,mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,subset_union_left.trans ((stage_core _ _ _).trans j)⟩,
      mem_powerset.mpr j⟩,rfl,p,rfl,rfl⟩
  rintro ⟨r,H⟩ _
  change h.draw.prob (branch S X P r H) ≤ _
  by_cases m : ∃ i ∈ h.draw.support, branch S X P r H i
  · obtain ⟨i,hi,e,p,u,v⟩ := m
    subst r H
    exact (h.branch_cost s x (stage_width i.1.property s (h.valid hi).1)).trans
      (bound i (h.valid hi) e p)
  rw [Law.zero (fun i a b => m ⟨i,a,b⟩)]
  exact dp

end
end Designs.Testing
