module

public import OrdinaryDesigns.DenseCliques
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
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

open Balance Extension Fourier Trimming
variable {A : Family n t} {e : Face n t} {Y : Finset (Fin n)}
  {M : Finset (Finset (Fin n))} {D J : ℕ} {c β : ℝ}

/-- The lower half of the labelled estimate at a single root. -/
def Supply (A : Family n t) (b : ℕ) (a ε : ℝ) (e : Face n t) :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι] {P : Finset (Finset ι)}
    {U V : Finset ι} {z : ι → Fin n},
    (∀ E ∈ P, E.card = t) → Set.InjOn z ↑U → U.image z = e.val →
    U ⊆ V → V.card ≤ b → (1-ε)*expected n P V U a ≤ (placements A P V U z).card

theorem Supply.cliques (h : Supply A b a ε e) (ht : t ≤ k) (le : k ≤ b)
    (hn : k ≤ n) :
    (1-ε)*scale n k t t a ≤ (completions A k e.val).card * ((k-t).factorial:ℝ) := by
  obtain ⟨V,i,_,v⟩ := exists_subsuperset_card_eq (subset_univ e.val) (e.property.trans_le ht)
    (by simpa using hn : k ≤ (univ : Finset (Fin n)).card)
  have inj : Set.InjOn (id : Fin n → Fin n) ↑e.val := Function.injective_id.injOn
  have q := h (P := V.powersetCard t) (fun _ p => (mem_powersetCard.mp p).2)
    inj image_id i (v.trans_le le)
  rw [clique_labels inj i,expected,clique_requirements i,v,Nat.cast_mul,image_id,e.property] at q
  exact q

theorem scale_pos (ap : 0 < a) (hn : 0 < n) (k t j : ℕ) : 0 < scale n k t j a := by
  unfold scale
  positivity

def density (k t : ℕ) (a : ℝ) := a^(k.choose t-1) / (2*(k-t).factorial)

theorem density_pos (ap : 0 < a) (k t : ℕ) : 0 < density k t a := by
  have fact : (0:ℝ) < (k-t).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold density
  positivity

theorem Supply.lower (h : Supply A b a ε e) (ht : t ≤ k) (le : k ≤ b)
    (hn : k ≤ n) (el : ε ≤ 1/2) (ap : 0 < a) :
    density k t a * (n:ℝ)^(k-t) ≤ (completions A k e.val).card := by
  have fact : (0:ℝ) < (k-t).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have q := h.cliques ht le hn
  rw [scale,Nat.choose_self] at q
  rw [density,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [q,mul_le_mul_of_nonneg_right el
    (show 0 ≤ a^(k.choose t-1)*(n:ℝ)^(k-t) by positivity)]

theorem Supply.many (h : Supply A b a ε e) (ht : t ≤ k) (le : k ≤ b)
    (hn : k ≤ n) (el : ε ≤ 1/2) (ap : 0 < a) (large : 1 ≤ J*density k t a) :
    Many J A (∅ : Family n k) e := by
  rw [Many,row_options,d]
  have q := le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg n) (k-t)) large
  rw [mul_assoc] at q
  have q := q.trans (mul_le_mul_of_nonneg_left (h.lower ht le hn el ap) (Nat.cast_nonneg _))
  exact_mod_cast q

theorem Supply.lower_degree (h : Supply A b a ε e) (ht : t ≤ k) (le : k ≤ b)
    (hn : k ≤ n) (el : ε ≤ 1/2) (ap : 0 < a)
    (cl : 4*c*(k-t).factorial ≤ 1) (m : e ∈ A) :
    c * (2*scale n k t t a) ≤ degree (legal A (∅ : Family n k)) e.val := by
  rw [row_blocks m]
  apply le_trans _ (h.lower ht le hn el ap)
  have fact : (0:ℝ) < (k-t).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [density,div_mul_eq_mul_div,scale,Nat.choose_self]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right cl
    (show 0 ≤ a^(k.choose t-1)*(n:ℝ)^(k-t) by positivity)]

end
end Designs.Pattern
