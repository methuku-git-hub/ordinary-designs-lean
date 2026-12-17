module

public import OrdinaryDesigns.TestSetup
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

variable (h : Setup G k b a δ)

def Setup.anchors (h : Setup G k b a δ) := Law.uniform univ h.roots

def Setup.blocks (h : Setup G k b a δ) :=
  Law.table (fun y : Face n t => completions G k y.val) h.rows

def Setup.enlarge (h : Setup G k b a δ) :=
  Law.table (finalOptions G k b) h.final

def Setup.draw (h : Setup G k b a δ) :=
  h.anchors.prod (h.blocks.prod h.enlarge)

theorem Setup.valid (m : i ∈ h.draw.support) : ValidPick G k b i :=
  ⟨(Law.mem_table h.rows i.2.1).mp (mem_product.mp (mem_product.mp m).2).1,
    (Law.mem_table h.final i.2.2).mp (mem_product.mp (mem_product.mp m).2).2⟩

theorem Setup.root_chance (r : Face n (2*t)) :
    h.anchors.prob (· = r) ≤ fee b / (n:ℝ)^(2*t) := by
  apply (Law.one h.roots r).trans
  rw [card_univ,face_count,N]
  have np := h.np
  have hp : (0:ℝ) < (n.choose (2*t):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (h.rb.trans h.hn))
  rw [div_le_div_iff₀ hp (by positivity),one_mul]
  exact h.initial.trans (mul_le_mul_of_nonneg_right (fee_lower h.rb) hp.le)

include h in
theorem Setup.option_chance (s : Y.card ≤ j) (l : j ≤ b) (x : X.card ≤ b) :
    (X.powerset.card:ℝ) / (completions G j Y).card ≤ fee b / scale n j t Y.card a := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (h.nonempty s l)))
    (scale_pos h.ap h.np _ _ _),card_powerset,Nat.cast_pow,Nat.cast_ofNat,fee,mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) x) (h.lower s l)
    (scale_pos h.ap h.np _ _ _).le (by positivity)

theorem Setup.block_chance (T : Family n t) (x : X.card ≤ b) :
    h.blocks.prob (fun f => ∀ y ∈ T, f y ∈ X.powerset) ≤
      (fee b / scale n k t t a)^T.card := by
  apply Law.restrict
  intro y _
  have q := h.option_chance (y.property.trans_le h.ht) h.kb x
  rw [y.property] at q
  exact q

theorem Setup.last_chance (l : H.card + (k+t) ≤ b) (x : X.card ≤ b) :
    h.enlarge.prob (fun f => f H = X) ≤ fee b / scale n (H.card + (k+t)) t H.card a := by
  apply (Law.single h.final H X).trans
  rw [finalOptions,ite_eq_left l]
  refine le_trans ?_ (h.option_chance (Nat.le_add_right _ _) l x)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_pos.mpr (powerset_nonempty X)

end
end Designs.Testing
