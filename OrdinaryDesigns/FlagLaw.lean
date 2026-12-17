module

public import OrdinaryDesigns.MarkedEstimate
public import OrdinaryDesigns.LowerTail
public import OrdinaryDesigns.RowEstimates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Draw
open Finset
open scoped BigOperators Classical
noncomputable section

variable {n k t : ℕ}

def numberAt (hk : t ≤ k) (e : Face n t) : Candidate k e ≃ Fin (B n k t) := by
  apply Fintype.equivFinOfCardEq
  rw [Fintype.card_subtype]
  exact full_degree e hk

def byRow (n : ℕ) (hk : t ≤ k) : (Face n t × Fin (B n k t)) ≃ Flag n k t where
  toFun z := ⟨(z.1,((numberAt hk z.1).symm z.2).val),((numberAt hk z.1).symm z.2).property⟩
  invFun z := (row z,numberAt hk (row z) ⟨block z,flag_inc z⟩)
  left_inv := by
    rintro ⟨e,r⟩
    exact Prod.ext rfl ((numberAt hk e).apply_symm_apply r)
  right_inv := by
    rintro ⟨⟨e,T⟩,p⟩
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val ((numberAt hk e).symm_apply_apply ⟨T,p⟩)))

theorem flag_count (hk : t ≤ k) :
    Fintype.card (Flag n k t) = N n t * B n k t := by
  rw [← Fintype.card_congr (byRow n hk),Fintype.card_prod,Fintype.card_fin,face_count]

theorem row_pos (hk : t ≤ k) (hn : k ≤ n) : 0 < N n t := Nat.choose_pos (hk.trans hn)
theorem block_pos (hn : k ≤ n) (t : ℕ) : 0 < B n k t :=
  Nat.choose_pos (Nat.sub_le_sub_right hn t)

theorem nonempty_flag (hk : t ≤ k) (hn : k ≤ n) : Nonempty (Flag n k t) := by
  apply Fintype.card_pos_iff.mp
  rw [flag_count hk]
  exact Nat.mul_pos (row_pos hk hn) (block_pos hn _)

theorem filter_fst {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    (e : (α × β) ≃ γ) (f : γ → α) (eq : ∀ z, f (e z) = z.1) (S : Finset α) :
    (univ.filter fun x => f x ∈ S).card = S.card * Fintype.card β := by
  rw [← card_univ,← card_product]
  symm
  apply card_bij' (fun z _ => e z) (fun x _ => e.symm x)
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(eq z).symm ▸ (mem_product.mp hz).1⟩
  · intro x hx
    rw [← e.apply_symm_apply x] at hx
    exact mem_product.mpr ⟨by simpa only [eq] using (mem_filter.mp hx).2,mem_univ _⟩
  · exact fun z _ => e.symm_apply_apply z
  exact fun x _ => e.apply_symm_apply x

theorem row_mass (hk : t ≤ k) (hn : k ≤ n) (S : Family n t) :
    chance (fun z : Flag n k t => row z ∈ S) = (S.card : ℝ) / N n t := by
  have bp : (0:ℝ) < B n k t := Nat.cast_pos.mpr (block_pos hn _)
  rw [chance_card,filter_fst (byRow n hk) row (fun _ => rfl),Fintype.card_fin,
    flag_count hk,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ bp.ne']

theorem block_mass (hk : t ≤ k) (V : Family n k) :
    chance (fun z : Flag n k t => block z ∈ V) =
      (V.card : ℝ) * b k t / ((N n t : ℝ) * B n k t) := by
  rw [chance_card,filter_fst (flagEquiv n k t) block (fun _ => rfl),Fintype.card_fin,
    flag_count hk,Nat.cast_mul,Nat.cast_mul]

def hits (t : ℕ) (e : Face n t) (z : Flag n k t) : Prop := e.val ⊆ (block z).val

theorem hit_mass (hk : t ≤ k) (hn : k ≤ n) (e : Face n t) :
    chance (hits (k := k) t e) = (b k t : ℝ) / N n t := by
  have bp : (0:ℝ) < B n k t := Nat.cast_pos.mpr (block_pos hn _)
  have eq : hits (k := k) t e = fun z => block z ∈ star univ e := by
    funext z; simp [star,hits]
  rw [eq,block_mass hk,show (star (univ : Family n k) e).card = B n k t from full_degree e hk,
    mul_comm (B n k t : ℝ),mul_div_mul_right _ _ bp.ne']

def together (e f : Face n t) (z : Flag n k t) := hits t e z ∧ hits t f z

theorem together_mass (hk : t < k) (hn : k ≤ n) {e f : Face n t} (ne : e ≠ f) :
    chance (together (k := k) e f) ≤
      (b k t : ℝ) / N n t * (d k t / ((n-t : ℕ) : ℝ)) := by
  let A := (univ : Family n k).filter fun T => e.val ⊆ T.val ∧ f.val ⊆ T.val
  have eq : together (k := k) e f = fun z => block z ∈ A := by
    funext z; simp [A,together,hits]
  have le : ((n-t : ℕ) : ℝ) * A.card ≤ (B n k t : ℝ) * d k t := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (overlap_bound _ ne hk hn)
  have bp : (0:ℝ) < B n k t := Nat.cast_pos.mpr (block_pos hn _)
  have np : (0:ℝ) < N n t := Nat.cast_pos.mpr (row_pos hk.le hn)
  have tp : (0:ℝ) < (n-t : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [eq,block_mass hk.le]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) (b k t)),le]

end
end Designs.Draw
