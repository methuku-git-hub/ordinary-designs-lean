module

public import OrdinaryDesigns.MarkedTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Draw
open Finset Real
open scoped Classical
noncomputable section

variable {n k t d L C w h m l J K : ℕ} {e f : Face n t} {F : Family n k}
    {D : Fixing (Flag n k t) d} {r : ℝ}

def facesAt (t : ℕ) (T : Face n k) := (univ : Family n t).filter fun e => e.val ⊆ T.val

theorem faces_size (t : ℕ) (T : Face n k) : (facesAt t T).card = b k t := by
  have h := Fintype.card_congr (numbering t T)
  rw [Fintype.card_subtype,Fintype.card_fin] at h
  exact h

/-- The cost of extending a path once. L bounds the number of positions
which may already have been revealed. -/
def price (n k t d L : ℕ) := ((L : ℝ) + d * ((b k t : ℝ) / N n t)) * b k t

theorem price_nonneg (n k t d L : ℕ) : 0 ≤ price n k t d L := by
  unfold price; positivity

def link (e f : Face n t) (x : Word n k t d) :=
  ∃ j, hits t e (x j) ∧ hits t f (x j)

theorem link_probe (hk : t ≤ k) (hn : k ≤ n) (used : D.used.card ≤ L)
    (e : Face n t) (P : Face n t → Word n k t d → Prop) (hr : 0 ≤ r)
    (cost : ∀ f, ∀ D' : Fixing (Flag n k t) d, D'.used.card ≤ D.used.card+1 →
      D'.prob (P f) ≤ r) :
    D.prob (fun x => ∃ f, link e f x ∧ P f x) ≤ price n k t d L * r := by
  let : Nonempty (Flag n k t) := nonempty_flag hk hn
  have p := D.probe (Q := fun x => ∃ f, link e f x ∧ P f x)
    (A := hits t e) (P := fun u x => ∃ f ∈ facesAt t (block u), P f x)
    (by
      rintro x ⟨f,⟨j,h1,h2⟩,hf⟩
      exact ⟨j,h1,f,mem_filter.mpr ⟨mem_univ _,h2⟩,hf⟩)
    (show 0 ≤ (b k t : ℝ)*r by positivity)
    (by
      intro u _ D' le
      rw [← faces_size t (block u)]
      exact D'.cover (P := P) (fun _ h => h) (fun f _ => cost f D' le))
  rw [hit_mass hk hn] at p
  rw [price,mul_assoc]
  exact p.trans (mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr used) le_rfl) (by positivity))

theorem path_probe (hk : t ≤ k) (hn : k ≤ n) (used : D.used.card + 2 ≤ L)
    (e : Face n t) (P : Face n t → Word n k t d → Prop) (hr : 0 ≤ r)
    (cost : ∀ f, ∀ D' : Fixing (Flag n k t) d, D'.used.card ≤ D.used.card+2 →
      D'.prob (P f) ≤ r) :
    D.prob (fun x => ∃ f, near (H (history x) d) e f ∧ P f x) ≤
      price n k t d L ^ 2 * r := by
  rw [sq,mul_assoc]
  have h := link_probe hk hn (D := D) (L := L) (by omega) e
    (fun u x => ∃ f, link u f x ∧ P f x)
    (mul_nonneg (price_nonneg _ _ _ _ _) hr) (by
      intro u D' le
      exact link_probe hk hn (L := L) (D := D') (by omega) u P hr fun f D'' hu =>
        cost f D'' (by omega))
  apply le_trans _ h
  apply D.prob_mono
  rintro x ⟨f,⟨T,ht,U,hu,g,gt,gu⟩,ok⟩
  obtain ⟨hT,et⟩ := mem_filter.mp ht
  obtain ⟨hU,fu⟩ := mem_filter.mp hu
  obtain ⟨i,_,rfl⟩ := mem_history.mp hT
  obtain ⟨j,_,rfl⟩ := mem_history.mp hU
  exact ⟨g,⟨i,et,gt⟩,f,⟨j,gu,fu⟩,ok⟩

/-- Record w additional distinct endpoints. S consists of those already
chosen. Only after the paths have been revealed do we test the marks. -/
def cluster (h m C l : ℕ) (e : Face n t) (S : Family n t) : ℕ → Word n k t d → Prop
  | 0, x => S ⊆ exceptional l h m C x
  | w+1, x => ∃ f, near (H (history x) d) e f ∧ f ∉ S ∧
      cluster h m C l e (insert f S) w x

theorem cluster_of_many (h m C l : ℕ) (e : Face n t) {S : Family n t}
    {x : Word n k t d} (sub : S ⊆ exceptional l h m C x)
    (many : S.card+w ≤ (neighbors (exceptional l h m C x) (H (history x) d) e).card) :
    cluster h m C l e S w x := by
  induction w generalizing S with
  | zero => exact sub
  | succ w ih =>
    let V := neighbors (exceptional l h m C x) (H (history x) d) e
    have ns : ¬ V ⊆ S := fun ss => by have := card_le_card ss; unfold V at this; omega
    obtain ⟨f,hf,fs⟩ := not_subset.mp ns
    obtain ⟨fe,_,path⟩ := mem_filter.mp hf
    exact ⟨f,path,fs,ih (insert_subset fe sub) (by rw [card_insert_of_notMem fs]; omega)⟩

theorem cluster_estimate (hk : t ≤ k) (hn : k ≤ n) (ld : l ≤ d)
    (e : Face n t) {θ : ℝ} (ht : 0 ≤ θ) {S : Family n t} (size : S.card + w = C)
    (used : D.used.card + 2*w ≤ 2*C) (h m : ℕ) :
    D.prob (cluster h m C l e S w) ≤
      (price n k t d (2*C) ^ 2)^w * markCost n t h m C C l θ := by
  induction w generalizing D S with
  | zero =>
    rw [pow_zero,one_mul]
    exact exceptional_tail hk hn ld ht (by simpa using size) D (by omega) _ _ _
  | succ w ih =>
    rw [pow_succ',mul_assoc]
    apply path_probe hk hn (L := 2*C) (D := D) (by omega) e
      (fun f x => f ∉ S ∧ cluster h m C l e (insert f S) w x)
      (mul_nonneg (pow_nonneg (sq_nonneg _) _) (exp_pos _).le)
    intro f D' le
    by_cases fs : f ∈ S
    · simp only [Fixing.prob,chance,fs,not_true_eq_false,false_and,bit_no not_false,
        expect_const_zero]
      exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (exp_pos _).le
    exact (D'.prob_mono fun _ h => h.2).trans
      (ih (D := D') (S := insert f S) (by rw [card_insert_of_notMem fs]; omega) (by omega))

end
end Designs.Draw
