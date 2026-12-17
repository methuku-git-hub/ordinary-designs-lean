module

public import OrdinaryDesigns.MenuInfluence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Trimming
open Finset Fourier Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t m h q L : ℕ} {K Q H : Family n k} {A W V P : Family n t}
  {e : Face n t} {tiles : Finset (Family n t)}
  {a p c d u D ρ : ℝ}

open Pattern Balance Extension
variable {C J : ℕ} {T : Face n k} {B : Family n t} {F : Family n k}

variable {δ : ℝ}

def target (k t h : ℕ) (p : ℝ) (j : Bool) := if j then chance k t h p else 1-b k t*p

def RichAt (ρ : ℝ) (A : Family n t) (F : Family n k) (e : Face n t) :=
  ρ*Designs.B n k t ≤ (offers A F e).card

def Enough (s : ℝ) (j : Bool) (A : Family n t) (F : Family n k) (e : Face n t)
    (P : Family n t) :=
  s*(offers A F e).card ≤
    (((offers A F e).filter fun T => useful j P e T).card:ℝ)

theorem event_mean (sep : SeparateTiles tiles) (sh : Shape h tiles) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (j : Bool) (i : T ∈ offers A F e) :
    target k t h p j ≤ pr A p (event j tiles e T) := by
  have sub := (mem_filter.mp i).2.2.2
  have sz : (others e T).card ≤ b k t := (card_le_card (erase_subset _ _)).trans (single_size _ _)
  cases j
  · exact can_skip _ _ hp hp' sub sz
  exact can_pick _ sep sh hp hp' sub sz

theorem enough_iff (j : Bool) (r : ℝ) (tiles : Finset (Family n t)) (A X : Family n t)
    (F : Family n k) (e : Face n t) :
    Enough r j A F e (picked (b k t) tiles X) ↔
      r*(offers A F e).card ≤ count (offers A F e) (event j tiles e) X := by
  rw [count_eq]
  rfl

theorem row_tail (ht : t < k) (hn : 2*k ≤ n) (sep : SeparateTiles tiles) (sh : Shape h tiles)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (rp : 0 < ρ)
    (up : 0 < u) (one : cost k t h ρ*u ≤ 1) (budget : 2*(cost k t h ρ)^2*u ≤ δ)
    (A : Family n t) (F : Family n k) (e : Face n t) (j : Bool) :
    pr A p (fun X => RichAt ρ A F e ∧
      ¬Enough (target k t h p j-δ) j A F e (picked (b k t) tiles X)) ≤
      exp (-(u*δ/2*n)) := by
  by_cases good : RichAt ρ A F e
  · have ne : (offers A F e).Nonempty := card_pos.mp (Nat.cast_pos.mp
      ((mul_pos rp (Nat.cast_pos.mpr (Draw.block_pos (by omega) t))).trans_le good))
    apply le_trans _ (Pattern.tail hp hp' up (cost_pos k t h rp).le one budget ne
      (uses j _ tiles e) (fun T _ => menu_small sep sh rp e T)
      (fun x _ => menu_bound ht hn sep sh rp good x)
      (fun T i => event_mean sep sh hp hp' j i))
    exact pr_mono hp hp' fun X _ r => lt_of_not_ge (fun z =>
      r.2 ((enough_iff _ _ _ _ _ _ _).mpr z))
  simp [good,(exp_pos _).le]

theorem menu_limit (t : ℕ) (up : 0 < u) (dp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^t*exp (-(u*δ/2*n)) < 1/2 := by
  have s := Fourier.poly_exp t (by positivity : 0 < u*δ/2)
  exact s.eventually (gt_mem_nhds (by norm_num))

theorem all_rows (ht : t < k) (h : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (rp : 0 < ρ) (dp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (tiles : Finset (Family n t)) (A : Family n t) (F : Family n k),
      SeparateTiles tiles → Shape h tiles →
      ∃ P ⊆ A, RowCap k tiles P ∧ ∀ e, RichAt ρ A F e →
        ∀ j, Enough (target k t h p j-δ) j A F e P := by
  obtain ⟨u,up,one,budget⟩ := Pattern.constants (cost_pos k t h rp) dp
  filter_upwards [menu_limit t up dp,eventually_ge_atTop (2*k)] with n low hn
  intro tiles A F sep sh
  let R := fun X => picked (b k t) tiles X
  let fail (j : Bool) (X : Family n t) := ∃ e, RichAt ρ A F e ∧
    ¬Enough (target k t h p j-δ) j A F e (R X)
  have err (j) : pr A p (fail j) < 1/2 :=
    lt_of_le_of_lt (Trimming.root_bound hp hp'
      (fun e X => RichAt ρ A F e ∧ ¬Enough (target k t h p j-δ) j A F e (R X))
      (fun _ _ h => h) (fun e => row_tail ht hn sep sh hp hp' rp up one budget A F e j)
      (exp_pos _).le) low
  by_contra! no
  have h : (1:ℝ) ≤ pr A p (fail true) + pr A p (fail false) := by
    rw [← pr_true A p]
    apply pr_cases hp hp'
    intro X x _
    obtain ⟨e,y,j,z⟩ := no (R X) ((picked_sub _ _ _).trans x) (cap k tiles X)
    cases j
    · exact Or.inr ⟨e,y,z⟩
    exact Or.inl ⟨e,y,z⟩
  linarith [err true,err false]

end
end Designs.Trimming
