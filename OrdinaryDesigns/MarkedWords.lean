module

public import OrdinaryDesigns.GraphSauer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Words
open Finset Real Coin
open scoped Classical
noncomputable section

variable {ι α : Type} {P : Finset ι → Prop} {b σ : ℝ} {D S : Finset ι}

theorem deletion_exists (h : P ∅) (D : Finset ι) :
    ∃ n : ℕ, ∃ S, P S ∧ (D \ S).card = n :=
  ⟨_,∅,h,rfl⟩

def distance (h : P ∅) (D : Finset ι) := Nat.find (deletion_exists h D)

theorem attain (h : P ∅) (D : Finset ι) :
    ∃ S, P S ∧ (D \ S).card = distance h D :=
  Nat.find_spec (deletion_exists h D)

theorem distance_le (h : P ∅) (D : Finset ι) (s : P S) :
    distance h D ≤ (D \ S).card :=
  Nat.find_min' (deletion_exists h D) ⟨S,s,rfl⟩

theorem changes [Fintype ι] (h : P ∅) : LocalChange univ 1 (fun D => (distance h D : ℝ)) := by
  intro x V
  obtain ⟨U,hu,eq⟩ := attain h V
  obtain ⟨T,ht,a⟩ := attain h (insert x V)
  have left : distance h V ≤ distance h (insert x V) :=
    (distance_le h V ht).trans ((card_le_card (sdiff_subset_sdiff (subset_insert x V)
      (Subset.refl T))).trans_eq a)
  have sub : insert x V \ U ⊆ insert x (V \ U) := by
    intro y hy
    obtain ⟨i,n⟩ := mem_sdiff.mp hy
    exact mem_insert.mpr ((mem_insert.mp i).imp_right fun v => mem_sdiff.mpr ⟨v,n⟩)
  have right := (distance_le h (insert x V) hu).trans ((card_le_card sub).trans (card_insert_le _ _))
  rw [eq] at right
  rw [ite_eq_left (mem_univ x),abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr left)),sub_le_iff_le_add']
  exact_mod_cast right

theorem close_sets [Fintype ι] (h : P ∅) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (pos : 0 < σ) (le : σ ≤ 1)
    (lower : exp (-(σ^2 * Fintype.card ι)) ≤ pr univ b P) :
    pr univ b (fun D => 4*σ*Fintype.card ι ≤ (distance h D : ℝ)) ≤
      exp (-(σ^2 * Fintype.card ι)) := by
  let f (D : Finset ι) := (distance h D : ℝ)
  let μ := mean univ b f
  let n := (Fintype.card ι : ℝ)
  have up : n * (b*σ^2) ≤ σ^2*n := by
    rw [mul_comm (σ^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hb') (Nat.cast_nonneg _)
  have m : μ ≤ 2*σ*n := by
    have c : pr univ b P ≤ pr univ b (fun D => σ*μ ≤ -σ*(f D - μ)) := by
      apply pr_mono hb hb'
      intro D _ d
      have z : distance h D = 0 := Nat.eq_zero_of_le_zero (by simpa using distance_le h D d)
      simp [f,z]
    have l := one_side hb hb' (Subset.refl _) (changes h)
      (a := -σ) (by simpa [abs_of_pos pos]) (σ*μ)
    rw [card_univ,abs_neg,abs_of_pos pos,mul_one] at l
    have q := exp_le_exp.mp (lower.trans (c.trans l))
    change -(σ^2*n) ≤ n*(b*σ^2) - σ*μ at q
    apply le_of_mul_le_mul_left _ pos
    linarith
  have l := one_side hb hb' (Subset.refl _) (changes h)
    (a := σ) (by simpa [abs_of_pos pos]) (2*σ^2*n)
  rw [card_univ,abs_of_pos pos,mul_one] at l
  refine (pr_mono hb hb' ?_).trans (l.trans (exp_le_exp.mpr ?_))
  · intro D _ d
    change 4*σ*n ≤ f D at d
    change 2*σ^2*n ≤ σ*(f D - μ)
    linarith [mul_le_mul_of_nonneg_left m pos.le,mul_le_mul_of_nonneg_left d pos.le]
  change n*(b*σ^2)-2*σ^2*n ≤ -(σ^2*n)
  linarith

variable [Fintype ι] [Fintype α] {E : Finset (α × α)} {L : Finset (ι → α)}

theorem zero_cert (conn : Connected E) (p : 2 ≤ Fintype.card α) (ne : L.Nonempty) :
    Cert E univ L ∅ := by
  obtain ⟨w,hw⟩ := ne
  choose e ok hit using (fun i => meets conn p (w i))
  refine ⟨e,fun i _ _ => ok i,fun _ => ⟨w,hw,?_⟩⟩
  intro i _
  rw [ite_eq_right (notMem_empty i)]
  exact (hit i).imp Eq.symm Eq.symm

/-- A marking can satisfy a prescribed pruning condition while sacrificing
at most 4σ times the number of positions to obtain the word certificate. -/
theorem select (conn : Connected E) (p : 2 ≤ Fintype.card α)
    (pos : 0 < σ) (le : σ ≤ 1)
    (size : (Fintype.card α : ℝ)^Fintype.card ι * exp (-(σ^2 * Fintype.card ι)) ≤ L.card)
    (mark : exp (-(σ^2 * Fintype.card ι)) < pr univ (1 / Fintype.card α) P) :
    ∃ D, P D ∧ ∃ S ⊆ D, Cert E univ L S ∧ ((D \ S).card : ℝ) < 4*σ*Fintype.card ι := by
  have a : (2:ℝ) ≤ Fintype.card α := by exact_mod_cast p
  have b : 0 < (Fintype.card α : ℝ) := by linarith
  have ne : L.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (by positivity) size))
  have h := zero_cert conn p ne
  have hb : 0 ≤ 1/(Fintype.card α : ℝ) := by positivity
  have hb' : 1/(Fintype.card α : ℝ) ≤ 1 := (div_le_iff₀ b).mpr (by linarith)
  have c := close_sets h hb hb' pos le (le_of_mul_le_mul_left
    (size.trans (sauer conn p L)) (by positivity))
  by_contra no
  refine mark.not_ge ((pr_mono hb hb' ?_).trans c)
  intro D _ d
  obtain ⟨T,t,eq⟩ := attain h D
  apply le_of_not_gt
  intro a
  have same : D \ (D ∩ T) = D \ T := by ext; simp
  exact no ⟨D,d,D ∩ T,inter_subset_left,down conn p inter_subset_right t,by rw [same,eq]; exact a⟩

end
end Designs.Words
