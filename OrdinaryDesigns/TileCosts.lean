module

public import OrdinaryDesigns.DestroyedSize
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} {n k t s b : ℕ} {S T I : Site n} {U V P : Finset (Site n)}
  {G A D Z : Family n t} {e : Face n t} {w : Face n t → ℝ}
  {a C L ξ ε r : ℝ} {τ : ℕ → ℝ} {v : Site n → ℝ} {K : Site n → Family n t}

variable {past : Site n → Finset (Site n)}

variable {E : Family n t} {B : Face n t → Family n t} {u : Face n t}
  {γ η ρ : ℝ}

open Link Reserve

open Trials Signed
variable {m d : ℕ} {R : Finset (Fin m)} {X Y : Finset (Fin m ↪ Fin n)}
  {f g : Fin m ↪ Fin n}

theorem charge_sites (X : Finset (Fin m ↪ Fin n)) (R : Finset (Fin m)) (S : Site n) :
    ((sites X (points R) S).card:ℝ) = ∑ f ∈ X, tilesAt R f S := by
  rw [sites,card_filter]
  push_cast
  apply sum_congr rfl
  intro f _
  by_cases m : S ⊆ points R f <;> simp [tilesAt,m]

theorem kill_cross (inc : Y ⊆ X) (lt : T.card < t) (R : Finset (Fin m)) (S : Site n) :
    starRows (kill (sample t (points R) X) R Y T) S ⊆ destroyed t R X (S ∪ T) := by
  rw [kill_low lt]
  intro e h
  obtain ⟨m,i⟩ := mem_filter.mp h
  rcases mem_union.mp m with j|j
  · obtain ⟨l,y⟩ := mem_filter.mp j
    obtain ⟨a,f,u,r⟩ := mem_filter.mp l
    exact mem_filter.mpr ⟨a,f,mem_filter.mpr ⟨u,(union_subset i y).trans r⟩,r⟩
  obtain ⟨a,f,u,r⟩ := mem_filter.mp j
  obtain ⟨b,y⟩ := mem_filter.mp u
  exact mem_filter.mpr ⟨a,f,mem_filter.mpr ⟨inc b,union_subset (i.trans r) y⟩,r⟩

theorem low_size (inc : Y ⊆ X) (sep : DisjointCopies t Y) (tr : t ≤ R.card)
    (ap : 0 < a) (al : a ≤ 1) (big : (1+(2:ℝ)^m)*2 ≤ C)
    (upper : StarBound (sample t (points R) X) a) (l : S.card < t) :
    mass (charged (sample t (points R) X) a) (kill (sample t (points R) X) R Y S) ≤
      C*reference t a S := by
  let G := sample t (points R) X
  rw [kill_low l]
  apply (below_card _ (fun e => (weights G ap al e).2)).trans
  have b := (card_union_le (starRows G S) (destroyed t R Y S)).trans
    (Nat.add_le_add_left ((destroyed_size _ _ _ _).trans
      (Nat.mul_le_mul_left _ (star_sites inc sep tr l.le))) _)
  rw [← star_degree] at b
  apply (Nat.cast_le.mpr b).trans
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← one_add_mul]
  have h := upper S (mem_filter.mpr ⟨mem_univ _,l⟩)
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+(2:ℝ)^m)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right big (by unfold reference; positivity)

theorem star_weight (G : Family n t) (a : ℝ) (S : Site n) :
    mass (charged G a) (starRows G S) = degree G S := by
  have q (e) (m : e ∈ starRows G S) : charged G a e = 1 := ite_eq_left (mem_filter.mp m).1
  rw [mass,sum_congr rfl q,sum_const,nsmul_eq_mul,mul_one,star_degree]

theorem half_star (cnt : Counts G b a ε) (el : ε ≤ 1/2) (tb : t ≤ b) (bn : b ≤ n)
    (ap : 0 < a) (l : S.card < t) :
    reference t a S ≤ 2*t.factorial*(degree G S:ℝ) := by
  have d := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le t S.card))) (Nat.cast_nonneg (α := ℝ) (degree G S))
  have r := (cnt.stars l tb (tb.trans bn)).1.trans d
  unfold reference
  linarith only [r,mul_le_mul_of_nonneg_right el
    (by positivity : 0 ≤ a*n^(t-S.card))]

theorem heavy_kill (cnt : Counts G b a ε) (el : ε ≤ 1/2) (tb : t ≤ b) (bn : b ≤ n)
    (ap : 0 < a) (al : a ≤ 1) (big : 2*(t.factorial:ℝ) ≤ C)
    (R : Finset (Fin m)) (Y : Finset (Fin m ↪ Fin n)) (l : S.card < t) :
    reference t a S ≤ C * mass (charged G a) (starRows (kill G R Y S) S) := by
  have s : starRows G S ⊆ starRows (kill G R Y S) S := by
    intro e h
    exact mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ h),(mem_filter.mp h).2⟩
  apply (half_star cnt el tb bn ap l).trans
  rw [← star_weight G a S]
  have p := fun e => (weights G ap al e).1
  exact mul_le_mul big (mono p s) (nonneg p _) ((by positivity : 0 ≤ 2*(t.factorial:ℝ)).trans big)

end
end Designs.Prune
