module

public import OrdinaryDesigns.SamplePairs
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

variable {M s : ℕ} [NeZero M] {ξ : ℝ}

/-- Inputs on the dense family after reserving the extension rows. -/
structure DenseTests (M : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A P : Family n t)
    (K : Family n k) (c D : ℝ) : Prop where
  inc : covered t K ⊆ A
  free : Disjoint (covered t K) P
  one : RowCap k tiles P
  upper : (delta t K:ℝ) ≤ D
  lower : ∀ e ∈ A \ P, c*D ≤ degree K e.val
  detects : Detect M tiles A K (c*D)

/-- Only the small deletion set and an available subfamily are needed
for subsequent extensions and packing selection. -/
def Sampled (M : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A : Family n t)
    (K : Family n k) (ξ r : ℝ) (Q : Family n k) :=
  ∃ V ⊆ A, ∃ S : Finset (Family n t), Retains tiles S A V ∧
    (∀ e ∈ V, ∃ T ∈ S, e ∈ T) ∧ (delta (t-1) (A \ V):ℝ) ≤ ξ*n ∧
    ∃ Y ⊆ K, Y ⊆ Q ∧ covered t Y ⊆ V ∧
      ∃ z : ℝ, 1 ≤ z ∧ (delta t Y:ℝ) ≤ z ∧ Detect M S V Y (r*z)

theorem sampled_mono (sub : Q ⊆ H) (h : Sampled M tiles A K ξ u Q) :
    Sampled M tiles A K ξ u H := by
  obtain ⟨V,v,S,ret,cover,size,Y,y,q,r⟩ := h
  exact ⟨V,v,S,ret,cover,size,Y,y,q.trans sub,r⟩

theorem row_accuracy (dense : DenseTests M tiles A P K c D)
    (hp : 0 ≤ p) (cp : c ≤ 1) (m : e ∈ A \ P)
    (good : e ∉ bad t K p (2*(c/8*(p*D))) Q) :
    3*(c*(p*D))/4 ≤ degree Q e.val ∧ (degree Q e.val:ℝ) ≤ 2*(p*D) := by
  let x := (degree Q e.val:ℝ) - degree K e.val*p
  have z : |x| < 2*(c/8*(p*D)) := lt_of_not_ge fun a => good (mem_filter.mpr ⟨mem_univ _,a⟩)
  obtain ⟨l,r⟩ := abs_lt.mp z
  unfold x at l r
  have u := (Nat.cast_le.mpr (degree_le_delta K e)).trans dense.upper
  have dp := (Nat.cast_nonneg _).trans dense.upper
  constructor
  · linarith [mul_le_mul_of_nonneg_right (dense.lower _ m) hp]
  linarith [mul_le_mul_of_nonneg_right u hp,
    mul_le_mul_of_nonneg_right cp (mul_nonneg hp dp)]

theorem sample_ok (ht : t ≤ k) (tp : 1 ≤ t)
    (sep : SeparateTiles tiles) (sh : Shape h tiles) (large : 2*b k t*t*(k-t) ≤ h)
    (sub : ∀ T ∈ tiles, T ⊆ A) (cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T)
    (dense : DenseTests M tiles A P K c D) (hp : 0 ≤ p) (cp : 0 < c) (cs : c ≤ 1)
    (scale : 1 ≤ p*D) (q : Q ⊆ K) (co : Draw.Codegrees L t Q)
    (size : (delta (t-1) (expand tiles (bad t K p (2*(c/8*(p*D))) Q)):ℝ) ≤ ξ*n)
    (few : LocalBad tiles K p (2*(c/8*(p*D))) m Q)
    (high : ConnectedDetection M tiles A Q s (c*(p*D)/2))
    (pay : 8*((s:ℝ)+1)*(L+(1+(h:ℝ)^t)*(2*m)*L) ≤ c*(p*D)) :
    Sampled M tiles A K ξ (c/16) Q := by
  let B := bad t K p (2*(c/8*(p*D))) Q
  let V := A \ expand tiles B
  let N := L+(1+h^t)*(2*m)*L
  have keep := retains sep sub B
  have v : A \ V ⊆ expand tiles B := fun _ z => by_contra fun b =>
    (mem_sdiff.mp z).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp z).1,b⟩)
  have inc : trim Q V ⊆ Q := filter_subset _ _
  have dp : 0 < p*D := by linarith
  have bd (e) (i : e ∈ V \ P) : 3*(c*(p*D))/4 ≤ degree Q e.val ∧
      (degree Q e.val:ℝ) ≤ 2*(p*D) := by
    obtain ⟨w,no⟩ := mem_sdiff.mp i
    exact row_accuracy dense hp cs (mem_sdiff.mpr ⟨(mem_sdiff.mp w).1,no⟩)
      (fun g => (mem_sdiff.mp w).2 (mem_union_left _ g))
  have loss (e) (i : e ∈ V) : degree (Q \ trim Q V) e.val ≤ N :=
    (loss_per_row sep sh ((Thin.cover_le q).trans dense.inc) co (few e).le i).trans
      (Nat.le_add_left _ _)
  have z : 8*((s:ℝ)+1)*N ≤ c*(p*D) := by unfold N; push_cast; exact pay
  refine ⟨V,keep.sub,kept tiles B,keep,kept_cover cover B,?_,trim Q V,inc.trans q,inc,
    trim_rows _ _,2*(p*D),by linarith,
    trim_degree (dense.free.mono_left (Thin.cover_le q)) (by positivity) (fun e i => (bd e i).2),?_⟩
  · apply le_trans _ size
    apply Nat.cast_le.mpr
    exact Finset.sup_le fun e _ => (degree_mono v e.val).trans (degree_le_delta _ _)
  have co' : Draw.Codegrees N t Q := fun e f ne => (co e f ne).trans (Nat.le_add_right _ _)
  apply retained_detection ht tp sh large dense.one sep sub cover keep inc
    (trim_codegrees V co') (by positivity) _ loss _ high
  · intro e i
    have x : (degree Q e.val:ℝ) ≤ degree (trim Q V) e.val + (N:ℝ) := by
      exact_mod_cast (trim_loss Q V e).le.trans (Nat.add_le_add_left (loss _ (mem_sdiff.mp i).1) _)
    linarith [(bd e i).1,mul_pos cp dp]
  nlinarith [mul_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ _) (Nat.cast_nonneg N : (0:ℝ) ≤ _)]

end
end Designs.Trimming
