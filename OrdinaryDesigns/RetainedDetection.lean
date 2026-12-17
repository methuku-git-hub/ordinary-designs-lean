module

public import OrdinaryDesigns.DetectionLoss
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

variable {K H : Family n k} {X : Finset (Tag n t k M)} {γ p η : ℝ}

variable {P : Family n t} {L s h : ℕ} {kept : Finset (Family n t)}

/-- Large components lose few tests per row. For a small component,
count blocks meeting exactly one of its nonzero rows. No selected block
can contribute to two different components of the larger sample. -/
theorem retained_detection (ht : t ≤ k) (tp : 1 ≤ t) (sh : Shape h tiles)
    (large : 2*b k t*t*(k-t) ≤ h) (one : RowCap k tiles P)
    (sep : SeparateTiles tiles) (sub : ∀ T ∈ tiles, T ⊆ A)
    (cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T)
    (keep : Retains tiles kept A V) (q : Q ⊆ K)
    (co : Draw.Codegrees L t Q) (gp : 0 ≤ γ)
    (deg : ∀ e ∈ V \ P, 2*γ + s*L ≤ degree Q e.val)
    (loss : ∀ e ∈ V, degree (K \ Q) e.val ≤ L)
    (scale : γ + L ≤ c) (high : ConnectedDetection M tiles A K s c) :
    Detect M kept V Q γ := by
  intro f a
  have inc := rep_support a
  obtain ⟨U,m,rfl⟩ := split_rep sep K (keep.rep a)
  rw [weight_total m,detects_subset m q,Nat.cast_sum,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro g i
  have b := (support_part m i).trans inc
  obtain ⟨z,link⟩ := member m i
  rcases le_total (wt g) s with small|big
  · exact short_detection co small (rep_half ht tp sh large one sep sub cover z) gp
      fun e j => deg _ (sdiff_subset_sdiff b (Subset.refl P) j)
  exact long_detection (fun e j => loss _ (b j)) scale (high _ z link big)

def trim (K : Family n k) (V : Family n t) :=
  K.filter fun T => covered t {T} ⊆ V

theorem trim_rows (K : Family n k) (V : Family n t) : covered t (trim K V) ⊆ V := by
  intro e h
  obtain ⟨T,m,a⟩ := Thin.cover_mem.mp h
  exact (mem_filter.mp m).2 (Thin.cover_mem.mpr ⟨T,mem_singleton_self _,a⟩)

theorem trim_codegrees (V : Family n t) (co : Draw.Codegrees L t K) :
    Draw.Codegrees L t (trim K V) := fun e f ne =>
  (card_le_card (filter_subset_filter _ (filter_subset_filter _ (filter_subset _ _)))).trans
    (co e f ne)

theorem trim_loss (K : Family n k) (V : Family n t) (e : Face n t) :
    degree K e.val = degree (trim K V) e.val + degree (K \ trim K V) e.val := by
  have h := degree_union (show Disjoint (trim K V) (K \ trim K V) from sdiff_disjoint.symm)
    e.val
  rwa [union_sdiff_of_subset (show trim K V ⊆ K from filter_subset _ _)] at h

theorem trim_degree (dis : Disjoint (covered t K) P) {d : ℝ} (dp : 0 ≤ d)
    (high : ∀ e ∈ V \ P, (degree K e.val:ℝ) ≤ d) :
    (delta t (trim K V):ℝ) ≤ d := by
  rcases (univ : Family n t).eq_empty_or_nonempty with no|ne
  · simp [delta,no,dp]
  obtain ⟨e,_,eq⟩ := exists_mem_eq_sup _ ne (fun e => degree (trim K V) e.val)
  rw [delta,eq]
  by_cases m : e ∈ covered t (trim K V)
  · have inc : trim K V ⊆ K := filter_subset _ _
    have out := disjoint_left.mp dis (Thin.cover_le inc m)
    exact (Nat.cast_le.mpr (degree_mono inc e.val)).trans
      (high e (mem_sdiff.mpr ⟨trim_rows _ _ m,out⟩))
  have z : degree (trim K V) e.val = 0 := Nat.eq_zero_of_not_pos fun pos =>
    m (mem_filter.mpr ⟨mem_univ _,pos⟩)
  simpa [z]

end
end Designs.Fourier
