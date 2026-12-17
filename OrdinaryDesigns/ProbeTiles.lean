module

public import OrdinaryDesigns.ProbeAverage
public import OrdinaryDesigns.TileEstimates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Balance Reserve Residual
variable {A V W : Family n t} {K Q F : Family n k} {tiles kept : Finset (Family n t)}
  {f g u : Word n t M} {γ c D L α C₀ ξ : ℝ}

variable {z y : Finset (Fin n) → ZMod M} {S : Finset (Fin n)}
  {C : ℝ}

open Signed
variable {i : Probe n k t} {e u : Face n t} {B : Face n k}

variable {ι : Type} {I : Finset ι} {P : ι → Probe n k t} {w : ι → ℝ}

open Trimming Reserve Extension Link Trials

/-- Passage from the three incidence bounds to the dense hypotheses of
the third sample. The total charge is controlled before the tile size is fixed. -/
theorem Probe.Law.estimates {D₀ J h : ℕ} {β x : ℝ}
    (ht : t ≤ k) (cp : 0 < c) (xp : 0 < x) (ap : 0 < α) (lp : 0 < L)
    (law : Probe.Law I P w A α (2*c*x) L)
    (part : Partitioned tiles A) (sh : Shape h tiles) (sub : ∀ T ∈ tiles, T ⊆ A)
    (stars : StarBound A α) (closure : Closed A α (3*L) C₀)
    (size : β*Designs.B n k t ≤ x)
    (upper : (delta t (legal A (∅ : Family n k)):ℝ) ≤ x)
    (low : ∀ e ∈ A, c*x ≤ degree (legal A (∅ : Family n k)) e.val)
    (menus : ∃ Z : Family n t, ∃ H : Finset (Finset (Fin n)),
      SmallFaces D₀ t H ∧ D₀ * delta (t-1) Z ≤ n ∧
      ∀ e : Face n t, Live H e.val → e ∉ Z → Many (k := k) J A ∅ e) :
    Estimates k D₀ J h α β c C₀ tiles A := by
  have gp : 0 < 2*c*x := by positivity
  have proj := law.projection (M := modulus k) (tiles := tiles) ht ap gp lp
  have inc : covered t (legal A (∅ : Family n k)) ⊆ A := by
    intro e m
    obtain ⟨T,u,s⟩ := Thin.cover_mem.mp m
    exact (mem_filter.mp u).2.2 _ s
  have det := proj.detect part ap lp gp
  rw [show 2*c*x/2 = c*x by ring] at det
  exact ⟨part.sep,sh,sub,part.cover,stars,⟨L,lp,proj.sparse part inc ap lp gp,closure⟩,
    ⟨x,size,upper,low,det⟩,menus⟩

end
end Designs.Fourier
