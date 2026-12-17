module

public import OrdinaryDesigns.TileConnections
public import Mathlib.Data.Finset.Sum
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

abbrev Tag (n t k M : ℕ) := Word n t M ⊕ Face n k

def site : Tag n t k M → Family n t := Sum.elim supp fun T => covered t {T}

def bank (M : ℕ) [NeZero M] (tiles : Finset (Family n t)) (K : Family n k) :=
  (atoms M k tiles).disjSum K

def records (M : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A : Family n t)
    (K : Family n k) :=
  (Network.list (bank M tiles K) site (bank M tiles K).card).filter fun X =>
    X.toRight.card < X.toLeft.card ∧ X.toLeft ∈ clusters M tiles A (∅ : Family n k) ∧
      total X.toLeft ∈ reps M k tiles A

variable {K : Family n k} {X : Finset (Tag n t k M)}

theorem record_sub (h : X ∈ records M tiles A K) : X ⊆ bank M tiles K :=
  mem_powerset.mp (mem_filter.mp (mem_filter.mp h).1).1

theorem span_test (a : U ∈ clusters M tiles A (∅ : Family n k))
    (conn : Linked tiles Q (supp (total U))) :
    ∃ H ⊆ Q, H.card < U.card ∧ Network.Linked site (U.disjSum H) := by
  let Y : Finset (Tag n t k M) := U.disjSum ∅
  let D : Finset (Tag n t k M) := disjSum ∅ Q
  have pos : Y.Nonempty := by
    obtain ⟨e,h⟩ := conn.1
    rw [support_total a] at h
    obtain ⟨f,m,_⟩ := mem_biUnion.mp h
    exact ⟨.inl f,by simpa [Y] using m⟩
  have bridge : ∀ Z ⊆ Y, Z.Nonempty → Z ≠ Y →
      ∃ z ∈ D, ∃ x ∈ Z, ∃ y ∈ Y \ Z, ¬ Disjoint (site x) (site z) ∧
        ¬Disjoint (site z) (site y) := by
    intro Z sub ne lt
    obtain ⟨l,r⟩ := subset_disjSum.mp sub
    have e : Z.toRight = ∅ := subset_empty.mp r
    have h : Z.toLeft.Nonempty := nonempty_iff_ne_empty.mpr fun van =>
      ne.ne_empty (by rw [← toLeft_disjSum_toRight (u := Z),van,e]; simp)
    obtain ⟨T,m,f,mf,g,mg,b,c⟩ := tile_bridge a conn l h
      (fun eq => lt (eq_disjSum_iff.mpr ⟨eq,e⟩))
    exact ⟨.inr T,by simpa [D] using m,.inl f,mem_toLeft.mp mf,.inl g,mem_sdiff.mpr
      ⟨by simpa [Y] using (mem_sdiff.mp mg).1,fun j => (mem_sdiff.mp mg).2 (mem_toLeft.mpr j)⟩,b,c⟩
  obtain ⟨B,sub,b,c⟩ := Network.span pos bridge
  obtain ⟨l,r⟩ := subset_disjSum.mp sub
  have eq : B = (∅ : Finset (Word n t M)).disjSum B.toRight :=
    eq_disjSum_iff.mpr ⟨subset_empty.mp l,rfl⟩
  refine ⟨B.toRight,r,card_toRight_le.trans_lt (by simpa [Y] using b),?_⟩
  have join : Y ∪ B = U.disjSum B.toRight := by
    conv => lhs; rw [eq]
    ext (x|x) <;> simp [Y]
  rwa [← join]

theorem record_exists (sep : SeparateTiles tiles) (sub : ∀ T ∈ tiles, T ⊆ A)
    (cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) (q : Q ⊆ K)
    (a : f ∈ reps M k tiles A) (conn : Linked tiles Q (supp f)) :
    ∃ X ∈ records M tiles A K, X.toRight ⊆ Q ∧ total X.toLeft = f := by
  obtain ⟨U,h,rfl⟩ := split_rep sep (∅ : Family n k) a
  obtain ⟨H,b,s,link⟩ := span_test h conn
  have inc : U.disjSum H ⊆ bank M tiles K := disjSum_mono (fun _ m =>
    is_atom sep sub cover (member h m).1 (member h m).2) (b.trans q)
  exact ⟨U.disjSum H,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_powerset.mpr inc,card_le_card inc,link⟩,
      by simpa using And.intro s (And.intro h a)⟩,by simpa using b,by simp⟩

end
end Designs.Fourier
