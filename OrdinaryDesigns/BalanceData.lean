module

public import OrdinaryDesigns.TemplateCounts
public import OrdinaryDesigns.ReserveStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section

variable {n k t j D A : ℕ} {G : Family n t} {F : Family n k}

variable {X : Finset (Finset (Fin n))} {V S : Finset (Fin n)}


def legal (G : Family n t) (F : Family n k) :=
  univ.filter fun T : Face n k => T ∉ F ∧ ∀ e : Face n t, e.val ⊆ T.val → e ∈ G

def defect (k t : ℕ) := 2*lossCost k t*k
def price (k t : ℕ) := 2^t * (k+t).choose t * k.choose (k-t)
def limit (k t : ℕ) := 4*defect k t*price k t + 2*defect k t + 2
def tolerance (k t : ℕ) := limit k t ^ (k-t+1)
def templates (n k t : ℕ) := (n-t).choose k

def short (G : Family n t) (F : Family n k) (e : Face n t) :=
  B n k t - degree (legal G F) e.val

structure Data (G : Family n t) (F : Family n k) (H : Family n (k+t)) : Prop where
  high : t < k
  big : k+t ≤ n
  localLegal : ∀ Y ∈ H, ∀ T : Face n k, T.val ⊆ Y.val → T ∈ legal G F
  many : ∀ e ∈ G, templates n k t ≤ 2*degree H e.val
  gap : ∀ e ∈ G, limit k t * short G F e ≤ defect k t * B n k t

theorem Host.valid (host : Host A t X F) (rows : ∀ e : Face n t, e ∈ G ↔ e.val ∈ X)
    (hv : good A t X F V) (T : Face n k) (sub : T.val ⊆ V) : T ∈ Balance.legal G F := by
  refine mem_filter.mpr ⟨mem_univ _,host.legal hv T sub,?_⟩
  exact fun e h => (rows e).mpr ((hv e.val (h.trans sub)).1 e.property.le)

theorem limit_pos (k t : ℕ) : 2 ≤ limit k t := Nat.le_add_left _ _

theorem make_data (hk : t < k) (hn : 2*(k+t) ≤ n)
    (dense : Residual.Dense (tolerance k t) G) (sparse : tolerance k t * delta t F ≤ B n k t) :
    ∃ H : Family n (k+t), Data G F H := by
  obtain ⟨X,_,down,rows,ext⟩ := dense
  let A := limit k t
  have ap : 2 ≤ A := limit_pos k t
  have host : Host A t X F := by
    refine ⟨hk,ap,hn,fun _ h => (down _ h).2,?_,sparse⟩
    intro U hu u
    exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.succ_ne_zero (k-t)) A)).trans (ext U hu u)
  refine ⟨goodSets A t (k+t) X F,⟨hk,by omega,?_,?_,?_⟩⟩
  · exact fun Y h => host.valid rows (mem_filter.mp h).2
  · intro e he
    have cnt := host.count e ((rows e).mp he) (by omega : t ≤ k+t) le_rfl
    rw [Nat.add_sub_cancel] at cnt
    have loss : 2*defect k t ≤ A := by unfold A limit; omega
    have p : 0 < A := by omega
    unfold templates
    apply Nat.le_of_mul_le_mul_left _ p
    have a := Nat.mul_le_mul_right ((n-t).choose k) loss
    rw [Nat.mul_assoc 2] at a
    rw [Nat.mul_left_comm]
    unfold defect at a
    omega
  intro e he
  have sub : goodSets A t k X F ⊆ legal G F :=
    fun T h => host.valid rows (mem_filter.mp h).2 T (Subset.refl _)
  have cnt := host.count e ((rows e).mp he) hk.le (by omega)
  have upper := Nat.mul_le_mul (Nat.mul_le_mul_left (2*lossCost k t) (Nat.sub_le k t))
    (le_refl ((n-t).choose (k-t)))
  have add := cnt.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (degree_mono sub e.val)) upper)
  unfold short
  rw [Nat.mul_sub]
  exact Nat.sub_le_iff_le_add'.mpr add

theorem count_identity (hk : t ≤ k) (e : Face n t) :
    B n k t * (n-k).choose t = templates n k t * k.choose (k-t) := by
  have h := flag_count (t := k) (univ : Family n (k+t)) e hk
  simp only [full_degree _ (Nat.le_add_right k t),sum_const,Nat.nsmul_eq_mul,
    Nat.add_sub_cancel_left] at h
  have cnt : ((univ : Family n k).filter fun T => e.val ⊆ T.val).card = B n k t :=
    full_degree e hk
  rw [cnt,full_degree e (by omega),Nat.add_sub_cancel,L,Nat.add_sub_cancel] at h
  exact h

end
end Designs.Balance
