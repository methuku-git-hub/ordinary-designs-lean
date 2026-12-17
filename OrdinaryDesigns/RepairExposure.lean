module

public import OrdinaryDesigns.AfterSeed
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {A L R κ M r : ℕ} {V W : Family n t} {Q : Family n k} {v : Face n t}

def density (k t κ M : ℕ) := need k t (speed t (3*κ) (M*2+1))
def bound (t M : ℕ) := cap t (M*2+2)

theorem density_pos (k t κ M : ℕ) : 1 ≤ density k t κ M :=
  (tolerance_pos _ _).trans (Nat.le_add_left _ _)

/-- The exposure in §§8.1–8.2. The host tolerance and pair-degree
cap are independent of the accuracy and the minimum target degree. -/
theorem expose (hk : t < k) (tp : 1 ≤ t) (kp : 1 ≤ κ) (mp : 1 ≤ M)
    {ε : ℝ} (pos : 0 < ε) (D₀ : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : Family n t, Dense (density k t κ M) G →
    ∀ F : Family n k, density k t κ M * delta t F ≤ B n k t →
    Reliable t κ M (Ready (bound t M) ε D₀ G F) := by
  let K := 3*κ
  let P := M*2
  let C := bound t M
  let A := budget k t K (P+1)
  obtain ⟨a,pa,up,down⟩ := scale_tolerance pos
  obtain ⟨H,h⟩ := exists_nat_gt (8*(C:ℝ)/ε)
  have ph : 0 < H := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) h)
  have wide : 8*(C:ℝ) ≤ ε*H := by rw [mul_comm ε]; exact ((div_lt_iff₀ pos).mp h).le
  obtain ⟨E,le⟩ := exists_nat_gt (exp a * b k t * b k t)
  obtain ⟨L₀,ll⟩ := exists_nat_gt (exp (tilt K (P+1+t) H) * b k t * coefficient k E)
  let L := L₀ + 2*A^t + 1
  have lp : 0 < L := Nat.succ_pos _
  have init : 2*A^t ≤ L := (Nat.le_add_left _ _).trans (Nat.le_succ _)
  have large := ll.le.trans (Nat.cast_le.mpr (show L₀ ≤ L from
    (Nat.le_add_right _ _).trans (Nat.le_succ _)))
  obtain ⟨J,go⟩ := first_sample hk tp (show 1 ≤ K by unfold K; omega) P lp pa.ne'
  obtain ⟨r,start⟩ := exists_nat_gt (2*D₀)
  obtain ⟨n₀,trial⟩ := go (r+H*J+1)
  refine ⟨n₀ + A + 2*(k+t) + 2^κ + 1,?_⟩
  intro n hn G host F sparse
  have p := Nat.zero_le (2^κ)
  have tol : tolerance k t ≤ density k t κ M := Nat.le_add_left _ _
  have first := trial n (by omega) G (weaken tol host) F
    ((Nat.mul_le_mul_right _ tol).trans sparse)
  refine Residual.bind (by omega) first ?_ (fun sub => ready_mono sub) mp
  intro X success
  exact after_seed hk (by omega) host sparse (show A ≤ n by omega)
    pa up down ph wide le.le init large lp start.le success

end
end Designs.Repair
