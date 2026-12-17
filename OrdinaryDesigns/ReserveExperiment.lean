module

public import OrdinaryDesigns.TileEstimates
public import OrdinaryDesigns.OfferedTiles
public import OrdinaryDesigns.ComplexInduction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

open Reserve Residual Signed Filter

/-- Supply of masks on the enlarged trials and pruning of the marked
tiles. The budget b may be arbitrarily large, so the density of trials
can be chosen after the desired sampling rate and error exponent.
No random block lists remain in this condition. -/
def Experiment (k t : ℕ) :=
  ∀ D : ℕ, 1 ≤ D → ∃ c C₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C₀ ∧
    ∀ᶠ h : ℕ in atTop, Admissible h k t 1 → ∀ w : ℕ, ∀ U : Finset (Fin w),
      U.card = h → AllStates k t U → ∀ b : ℕ,
      ∃ (α β : ℝ) (J : ℕ), 0 < α ∧ 0 < β ∧ 1 ≤ J ∧
      ∃ E q H a : ℕ, 1 ≤ E ∧ 1 ≤ q ∧ 1 ≤ H ∧ 1 ≤ a ∧ ∀ᶠ n : ℕ in atTop,
        ∀ G : Family n t, Dense E G → ∀ F : Family n k, E * delta t F ≤ B n k t →
        ∃ m : ℕ, b*m ≤ n^t ∧ Fintype.card (Tape n m w) ≤
          2*(univ.filter (Supplied (m := m) D q H a U G F
            (Estimates k D J h α β c C₀))).card

theorem construction {κ p : ℕ} (ht : t < k) (tp : 1 ≤ t) (kp : 1 ≤ κ) (pp : 1 ≤ p)
    (ex : Experiment k t) : Construction k t κ p := by
  intro D dp
  obtain ⟨c,C₀,cp,cs,bp,draw⟩ := ex D dp
  obtain ⟨z,high⟩ := eventually_atTop.1 (draw.and (ready_of_estimates ht tp cp cs bp))
  obtain ⟨_,find⟩ := Pad.nearby ht.le tp
  obtain ⟨h,large,_,adm⟩ := find (max z k) (le_max_right _ _)
  have size : k ≤ h := (le_max_right _ _).trans large
  obtain ⟨w,U,eq,all,_,_⟩ := cap ht.le size adm
  obtain ⟨trial,sample⟩ := high h ((le_max_left _ _).trans large)
  obtain ⟨α,β,J,ap,bp',jp,get⟩ := trial adm w U eq all
    (8 * cost (3*(3*κ)) t (p*2*2) * w^k)
  obtain ⟨C,L,pc,_,stage⟩ := sample adm α β ap bp' J jp
  obtain ⟨E,q,H,a,pe,pq,ph,pa,give⟩ := get
  refine ⟨max E L,C,by omega,pc,eventually_atTop.1 ?_⟩
  filter_upwards [give,stage (3*κ) (p*2) (by omega),eventually_gt_atTop (2^(3*κ)),
    eventually_gt_atTop (2^(3*(3*κ)*(q*width H (p*2*2+1) (q*a)))),
    eventually_gt_atTop (2^(3*(3*κ)*(2*width 1 (p*2*2*2) 2)))] with n raw finish hn wide big
  intro G g F f
  obtain ⟨m,small,many⟩ := raw G (Repair.weaken (le_max_left _ _) g) F
    ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans f)
  rw [mul_right_comm] at small
  apply construct ht.le tp pp pq pa ph hn wide big small (U := U)
    (by rwa [eq]) (by rwa [eq]) all
  apply many.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.mono (finish D G F
    ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans f))⟩

theorem reserves (ex : ∀ k t, t < k → 2 ≤ t → Experiment k t) : Link.Reserves :=
  fun k t _ _ ht tp kp pp => construction ht (by omega) kp pp (ex k t ht tp)

theorem prescribing (ex : ∀ k t, t < k → 2 ≤ t → Experiment k t) : Prescribing :=
  prescribing_of_construction (reserves ex)

end
end Designs.Trials
