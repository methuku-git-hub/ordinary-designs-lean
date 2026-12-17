module

public import OrdinaryDesigns.RootedCounts
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {n k t b : ℕ} {G : Family n t}
  {P : Finset (Finset ι)} {U V E : Finset ι} {x : ι}
  {z f : ι → Fin n} {y : Fin n} {a ε δ : ℝ}

def expected (n : ℕ) (P : Finset (Finset ι)) (V U : Finset ι) (a : ℝ) :=
  a^(req P V U).card * (n:ℝ)^(V.card-U.card)

/-- Counts for every labelled pattern on at most b vertices. The
placement of any number of the vertices may be prescribed in advance. -/
def Counts (G : Family n t) (b : ℕ) (a δ : ℝ) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι] {P : Finset (Finset ι)}
    {U V : Finset ι} {z : ι → Fin n},
    (∀ E ∈ P, E.card = t) → Set.InjOn z ↑U → U ⊆ V → V.card ≤ b →
    (1-δ)*expected n P V U a ≤ (placements G P V U z).card ∧
    ((placements G P V U z).card:ℝ) ≤ (1+δ)*expected n P V U a

theorem small_power (b : ℕ) (dp : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1-δ ≤ (1-ε)^b ∧ (1+ε)^b ≤ 1+δ := by
  have l : Tendsto (fun x : ℝ => (1-x)^b) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ))))).pow b
  have u : Tendsto (fun x : ℝ => (1+x)^b) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ))))).pow b
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have le : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have q := l.eventually (lt_mem_nhds (by linarith : 1-δ < 1))
  have r := u.eventually (gt_mem_nhds (by linarith : 1 < 1+δ))
  obtain ⟨x,xp,xl,g,f⟩ := (pos.and (le.and (q.and r))).exists
  exact ⟨x,xp,xl.le,le_of_lt g,le_of_lt f⟩

theorem all_patterns (b t : ℕ) (ap : 0 < a) (al : a ≤ 1) (dp : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Family n t,
      Uniform G b a η → Counts G b a δ := by
  obtain ⟨ε,ep,el,lo,hi⟩ := small_power b dp
  obtain ⟨η,hη,one⟩ := relative_counts ap al ep b t
  refine ⟨η,hη,?_⟩
  filter_upwards [one] with n reg
  intro G h ι _ _ P U V z size roots sub bv
  obtain ⟨l,u⟩ := count_patterns (reg G h) ap ep el size roots sub bv
  have lim := (Nat.sub_le V.card U.card).trans bv
  have eq (r : ℝ) : prediction n P V U a r = r^(V.card-U.card)*expected n P V U a := by
    rw [prediction,expected,mul_pow]; ring
  rw [eq] at l u
  have p : 0 ≤ expected n P V U a := by unfold expected; positivity
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right
      (lo.trans (pow_le_pow_of_le_one (sub_nonneg.mpr el) (by linarith) lim)) p) l
  exact u.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by linarith : 1 ≤ 1+ε) lim).trans hi) p)

end
end Designs.Pattern
