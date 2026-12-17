module

public import OrdinaryDesigns.Marginal
public import OrdinaryDesigns.Incidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs
open Finset
noncomputable section

variable {n k t v : ℕ} {p δ : ℝ} {A : Family n k} {s : Family n t}

def rowRisk (A : Family n k) (p : ℝ) (v : ℕ) (e : Face n t) :=
  pr A p (fun D => degree D e.val < v)

def adequate (v : ℕ) (s : Family n t) (D : Family n k) :=
  ∀ e ∈ s, v ≤ degree D e.val

def chance (A : Family n k) (p : ℝ) (v : ℕ) (s : Family n t) :=
  pr A p (adequate v s)

def overlap (A : Family n k) (e f : Face n t) :=
  (A.filter fun T => e.val ⊆ T.val ∧ f.val ⊆ T.val).card

def away (e : Face n t) (D : Family n k) :=
  D.filter fun T => ¬ e.val ⊆ T.val

def privateBad (e f : Face n t) (v : ℕ) (D : Family n k) :=
  degree (away e D) f.val < v

theorem risk_eq (A : Family n k) (p : ℝ) (v : ℕ) (e : Face n t) :
    rowRisk A p v e = lowerTail (degree A e.val) v p :=
  pr_count A p (fun T => e.val ⊆ T.val) v

theorem risk_bounds (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Family n k) (v : ℕ) (e : Face n t) :
    0 ≤ rowRisk A p v e ∧ rowRisk A p v e ≤ 1 :=
  ⟨pr_nonneg hp hp' _ _, pr_le_one hp hp' _ _⟩

theorem away_subset (e : Face n t) (D : Family n k) : away e D ⊆ D := filter_subset _ _

theorem away_unchanged {e : Face n t} {T : Face n k} (inc : e.val ⊆ T.val)
    (D : Family n k) : away e (insert T D) = away e D := by
  simp [away,filter_insert,inc]

theorem risk_loss {e f : Face n t} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (small : (overlap A e f : ℝ) * p ≤ δ) (pos : 0 ≤ δ) (half : δ ≤ 1/2) :
    pr A p (privateBad e f v) - rowRisk A p v f ≤ 2 * δ * rowRisk A p v f := by
  let shared := fun T : Face n k => e.val ⊆ T.val ∧ f.val ⊆ T.val
  let noneUsed := fun D : Family n k => (D.filter shared).card = 0
  let b := privateBad (k := k) e f v
  have sep : pr A p (fun D => b D ∧ noneUsed D) = pr A p b * pr A p noneUsed := by
    apply pr_independent
    intro T _
    by_cases h : e.val ⊆ T.val
    · exact Or.inl fun D => by simp only [b,privateBad,away_unchanged h]
    · exact Or.inr fun D => by simp only [noneUsed,filter_insert,shared,h,false_and,ite_false]
  have keep : pr A p b * pr A p noneUsed ≤ rowRisk A p v f := by
    rw [← sep]
    apply pr_mono hp hp'
    intro D _ h
    have sub : D.filter (fun T => f.val ⊆ T.val) ⊆
        (away e D).filter fun T => f.val ⊆ T.val := by
      intro T ht
      obtain ⟨hd,hf⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hd,?_⟩,hf⟩
      intro he
      exact (Nat.ne_of_gt (card_pos.mpr (show (D.filter shared).Nonempty from
        ⟨T,mem_filter.mpr ⟨hd,he,hf⟩⟩))) h.2
    exact (card_le_card sub).trans_lt h.1
  have prob : 1 - δ ≤ pr A p noneUsed := by
    unfold noneUsed
    rw [pr_none]
    have a := one_add_mul_le_pow (show -2 ≤ -p by linarith) (overlap A e f)
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at a
    exact (sub_le_sub_left small 1).trans a
  have r := pr_nonneg hp hp' A b
  have h1 := (mul_le_mul_of_nonneg_left prob r).trans keep
  have h2 : pr A p b ≤ 2 * rowRisk A p v f := by
    linarith only [h1, mul_le_mul_of_nonneg_left half r]
  change pr A p b - _ ≤ _
  linarith only [h1, mul_le_mul_of_nonneg_left h2 pos]

theorem adequate_mono (v : ℕ) (s : Family n t) : Monotone (adequate (k := k) v s) :=
  fun _ _ sub h e he => (h e he).trans (degree_mono sub _)

theorem split_chance (A : Family n k) (p : ℝ) (v : ℕ) (e : Face n t) (s : Family n t) :
    chance A p v s = chance A p v (insert e s) +
      pr A p (fun D => adequate v s D ∧ degree D e.val < v) := by
  have eq : adequate (k := k) v (insert e s) =
      fun D => adequate v s D ∧ v ≤ degree D e.val := by
    funext D
    simp [adequate, and_comm]
  unfold chance
  rw [eq]
  simpa only [not_le] using pr_split A p (adequate v s) (fun D => v ≤ degree D e.val)

theorem chance_lower (hp : 0 ≤ p) (hp' : p ≤ 1) (e : Face n t) :
    (1 - rowRisk A p v e) * chance A p v s ≤ chance A p v (insert e s) := by
  have eq : adequate (k := k) v (insert e s) =
      fun D => v ≤ degree D e.val ∧ adequate v s D := by funext D; simp [adequate]
  have compl : 1 - rowRisk A p v e = pr A p (fun D => v ≤ degree D e.val) := by
    unfold rowRisk
    rw [← pr_compl]
    simp only [not_lt]
  unfold chance
  rw [eq,compl]
  exact pr_harris hp hp' A (fun _ _ sub h => h.trans (degree_mono sub _)) (adequate_mono v s)

theorem chance_upper (hp : 0 ≤ p) (hp' : p ≤ 1) {e : Face n t}
    (small : ∀ f ∈ s, (overlap A e f : ℝ) * p ≤ δ) (pos : 0 ≤ δ) (half : δ ≤ 1/2) :
    chance A p v (insert e s) ≤ (1 - rowRisk A p v e) * chance A p v s +
      rowRisk A p v e * (2 * δ * ∑ f ∈ s, rowRisk A p v f) := by
  let priv := fun D : Family n k => adequate v s (away e D)
  let bad := fun D : Family n k => degree D e.val < v
  have imp (D : Family n k) (h : priv D) : adequate v s D :=
    adequate_mono v s (away_subset e D) h
  have diff : chance A p v s - pr A p priv ≤ 2 * δ * ∑ f ∈ s, rowRisk A p v f := by
    unfold chance
    rw [← pr_diff A p imp, mul_sum]
    apply le_trans (pr_union_le hp hp' s (fun f D =>
      privateBad e f v D ∧ ¬ degree D f.val < v) ?_) _
    · rintro D _ ⟨ok, hn⟩
      by_contra h
      exact hn fun f hf => le_of_not_gt fun lt => h ⟨f, hf, lt, not_lt.mpr (ok f hf)⟩
    · apply sum_le_sum
      intro f hf
      have sub (D : Family n k) (h : degree D f.val < v) : privateBad e f v D :=
        lt_of_le_of_lt (degree_mono (away_subset e D) _) h
      rw [pr_diff A p sub]
      exact risk_loss hp hp' (small f hf) pos half
  have indep : pr A p (fun D => priv D ∧ bad D) = pr A p priv * rowRisk A p v e := by
    apply pr_independent
    intro T _
    by_cases h : e.val ⊆ T.val
    · exact Or.inl fun D => by simp only [priv,away_unchanged h]
    · exact Or.inr fun D => by simp [bad,degree,filter_insert,h]
  have le : pr A p priv * rowRisk A p v e ≤ pr A p (fun D => adequate v s D ∧ bad D) := by
    rw [← indep]
    exact pr_mono hp hp' fun D _ h => ⟨imp D h.1,h.2⟩
  have bd := mul_le_mul_of_nonneg_left diff (risk_bounds hp hp' A v e).1
  unfold bad at le
  linarith only [le, bd, split_chance A p v e s]

end
end Designs
