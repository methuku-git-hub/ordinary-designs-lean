module

public import OrdinaryDesigns.ThresholdScale
public import OrdinaryDesigns.ProductLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs
open Filter Topology Real Finset
open scoped Classical
noncomputable section

variable {k t h v : ℕ}


/-- On the complete host the probabilities are uniformly close to zero below
the lower multiple of the scale, and to one above the upper multiple. -/
def Crossing (k t h : ℕ) (ok : ℕ → ℕ → Prop)
    (E : {n : ℕ} → ℕ → Family n k → Prop) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ v, 1 ≤ v → v ≤ h → ok n v → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (p ≤ (1-δ) * scale k t n → bernoulli (∅ : Family n k) p (E v) < ε) ∧
      ((1+δ) * scale k t n ≤ p → 1-ε < bernoulli (∅ : Family n k) p (E v))

theorem pr_increasing {α : Type} {p q : ℝ} (hp : 0 ≤ p) (pq : p ≤ q) (hq : q ≤ 1)
    (A : Finset α) (f : Finset α → Prop) (inc : Monotone f) :
    pr A p f ≤ pr A q f := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a A ha ih =>
    rw [pr_insert ha,pr_insert ha]
    have pos := hp.trans pq
    have le : pr A q f ≤ pr A q (fun D => f (insert a D)) :=
      pr_mono pos hq fun D _ => inc (subset_insert _ _)
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih f inc) (sub_nonneg.mpr (pq.trans hq)))
      (mul_le_mul_of_nonneg_left (ih (fun D => f (insert a D))
        (fun _ _ sub => inc (insert_subset_insert a sub))) hp)).trans
    linarith only [mul_nonneg (sub_nonneg.mpr pq) (sub_nonneg.mpr le)]

theorem window_location (hk : t < k) (ht : 1 ≤ t) (l : ℕ) (x δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, 0 ≤ windowP k t l x n ∧ windowP k t l x n ≤ 1 ∧
      (1-δ)*scale k t n ≤ windowP k t l x n ∧ windowP k t l x n ≤ (1+δ)*scale k t n ∧
      AtWindow n k t (l+1) (windowP k t l x n) x := by
  have ratio := (mu_ratio l x).comp (logRows_grow ht)
  filter_upwards [ratio.eventually (gt_mem_nhds (show (1:ℝ) < 1+δ by linarith)),
    ratio.eventually (lt_mem_nhds (show max 0 (1-δ) < (1:ℝ) by simp [hd])),
    (windowP_bounds hk ht l x).1.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    (logRows_grow ht).eventually (eventually_gt_atTop 0),
    (block_grow hk).eventually (eventually_gt_atTop 0)] with n up lo small hl hb
  have u : mu l x (logRows t n) < (1+δ) * logRows t n := (div_lt_iff₀ hl).mp up
  have b := (lt_div_iff₀ hl).mp lo
  have p : (0 : ℝ) < B n k t := Nat.cast_pos.mpr hb
  have a : 0 < mu l x (logRows t n) := lt_of_le_of_lt
    (mul_nonneg (le_max_left _ _) hl.le) b
  refine ⟨(div_pos a p).le,le_of_lt small,?_,?_,?_⟩
  · rw [scale,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hl.le).trans b.le) p.le
  · rw [scale,← mul_div_assoc]
    exact div_le_div_of_nonneg_right u.le p.le
  rw [AtWindow,windowP,div_mul_cancel₀ _ p.ne',Nat.add_sub_cancel]
  rfl

theorem extremes {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : ℝ, exp (-exp (-x)) < ε/2 ∧ 1-ε/2 < exp (-exp (-y)) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨r,hr,small⟩ := ((eventually_gt_atTop 0).and
    (h.eventually (gt_mem_nhds (half_pos hε)))).exists
  refine ⟨-log r,-log (ε/4),?_,?_⟩
  · rw [neg_neg,exp_log hr]; exact small
  rw [neg_neg,exp_log (by positivity : 0 < ε/4)]
  linarith [add_one_le_exp (-(ε/4))]

theorem crossing_of_limit (hk : t < k) (ht : 1 ≤ t) (ok : ℕ → ℕ → Prop)
    (E : {n : ℕ} → ℕ → Family n k → Prop) (inc : ∀ n v, Monotone (@E n v))
    (lim : ∀ x ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v, 1 ≤ v → v ≤ h → ok n v →
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 → AtWindow n k t v p x →
        |bernoulli (∅ : Family n k) p (E v) - exp (-exp (-x))| < ε) :
    Crossing k t h ok E := by
  intro δ ε hd he
  obtain ⟨x,y,low,high⟩ := extremes he
  obtain ⟨m₁,a⟩ := lim x (ε/2) (half_pos he)
  obtain ⟨m₂,b⟩ := lim y (ε/2) (half_pos he)
  apply eventually_atTop.mp
  have loc (z : ℝ) := (eventually_all_finset (range h)).mpr fun l _ =>
    window_location hk ht l z δ hd
  filter_upwards [loc x,loc y,eventually_ge_atTop m₁,eventually_ge_atTop m₂]
    with n left right ha hb
  intro v hv vh valid p hp hp'
  have mem : v-1 ∈ range h := mem_range.mpr (by omega)
  obtain ⟨lx,ux,start,_,cx⟩ := left _ mem
  obtain ⟨ly,uy,_,finish,cy⟩ := right _ mem
  rw [Nat.sub_add_cancel hv] at cx cy
  constructor
  · intro small
    have close := (abs_lt.mp (a n ha v hv vh valid _ lx ux cx)).2
    apply lt_of_le_of_lt (pr_increasing hp (small.trans start) ux (allowed (∅ : Family n k))
      (E v) (inc n v))
    change bernoulli (∅ : Family n k) (windowP k t (v-1) x n) (E v) < ε
    linarith only [low,close]
  intro big
  have close := (abs_lt.mp (b n hb v hv vh valid _ ly uy cy)).1
  apply lt_of_lt_of_le _ (pr_increasing ly (finish.trans big) hp' (allowed (∅ : Family n k))
    (E v) (inc n v))
  change 1-ε < bernoulli (∅ : Family n k) (windowP k t (v-1) y n) (E v)
  linarith only [high,close]

end
end Designs
