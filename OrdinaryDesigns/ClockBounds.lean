module

public import OrdinaryDesigns.FiniteBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Draw
open Finset Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t h m C l D : ℕ}

/-- Numerically convenient choices for the marked process. L = log N. -/
def tilt (k t : ℕ) : ℝ := 32 * b k t
def gap (k t : ℕ) : ℝ := (tilt k t)⁻¹
def amount (k t h : ℕ) := gap k t / (2 * tilt k t * h)
def columns (k t h n : ℕ) := ⌈amount k t h * logRows t n⌉₊
def lowerCut (k t n : ℕ) := ⌊(N n t : ℝ) * logRows t n / (b k t + 1/8)⌋₊
def upperCut (t n : ℕ) := ⌈4*(N n t : ℝ) * logRows t n⌉₊
def depth (k t : ℕ) := 16*b k t + 2*t + 1

theorem b_one (hk : t ≤ k) : 1 ≤ (b k t : ℝ) := by
  exact_mod_cast (Nat.choose_pos hk : 1 ≤ b k t)

theorem tilt_pos (hk : t ≤ k) : 0 < tilt k t := by unfold tilt; linarith [b_one hk]
theorem gap_pos (hk : t ≤ k) : 0 < gap k t := inv_pos.mpr (tilt_pos hk)

theorem amount_pos (hk : t ≤ k) (hh : 1 ≤ h) : 0 < amount k t h :=
  div_pos (gap_pos hk) (mul_pos (mul_pos (by norm_num) (tilt_pos hk)) (Nat.cast_pos.mpr hh))

structure ClockBounds (n k t h m C l D : ℕ) : Prop where
  rows : (0:ℝ) < N n t
  log : 1 ≤ logRows t n
  strength : t ≤ k
  ht : 1 ≤ t
  hh : 1 ≤ h
  size : 2*t ≤ n
  many : 16*b k t ≤ C
  larger : 2*t+1 ≤ C
  tiny : (tilt k t+1) * rate n k t ≤ 1
  time : (b k t + 1/8 : ℝ) * l ≤ N n t * logRows t n
  late : (N n t : ℝ) * logRows t n ≤ (b k t + 1/4 : ℝ) * ((l:ℝ) - 2*C)
  top : 4 * (N n t : ℝ) * logRows t n ≤ D
  cap : (D:ℝ) ≤ 5 * N n t * logRows t n
  charge : tilt k t * jointQuota k t h C m ≤ gap k t * logRows t n

theorem depth_pos (k t : ℕ) : 1 ≤ depth k t := Nat.succ_pos _

theorem quota_bound (hk : t ≤ k) (hh : 1 ≤ h) (C : ℕ) {L : ℝ} (hl : 0 ≤ L)
    (big : 2 * tilt k t * (threshold k t h C + (h:ℝ) + (C:ℝ)^2) ≤ gap k t * L) :
    tilt k t * (jointQuota k t h C ⌈amount k t h * L⌉₊ : ℝ) ≤ gap k t * L := by
  have hp := amount_pos hk hh
  have th := tilt_pos hk
  have hp' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have ceil := Nat.ceil_lt_add_one (mul_nonneg hp.le hl)
  have c := mul_le_mul_of_nonneg_left ceil.le (mul_nonneg th.le hp'.le)
  have eq : 2 * tilt k t * h * amount k t h = gap k t := by
    unfold amount
    field_simp
  unfold jointQuota quota
  push_cast
  linarith only [c,big,congrArg (· * L) eq]

theorem cuts_bounds {R b L : ℝ} (rb : 1 ≤ R) (bb : 1 ≤ b) (ll : 1 ≤ L) (C : ℕ)
    (big : 8*(b+1/8)*(b+1/4)*(1+2*C) ≤ L) :
    let l := ⌊R * L / (b+1/8)⌋₊
    (b+1/8)*l ≤ R*L ∧ R*L ≤ (b+1/4)*((l:ℝ)-2*C) ∧
      4*R*L ≤ ⌈4*R*L⌉₊ ∧ (⌈4*R*L⌉₊ : ℝ) ≤ 5*R*L := by
  intro l
  have pos : 0 < b + 1/8 := by linarith
  have pos' : 0 < b + 1/4 := by linarith
  have p : 0 < R := by linarith
  have q : 0 < L := by linarith
  have a : R*L < (l+1 : ℝ)*(b+1/8) := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have z : L ≤ R*L := le_mul_of_one_le_left q.le rb
  refine ⟨(le_div_iff₀' pos).mp (Nat.floor_le (by positivity)),?_,Nat.le_ceil _,?_⟩
  · apply le_of_mul_le_mul_left _ pos
    linarith only [mul_lt_mul_of_pos_left a pos',big,z]
  linarith only [z,ll,Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*R*L)]

theorem bounds_eventually (hk : t ≤ k) (ht : 1 ≤ t) (hh : 1 ≤ h) :
    ∀ᶠ n in atTop, ClockBounds n k t h (columns k t h n) (depth k t) (lowerCut k t n)
      (upperCut t n) := by
  let Z := depth k t
  have lg := logRows_grow ht
  have Nbig := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (rows_grow ht)
  have b := b_one hk
  filter_upwards [eventually_ge_atTop (2*t),Nbig.eventually (eventually_ge_atTop 1),
    Nbig.eventually (eventually_ge_atTop ((tilt k t+1)*Designs.b k t)),lg.eventually
      (eventually_ge_atTop 1),lg.eventually (eventually_ge_atTop (8*(Designs.b k t+1/8:ℝ)*
      (Designs.b k t+1/4:ℝ)*(1+2*Z))), (lg.const_mul_atTop (gap_pos hk)).eventually
        (eventually_ge_atTop (2*tilt k t*(threshold k t h Z + (h:ℝ)+(Z:ℝ)^2)))]
    with n size rn large ll big quota
  change 1 ≤ (N n t : ℝ) at rn
  change _ ≤ (N n t : ℝ) at large
  have np := zero_lt_one.trans_le rn
  obtain ⟨a,c,g,z⟩ := cuts_bounds rn b ll Z big
  refine ⟨np,ll,hk,ht,hh,size,by unfold depth; omega,by unfold depth; omega,?_,a,c,g,z,
    quota_bound hk hh Z (zero_le_one.trans ll) quota⟩
  rw [rate,← mul_div_assoc,div_le_iff₀ np,one_mul]
  exact large

end
end Designs.Draw
