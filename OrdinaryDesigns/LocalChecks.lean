module

public import OrdinaryDesigns.TileAssembly
public import OrdinaryDesigns.LinkFaces
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Bounds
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

abbrev Word (n t M : ℕ) := Face n t → ZMod M

def pair (f : Word n t M) (V : Family n t) := ∑ e ∈ V, f e

/-- Functions on rows are identified even when built from different
coefficient lists. -/
def Valid (k : ℕ) (tiles : Finset (Family n t)) (A : Family n t) (f : Word n t M) :=
  (∀ e ∉ A, f e = 0) ∧ ∀ W ⊆ A, Tilewise k tiles W → pair f W = 0

def code (M k : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A : Family n t) :=
  univ.filter (Valid (M := M) k tiles A)

omit [NeZero M] in
theorem valid_zero : Valid k tiles A (0 : Word n t M) :=
  ⟨fun _ _ => rfl,fun _ _ _ => by simp [pair]⟩

omit [NeZero M] in
theorem pair_add (f g : Word n t M) (V : Family n t) :
    pair (f+g) V = pair f V + pair g V := by simp [pair,sum_add_distrib]

omit [NeZero M] in
theorem Valid.add {f g : Word n t M} (a : Valid k tiles A f) (b : Valid k tiles A g) :
    Valid k tiles A (f+g) := by
  refine ⟨fun e h => by simp [a.1 e h,b.1 e h],?_⟩
  intro W s d
  rw [pair_add,a.2 _ s d,b.2 _ s d,zero_add]

omit [NeZero M] in
theorem Valid.neg {f : Word n t M} (a : Valid k tiles A f) : Valid k tiles A (-f) := by
  refine ⟨fun e h => by simp [a.1 e h],?_⟩
  intro W s d
  have b := a.2 _ s d
  simp [pair] at b ⊢
  exact b

theorem mem_code {f : Word n t M} : f ∈ code M k tiles A ↔ Valid k tiles A f := by
  simp [code]

def modulus (k : ℕ) := (2^k).factorial

instance modulus_ne (k : ℕ) : NeZero (modulus k) := ⟨(Nat.factorial_pos _).ne'⟩

def Base (k t M : ℕ) := ∀ j < t, L k t j ∣ M

theorem base (ht : t ≤ k) : Base k t (modulus k) := by
  intro j hj
  exact Nat.dvd_factorial (Nat.choose_pos (by omega : t-j ≤ k-j))
    ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le k j)))

def star (M k : ℕ) (V : Family n t) (S : Face n j) : Word n t M :=
  fun e => if e ∈ V ∧ S.val ⊆ e.val then ((M / L k t j : ℕ) : ZMod M) else 0

theorem star_zero (b : Base k t M) (lt : j < t) (S : Face n j) :
    pair (star M k V S) W = 0 ↔ L k t j ∣ degree (W ∩ V) S.val := by
  have l := b j lt
  have qp : 0 < M / L k t j := Nat.div_pos
    (Nat.le_of_dvd (NeZero.pos M) l) (Nat.pos_of_dvd_of_pos l (NeZero.pos M))
  have eq : pair (star M k V S) W =
      ((degree (W ∩ V) S.val * (M / L k t j) : ℕ) : ZMod M) := by
    simp only [pair,star,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_mul,degree]
    congr 3
    ext e
    simp [and_assoc]
  rw [eq,ZMod.natCast_eq_zero_iff]
  conv_lhs => lhs; rw [← Nat.mul_div_cancel' l]
  exact Nat.mul_dvd_mul_iff_right qp

theorem local_test (b : Base k t M) {T : Family n t} (mem : T ∈ tiles)
    (lt : j < t) (S : Face n j) : star M k (T ∩ A) S ∈ code M k tiles A := by
  refine mem_code.mpr ⟨fun e h => by simp [star,h],?_⟩
  intro W sub d
  rw [star_zero b lt,← inter_assoc,inter_eq_left.mpr (inter_subset_left.trans sub)]
  exact Link.dvd_iff.mp (d T mem) _ lt S

theorem local_iff (b : Base k t M) (sub : V ⊆ A) :
    Tilewise k tiles V ↔ ∀ f ∈ code M k tiles A, pair f V = 0 := by
  refine ⟨fun h f hf => (mem_code.mp hf).2 V sub h,?_⟩
  intro h T mem
  rw [Link.dvd_iff]
  intro j lt S
  have z := h _ (local_test b mem lt S)
  rwa [star_zero b lt,← inter_assoc,inter_eq_left.mpr (inter_subset_left.trans sub)] at z

end
end Designs.Fourier
