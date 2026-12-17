module

public import OrdinaryDesigns.Process
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace Designs.Draw
open Finset
noncomputable section

variable {n k : ℕ} {F : Family n k} {T U : Face n k} {x y w v : History n k}

theorem mem_order (hw : w ∈ orders F) : T ∈ w ↔ T ∉ F := by
  rw [← List.mem_toFinset,(mem_orders.mp hw).2]
  simp [allowed]

theorem cons_order : T :: w ∈ orders F ↔ T ∉ F ∧ w ∈ orders (insert T F) := by
  constructor
  · intro h
    have ht := (mem_order h).mp (List.mem_cons_self ..)
    obtain ⟨nd,hw⟩ := mem_orders.mp h
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    refine ⟨ht,mem_orders.mpr ⟨nd,?_⟩⟩
    ext V
    by_cases eq : V = T
    · simp [eq,no,allowed]
    have h' : V ∈ (T :: w).toFinset ↔ V ∈ allowed F := by rw [hw]
    simpa [allowed,eq] using h'
  rintro ⟨ht,hw⟩
  have no : T ∉ w := fun h => (mem_order hw).mp h (mem_insert_self _ _)
  refine mem_orders.mpr ⟨List.nodup_cons.mpr ⟨no,(mem_orders.mp hw).1⟩,?_⟩
  ext V
  rw [List.toFinset_cons,(mem_orders.mp hw).2]
  by_cases eq : V = T <;> simp [allowed,eq,ht]

theorem front (hw : w ∈ orders F) (ht : T ∉ F) : ∃ V W, w = V :: W := by
  cases w with
  | nil => exact (List.not_mem_nil ((mem_order hw).mpr ht)).elim
  | cons a l => exact ⟨a,l,rfl⟩

theorem relabel (hw : T :: w ∈ orders F) (hu : U ∉ F) :
    U :: w.map (Equiv.swap T U) ∈ orders F := by
  have ht := (cons_order.mp hw).1
  have eq : U :: w.map (Equiv.swap T U) = (T :: w).map (Equiv.swap T U) := by simp
  rw [eq]
  refine mem_orders.mpr ⟨(mem_orders.mp hw).1.map (Equiv.swap T U).injective,?_⟩
  ext V
  rw [List.mem_toFinset, List.mem_map]
  have iff : (∃ a ∈ T :: w, Equiv.swap T U a = V) ↔ Equiv.swap T U V ∈ T :: w := by
    constructor
    · rintro ⟨a,h,rfl⟩
      simpa using h
    exact fun h => ⟨_,h,Equiv.swap_apply_self _ _ _⟩
  rw [iff,mem_order hw]
  by_cases t : V = T
  · simp [t,hu,ht,allowed]
  by_cases u : V = U
  · simp [u,hu,ht,allowed]
  simp [Equiv.swap_apply_of_ne_of_ne t u,allowed]

/-- The first output is the independent block word. A forbidden or old
symbol is kept. A new allowed symbol requests the next element of w.
The second output records a spare ordering, used only to prove the law. -/
def shuffle (F : Family n k) : History n k → History n k → History n k × History n k
  | [], w => ([],w)
  | U :: x, w =>
    if U ∈ F then
      let z := shuffle F x w
      (U :: z.1,z.2)
    else match w with
      | [] => (U :: x,[])
      | T :: v =>
        let z := shuffle (insert T F) x v
        (T :: z.1,U :: z.2.map (Equiv.swap T U))

theorem preserves (hw : w ∈ orders F) (x : History n k) :
    (shuffle F x w).1.length = x.length ∧ (shuffle F x w).2 ∈ orders F := by
  induction x generalizing F w with
  | nil => exact ⟨rfl,hw⟩
  | cons U x ih =>
    by_cases hu : U ∈ F
    · simpa [shuffle,hu] using ih hw
    obtain ⟨T,v,rfl⟩ := front hw hu
    obtain ⟨ht,hv⟩ := cons_order.mp hw
    obtain ⟨len,ok⟩ := ih hv
    refine ⟨by simp [shuffle,hu,len],?_⟩
    simpa only [shuffle,hu,ite_false] using relabel (cons_order.mpr ⟨ht,ok⟩) hu

theorem recover (hw : w ∈ orders F) (hv : v ∈ orders F)
    (size : x.length = y.length) (eq : shuffle F x w = shuffle F y v) :
    x = y ∧ w = v := by
  induction x generalizing F w y v with
  | nil =>
    have hy : y = [] := List.length_eq_zero_iff.mp size.symm
    subst y
    exact ⟨rfl,congrArg Prod.snd eq⟩
  | cons U x ih =>
    cases y with
    | nil => simp at size
    | cons V y =>
      have len := Nat.succ.inj size
      by_cases hu : U ∈ F
      · by_cases hV : V ∈ F
        · simp only [shuffle, hu,hV,ite_true,Prod.mk.injEq,List.cons.injEq] at eq
          obtain ⟨rfl,rfl⟩ := ih hw hv len (Prod.ext eq.1.2 eq.2)
          exact ⟨congrArg (· :: x) eq.1.1,rfl⟩
        obtain ⟨T,z,rfl⟩ := front hv hV
        simp only [shuffle,hu,hV,ite_true,ite_false,Prod.mk.injEq,List.cons.injEq] at eq
        exact ((cons_order.mp hv).1 (eq.1.1 ▸ hu)).elim
      obtain ⟨T,z,rfl⟩ := front hw hu
      by_cases hV : V ∈ F
      · simp only [shuffle,hu,hV,ite_true,ite_false,Prod.mk.injEq,List.cons.injEq] at eq
        exact ((cons_order.mp hw).1 (eq.1.1.symm ▸ hV)).elim
      obtain ⟨T',z',rfl⟩ := front hv hV
      simp only [shuffle,hu,hV,ite_false,Prod.mk.injEq,List.cons.injEq] at eq
      obtain ⟨⟨rfl,e1⟩,rfl,e2⟩ := eq
      have inv := List.map_injective_iff.mpr (Equiv.swap T U).injective e2
      obtain ⟨rfl,rfl⟩ := ih (cons_order.mp hw).2 (cons_order.mp hv).2 len (Prod.ext e1 inv)
      exact ⟨rfl,rfl⟩

end
end Designs.Draw
