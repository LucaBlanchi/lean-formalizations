module
public import Proofs.Shifts

@[expose] public section
noncomputable section
namespace Cheeger.Code
open Stacks Classical Finset
variable (D : Code)

variable {C : Finset ℕ}
def build (l : List C) (w : C → ℕ) := (l.map fun j => D.unitMove j.val ^ w j).prod

theorem coordinates (l : List C) (hl : l.Nodup) (w : C → ℕ) :
    (D.atZero (D.build l w)).z = 0 ∧
    ∀ j : C, (D.atZero (D.build l w)).count j.val = if j ∈ l then (w j:ℤ) else 0 := by
  induction l with
  | nil =>
    refine ⟨rfl,fun j => ?_⟩
    simp [atZero,build,initial]
  | cons i l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp hl
    obtain ⟨ht,hw⟩ := ih nd
    let s := D.atZero (D.build l w)
    have h := D.power_formula i.val (w i) s
    refine ⟨h.1.trans ht,fun j => ?_⟩
    change ((D.unitMove i.val ^ w i).val s).count j.val = _
    rw [h.2,show s.z = 0 from ht]
    change (D.atZero (D.build l w)).count j.val + _ = _
    rw [hw]
    by_cases he : j = i
    · subst j; simp [out]
    simp [he,show j.val ≠ i.val from fun e => he (Subtype.ext e)]

theorem add_one (h : D.Clique C) (l : List C) (hl : l.Nodup) (i : C)
    (hi : i ∈ l) (w : C → ℕ) :
    D.unitMove i.val * D.build l w = D.build l (inc i w) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp hl
    have e (w : C → ℕ) : D.build (j::l) w = D.unitMove j.val ^ w j * D.build l w := rfl
    rw [e,e]
    by_cases he : j = i
    · subst j
      have eq : D.build l (inc i w) = D.build l w := by
        unfold build
        congr 1
        exact List.map_congr_left fun j hj => by
          simp [inc,Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      rw [eq,← mul_assoc,inc,Function.update_self,pow_succ']
    have commute := (D.exchange _ _ (h _ i.property _ j.property
      (fun e => he (Subtype.ext e.symm)))).pow_right (w j)
    rw [← mul_assoc,commute.eq,mul_assoc,ih nd (by simpa [Ne.symm he] using hi)]
    simp [inc,Function.update_of_ne he]

def points (n : ℕ) (w : C → ℕ) : D.group :=
  D.time ^ n * D.build univ.toList w

def grid (h : D.Clique C) : Grid D.time D.light C where
  point := D.points
  inj := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    have eq := congrArg D.atZero e
    change ((D.time^i).val (D.atZero (D.build univ.toList u))) =
      ((D.time^j).val (D.atZero (D.build univ.toList v))) at eq
    rw [time_pow,time_pow] at eq
    have hc (w : C → ℕ) := D.coordinates univ.toList (nodup_toList _) w
    have hi := congrArg State.z eq
    simp only [(hc u).1,(hc v).1,zero_add,Nat.cast_inj] at hi
    refine Prod.ext hi (funext fun k => ?_)
    have hk := congrArg (fun s => s.count k.val) eq
    simp only [(hc u).2 k,(hc v).2 k,mem_toList,mem_univ,ite_true,Nat.cast_inj] at hk
    exact hk
  time := by intro i w; rw [points,points,pow_succ',mul_assoc]
  lamp := by
    intro i w
    rw [points,points,← D.add_one h univ.toList (nodup_toList _) i (by simp) w]
    rw [unitMove,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

end Cheeger.Code
