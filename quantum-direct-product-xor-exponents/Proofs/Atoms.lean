module

public import Proofs.Flow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Generators of the flow cone and their strictly positive trace. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]

def unitAt (x : X) (v : Vec X) (y i : X) := if i=x then v y else 0

theorem unit_gram (x : X) (v : Vec X) : gram (unitAt x v) = ray v := by
  ext i j;simp [gram,dot,unitAt,ray]

theorem ray_trace (a : ℝ) (v : Vec X) : traceF (ray v,a) = dot v v := rfl

theorem dot_pos (v : Vec X) (hv : v ≠ 0) : 0 < dot v v := by
  by_contra! h
  apply hv
  ext i
  have he := (dot_entry v i).trans h
  rcases mul_eq_zero.mp (le_antisymm he (mul_self_nonneg _)) with h|h <;>exact h

def answered (D : Y → MetricForm X) (a : Y) (v : Vec X) : Record X :=
  (ray v,D a (ray v))

def called (enc : X → Cube A) (z : ℝ) (i : A) (v : Vec X) : Record X :=
  (ray v-z^2 • ray (toggle enc i v),0)

variable (enc : X → Cube A) (D : Y → MetricForm X) (z : ℝ)

theorem answer_report [Nonempty X] (a : Y) (v : Vec X) :
    ∃ w,report enc D z w = answered D a v := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  let w : Witness X Y A := (fun b => if b=a then unitAt x v else 0,0)
  have he (b) : gram (w.1 b) = if b=a then ray v else 0 := by
    by_cases h : b=a <;>simp [h,w,gram_zero,unit_gram]
  refine ⟨w,Prod.ext ?_ ?_⟩
  · ext i j
    change (∑ b,gram (w.1 b) i j) + ∑ k,(1-z^2*signAt enc k i*signAt enc k j)*gram (w.2 k) i j =
      ray v i j
    simp only [he]
    simp [w,gram_zero,ite_apply]
  change (∑ b,D b (gram (w.1 b))) = D a (ray v)
  rw [sum_eq_single a]
  · simp [he]
  · intro b _ h;simp [he,h]
  · simp

theorem query_report [Nonempty X] (i : A) (v : Vec X) :
    ∃ w,report enc D z w = called enc z i v := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  let w : Witness X Y A := (0,fun j => if j=i then unitAt x v else 0)
  have he (j) : gram (w.2 j) = if j=i then ray v else 0 := by
    by_cases h : j=i <;>simp [h,w,gram_zero,unit_gram]
  refine ⟨w,Prod.ext ?_ ?_⟩
  · ext a b
    change (∑ y,gram (w.1 y) a b) + ∑ j,(1-z^2*signAt enc j a*signAt enc j b)*gram (w.2 j) a b =
      (ray v-z^2 • ray (toggle enc i v)) a b
    rw [sum_eq_single i]
    · simp [w,gram_zero,unit_gram,toggle,signAt,ray];ring
    · intro j _ h;simp [he,h]
    · simp
  change (∑ b,D b (gram (w.1 b))) = 0
  simp [w,gram_zero]

omit [Fintype A] in
theorem call_trace (i : A) (v : Vec X) :
    traceF (called enc z i v) = (1-z^2)*dot v v := by
  change (∑ x,(ray v-z^2 • ray (toggle enc i v)) x x) = _
  rw [dot,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ray,toggle]
  rw [mul_mul_mul_comm (phase _ _),phase_sq];ring

theorem trace_unit (a : ℝ) : traceF ((1 : Kernel X),a) = Fintype.card X := by
  simp [traceF]

theorem witness_one [Nonempty X] (a : Y) :
    ((1 : Kernel X),D a (ray 1)) ∈ slice enc D z := by
  obtain ⟨w,hw⟩ := answer_report enc D z a 1
  exact ⟨trace_unit _,w,by simpa [answered,show ray (1:Vec X) = 1 by ext;simp [ray]] using hw⟩

end DirectProduct
