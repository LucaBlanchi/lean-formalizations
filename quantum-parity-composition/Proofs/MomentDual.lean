module

public import Proofs.MomentCone
import Mathlib.Tactic.Linarith

/-! A sequence of quadratic metrics is dual to the Gram recursion. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Moment
open Finset
open scoped Classical
variable {A X : Type} [Fintype A] [Fintype X] {t : ℕ}

abbrev Stage (A : Type) (t : ℕ) := Option (Fin t × Option A)

def twist (i : Option A) : Op (Cube A) where
  toFun := fun v x => letter x i * v x
  map_add' u v := by ext; simp [mul_add]
  map_smul' c v := by ext;simp [mul_left_comm]

def conjugate (i : Option A) : Kernel (Cube A) →ₗ[ℝ] Kernel (Cube A) where
  toFun := fun H x y => letter x i * letter y i * H x y
  map_add' u v := by ext;simp [mul_add]
  map_smul' c v := by ext;simp [mul_left_comm]

omit [Fintype A] in
theorem conj_ray (i : Option A) (v : Vec (Cube A)) : conjugate i (ray v) = ray (twist i v) := by
  ext;simp [conjugate,ray,twist];ring

def slot (j : Fin (t+1)) : Kernel X →ₗ[ℝ] Record X t where
  toFun := fun H k => if j=k then H else 0
  map_add' u v := by ext;simp;split <;>simp
  map_smul' c v := by ext;simp;split <;>simp

def tick : Stage A t → Kernel (Cube A) →ₗ[ℝ] Record (Cube A) t
  | none => slot (Fin.last t)
  | some (j,i) => slot j.castSucc - (slot j.succ).comp (conjugate i)

def debt : Record X t →ₗ[ℝ] ℝ where
  toFun := fun P => ∑ j,((t:ℝ)+1-j) * ∑ x,P j x x
  map_add' u v := by simp [sum_add_distrib,mul_add]
  map_smul' c v := by simp [mul_sum,mul_left_comm _ c]

theorem debt_slot (j : Fin (t+1)) (H : Kernel X) :
    debt (slot j H) = ((t:ℝ)+1-j) * ∑ x,H x x := by
  change (∑ k, ((t:ℝ)+1-k) * ∑ x,slot j H k x x) = _
  rw [sum_eq_single j]
  · simp [slot]
  · intro k _ h;simp [slot,Ne.symm h]
  simp

theorem debt_tick (i : Stage A t) (H : Kernel (Cube A)) : debt (tick i H) = ∑ x,H x x := by
  rcases i with _|⟨j,i⟩
  · rw [tick,debt_slot];simp
  have e (x : Cube A) : conjugate i H x x = H x x := by cases i <;>simp [conjugate,letter]
  rw [tick,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,debt_slot,debt_slot]
  simp only [e,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  ring

def wanted (t : ℕ) (p : Vec (Cube A)) : Record (Cube A) t :=
  slot 0 (ray 1) - slot (Fin.last t) (ray p)

def metrics (P : Fin (t+1) → Form (Cube A)) :=
  (∀ v,0 ≤ P (Fin.last t) (ray v)) ∧ ∀ j : Fin t,∀ i v,
    P j.succ (ray (twist i v)) ≤ P j.castSucc (ray v)

theorem flow {p : Vec (Cube A)}
    (h : ∀ P : Fin (t+1) → Form (Cube A),metrics P →
      P (Fin.last t) (ray p) ≤ P 0 (ray 1)) :
    ∃ w : Witness (Cube A) (Stage A t),report tick w = wanted t p := by
  by_contra hn
  obtain ⟨L,hl,ha⟩ := separate tick debt debt_tick hn
  let P (j : Fin (t+1)) := L.comp (slot j)
  have he : metrics P := by
    refine ⟨ha none,fun j i v => ?_⟩
    have hu := ha (some (j,i)) v
    rw [tick,LinearMap.sub_apply,LinearMap.comp_apply,conj_ray,map_sub] at hu
    exact sub_nonneg.mp hu
  rw [wanted,map_sub] at hl
  exact (sub_neg.mp hl).not_ge (h P he)

end ParityComposition.Moment
