module
public import Proofs.Dense
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Lattice
open Finset

def dot (u v : V) := ∑ i, u i * v i

theorem swap (u v : V) : dot u v = dot v u := by simp [dot,mul_comm]

@[simp] theorem dot_add (u v w : V) : dot (u+v) w = dot u w + dot v w := by
  simp [dot,add_mul,sum_add_distrib]

@[simp] theorem dot_smul (t : ℝ) (u v : V) : dot (t • u) v = t * dot u v := by
  simp [dot,mul_assoc,mul_sum]

@[simp] theorem dot_scale (t : ℝ) (u v : V) : dot u (t • v) = t * dot u v := by
  rw [swap,dot_smul,swap]

@[simp] theorem dot_minus (u v : V) : dot (-u) v = - dot u v := by
  simp [dot,sum_neg_distrib]

theorem coord_sq (u : V) (i : Fin 4) : (u i)^2 ≤ dot u u := by
  rw [sq]
  exact single_le_sum (f := fun i => u i * u i) (fun _ _ => mul_self_nonneg _) (mem_univ i)

theorem dot_nn (u : V) : 0 ≤ dot u u := (sq_nonneg _).trans (coord_sq u 0)

def len (u : V) := Real.sqrt (dot u u)

theorem len_nn (u : V) : 0 ≤ len u := Real.sqrt_nonneg _
theorem len_sq (u : V) : len u ^2 = dot u u := Real.sq_sqrt (dot_nn u)

theorem len_pos {u : V} (hu : u ≠ 0) : 0 < len u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  exact Real.sqrt_pos.mpr ((sq_pos_of_ne_zero hi).trans_le (coord_sq u i))

theorem dot_le {u v : V} (hu : dot u u = 1) (hv : dot v v = 1) :
    |dot u v| ≤ 1 := by
  have h (z : V) (hz : dot z z = 1) : dot u z ≤ 1 := by
    have e := dot_nn (u + -z)
    rw [dot_add,swap u _,dot_add,dot_minus,swap z u,hu,dot_minus,
      swap z _,dot_add,dot_minus,hz] at e
    linarith
  rw [abs_le]
  have e := h (-v) (by rw [dot_minus,swap,dot_minus,hv,neg_neg])
  rw [swap,dot_minus,swap] at e
  exact ⟨by linarith,h _ hv⟩

theorem separated {u v : V} (hu : dot u u = 1) (hv : dot v v = 1)
    {t : ℝ} (h : ∃ i, 2*t ≤ (u i - v i)^2) (g : ∃ i, 2*t ≤ (u i + v i)^2) :
    |dot u v| ≤ 1 - t := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  have e := coord_sq (u + -v) i
  rw [Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg,dot_add,swap u _,dot_add,dot_minus,
    swap v u,hu,dot_minus,swap v _,dot_add,dot_minus,hv] at e
  have f := coord_sq (u + v) j
  rw [Pi.add_apply,dot_add,swap u _,dot_add,swap v u,hu,swap v _,dot_add,hv] at f
  rw [abs_le]
  constructor <;> linarith

def direction (u : V) : V := (len u)⁻¹ • u

theorem dir_eq (u : V) (h : 0 < len u) : len u • direction u = u :=
  smul_inv_smul₀ h.ne' _

theorem dir_unit (u : V) (h : 0 < len u) : dot (direction u) (direction u) = 1 := by
  rw [direction,dot_smul,dot_scale,← len_sq]
  field_simp

theorem unit_scaled {u : V} (hu : dot u u = 1) (t : ℝ) (ht : 0 < t) :
    len (t • u) = t ∧ direction (t • u) = u := by
  have h : len (t • u) = t := by
    rw [len,dot_smul,dot_scale,hu,mul_one,← sq,Real.sqrt_sq ht.le]
  exact ⟨h,by rw [direction,h,inv_smul_smul₀ ht.ne']⟩

theorem len_cont : Continuous len := by unfold len dot; fun_prop

theorem dir_cont {u : V} (h : 0 < len u) : ContinuousAt direction u :=
  (len_cont.continuousAt.inv₀ h.ne').smul continuousAt_id

end DiagonalAmalgam.Lattice
