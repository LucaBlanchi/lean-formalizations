module

public import Proofs.BiasBernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

def deleted (T : Bits ι → Mat ι) (b : Bits ι) (i : ι) :=
  1 + T (update b i false) i i
def middle (T : Bits ι → Mat ι) (p : ℝ) (b : Bits ι) :=
  T b * mask p b * T b
def charge (T : Bits ι → Mat ι) (p : ℝ) (b : Bits ι) (i : ι) :=
  deleted T b i * (middle T p b i i - 1) + 1

omit [Fintype ι] [DecidableEq ι] in
theorem sign_off {i : ι} (hi : b i = true) : sign b i false = -1 := by simp [sign,bit,hi]

omit [Fintype ι] in
theorem deleted_eq (T : Bits ι → Mat ι) {i : ι} (hi : b i = true) :
    factor T b i false = deleted T b i := by
  rw [factor,sign_off hi,deleted];ring

theorem trace_kick (M : Mat ι) (k : ι) : trace (M*kick k) = M k k := by
  simp [kick,trace,Matrix.mul_diagonal]

theorem trace_sandwich (M N : Mat ι) (k : ι) :
    trace (M*kick k*M*N) = (M*N*M) k k := by
  rw [Matrix.mul_assoc,trace_mul_comm,←Matrix.mul_assoc,trace_kick]

namespace Regular
variable (h : Regular P γ p z C)
include h
local notation "T" => core P γ p z

theorem del_right {i : ι} (hi : b i = true) (k : ι) :
    T (update b i false) k i = deleted T b i * T b k i := by
  have hh := h.change_right b i k i false
  rw [sign_off hi] at hh
  unfold deleted
  linear_combination hh

theorem del_left {i : ι} (hi : b i = true) (k : ι) :
    T (update b i false) i k = deleted T b i * T b i k := by
  have hh := h.change_left b i i k false
  rw [sign_off hi] at hh
  unfold deleted
  linear_combination hh

theorem del_bound (b : Bits ι) (i : ι) : ‖deleted T b i‖ ≤ 1+C := by
  exact (norm_add_le ..).trans (add_le_add (norm_one (α:=ℂ)).le (h.ent ..))

theorem erase {i : ι} (hi : b i = true) :
    response P γ p z b - response P γ p z (update b i false) = charge T p b i := by
  have he : T (update b i false) = T b + deleted T b i • (T b*kick i*T b) :=
    (h.replace_matrix b i false).trans (by rw [deleted_eq _ hi])
  rw [response,response,mask_change,sign_off hi,neg_one_smul,Matrix.mul_add,
    Matrix.mul_neg,trace_add,trace_neg,trace_kick]
  conv_lhs => rhs;arg 1;lhs;rw [he,Matrix.add_mul,trace_add,Matrix.smul_mul,trace_smul,
    smul_eq_mul,trace_sandwich]
  unfold charge middle deleted;ring

theorem del_change {i j : ι} (hi : b i = true) (hj : b j = true) (hne : i ≠ j) :
    deleted T (update b j false) i - deleted T b i =
      deleted T (update b i false) j * (deleted T b i * T b i j) * (deleted T b i * T b j i) := by
  have hj' : update b i false j = true := by rwa [update_of_ne hne.symm]
  have he := h.replacement (update b i false) j i i false
  rw [deleted_eq _ hj',h.del_left hi j,h.del_right hi j] at he
  rw [deleted,deleted,add_sub_add_left_eq_sub,update_comm hne.symm]
  exact he

theorem middle_change (i : ι) {j : ι} (hj : b j = true) :
    middle T p (update b j false) i i - middle T p b i i =
      deleted T b j * (T b i j * middle T p b j i + middle T p b i j * T b j i) +
      (deleted T b j)^2 * (middle T p b j j - 1) * (T b i j*T b j i) := by
  let M := T b
  let D := mask p b
  let U := T (update b j false)
  let c := deleted T b j
  have he : U = M + c • (M*kick j*M) :=
    (h.replace_matrix b j false).trans (by rw [deleted_eq _ hj])
  have he2 : (U*D*U) i i = (M*D*M) i i + c*(M i j*(M*D*M) j i) +
      c*(((M*D*M) i j + c*(M i j*(M*D*M) j j))*M j i) := by
    have hh (k : ι) : (U*D*M) i k = (M*D*M) i k + c*(M i j*(M*D*M) j k) := by
      rw [he,Matrix.add_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc _ M D,Matrix.mul_assoc (M*kick j),kick_mul]
    calc
      _ = (U*D*(M + c • (M*kick j*M))) i i := by rw [←he]
      _ = _ := by
        rw [Matrix.mul_add,Matrix.mul_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hh,
          ←Matrix.mul_assoc (U*D),←Matrix.mul_assoc (U*D),kick_mul,hh]
  rw [middle,mask_change,sign_off hj,neg_one_smul,Matrix.mul_add,Matrix.mul_neg,Matrix.add_mul,
    Matrix.neg_mul,Matrix.add_apply,Matrix.neg_apply,kick_mul,h.del_right hj,h.del_left hj]
  change ((U*D*U) i i + -(c*M i j*(c*M j i))) - _ = _
  rw [he2]
  unfold M D c middle;ring
end Regular

end Bias

end ManovaMoments
