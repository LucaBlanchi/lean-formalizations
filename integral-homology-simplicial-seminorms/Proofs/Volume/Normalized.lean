module
public import Proofs.Volume.Cusp

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open SemidirectProduct
abbrev raw := B volume
def corr (x : E) := raw x x⁻¹ / 2
def N (x y : E) := raw x y - (corr x + corr y - corr (x*y))

lemma cob_N (x y z : E) :
    N y z - N (x*y) z + N x (y*z) - N x y =
      volume x.left (act x.right y.left) (act (x.right*y.right) z.left) := by
  simp only [N,mul_assoc]
  unfold raw
  linarith [delta_B vol_form vol_phi x y z]

@[simp] lemma raw_right (x : E) : raw x 1 = 0 := by simp [raw,B,Q_unit]
@[simp] lemma raw_left (x : E) : raw 1 x = 0 := by simp [raw,B,prim_left vol_form]
@[simp] lemma corr_unit : corr 1 = 0 := by simp [corr]
@[simp] lemma N_right (x : E) : N x 1 = 0 := by simp [N]
@[simp] lemma N_left (x : E) : N 1 x = 0 := by simp [N]

lemma deg_right (x y : E) : N (x*y) y⁻¹ + N x y = N y y⁻¹ := by
  have e := cob_N x y y⁻¹
  have a : act (x.right*y.right) (y⁻¹).left = (act x.right y.left)⁻¹ := by simp
  rw [a,vol_form.back,mul_inv_cancel,N_right] at e
  linarith

@[simp] lemma N_back (x : E) : N x x⁻¹ = 0 := by
  have e := deg_right x x⁻¹
  rw [inv_inv,mul_inv_cancel,N_left,zero_add] at e
  simp only [N,mul_inv_cancel,inv_mul_cancel,raw_left,corr,inv_inv] at e ⊢
  linarith

lemma N_two (x y : E) : N (x*y) y⁻¹ = -N x y := by
  exact eq_neg_of_add_eq_zero_left ((deg_right x y).trans (N_back y))

lemma N_one (x y : E) : N x⁻¹ (x*y) = -N x y := by
  have e := cob_N x x⁻¹ (x*y)
  have a : act x.right (x⁻¹).left = x.left⁻¹ := by simp
  have z (u w : F) : volume u u⁻¹ w = 0 := by simp [volume,V,cr]
  rw [a,z,mul_inv_cancel,N_left,inv_mul_cancel_left,N_back] at e
  linarith

end ZeroSeminorm.Vol
