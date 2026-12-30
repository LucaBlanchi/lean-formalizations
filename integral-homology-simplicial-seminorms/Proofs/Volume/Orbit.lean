module
public import Proofs.Volume.Twist

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

def P (x : F) := ρ x o
@[simp] lemma P_one : P 1 = o := by simp [P]
lemma P_mul (x y : F) : P (x*y) = ρ x (P y) := by simp [P]
lemma P_ne (x : F) : P x ≠ 0 := by
  intro h
  have hh := rho_det x o (0,1)
  rw [← show P x = ρ x o from rfl,h] at hh
  simp [det,o] at hh

def volume (x y z : F) := V o (P x) (P (x*y)) (P (x*y*z))

lemma shifted (x y z w : F) :
    V (P x) (P (x*y)) (P (x*y*z)) (P (x*y*z*w)) = volume y z w := by
  rw [mul_assoc (x*y),mul_assoc x y z,mul_assoc x y (z*w),P_mul,P_mul,P_mul]
  simp only [volume,P,V,cr,map_mul,Equiv.Perm.mul_apply,rho_det,mul_assoc]

lemma vol_form : Form volume where
  zero x y := by
    unfold volume
    rw [mul_one]
    linarith [flip₃ o (P x) (P (x*y)) (P (x*y))]
  back x y := by simp [volume,V,cr]
  left x y := by simp [volume,V,cr]
  coc x y z w := by
    have e := five_points (show o ≠ 0 from P_one ▸ P_ne 1) (P_ne x)
      (P_ne (x*y)) (P_ne (x*y*z)) (P_ne (x*y*z*w))
    rw [cob,shifted] at e
    simpa only [volume,mul_assoc] using e

lemma vol_phi (x y z : F) : volume (φ x) (φ y) (φ z) = volume x y z := by
  have t : T o = o := by simp [T,mat,o]
  have e (x : F) : P (φ x) = T (P x) := by simp [P,twist,t]
  have f (p : Point) : det o (T p) = det o p := by simp [det,o,T,mat]
  simp only [volume,← map_mul,e,V,cr,f]
  simp only [T,mat_det]

end ZeroSeminorm.Vol
