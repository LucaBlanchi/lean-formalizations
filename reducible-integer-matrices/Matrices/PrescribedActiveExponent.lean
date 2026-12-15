module

public import Matrices.PrescribedLabelSum
public import Matrices.PrescribedProfile

@[expose] public section
namespace Matrices.Prescribed
open Finset Polynomial
noncomputable section
variable {n r : ℕ} (F : Factors n r) {A : Mat n} {w : Columns n r}
def Factors.activeOrbital (F : Factors n r) (w : Columns n r) :=
  ∑ s,(length w s)^2 * (F.p (primary w s)).natDegree.choose 2

theorem Factors.active_exponent (ha : A.charpoly=F.poly) (hw : F.profile A=w) :
    exponent F w = crossDegree (F.dims w) + F.activeOrbital w := by
  have h (k a : ℕ) : (k*a)^2 = 2*(a^2*k.choose 2)+k*a^2 := by
    rw [Nat.choose_two_right,mul_comm (a^2),←mul_assoc,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd,←add_mul,mul_pow]
    have he : k*(k-1)+k=k^2 := by
      rw [Nat.mul_sub,mul_one,sq]
      have := Nat.le_mul_self k
      omega
    rw [he]
  have he : ∑ s,(F.p (primary w s)).natDegree*(length w s)^2 = centralizerDegree F w :=
    active_sum w (fun i j => (F.p i).natDegree*(w i j)^2) (fun i j hj => by rw [hj];simp)
  have hs : (∑ s,(F.dims w s)^2) = 2*F.activeOrbital w + centralizerDegree F w := by
    simp only [Factors.dims,h,sum_add_distrib,←mul_sum,Factors.activeOrbital,he]
  have hd := sum_sq_add_two_crossDegree (F.dims w)
  rw [F.dims_sum ha hw,hs] at hd
  unfold exponent
  omega
end
end Matrices.Prescribed
