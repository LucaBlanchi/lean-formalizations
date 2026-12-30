module
public import Proofs.Volume.Triangle

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

lemma faces (x y z w : E) :
    tri y z w - tri x z w + tri x y w - tri x y z =
      volume (x⁻¹*y).left (act (x⁻¹*y).right (y⁻¹*z).left)
        (act ((x⁻¹*y).right*(y⁻¹*z).right) (z⁻¹*w).left) := by
  have e := cob_N (x⁻¹*y) (y⁻¹*z) (z⁻¹*w)
  rw [mul_assoc, mul_inv_cancel_left,mul_assoc y⁻¹, mul_inv_cancel_left] at e
  exact e

lemma int_bd (t : Fin 4 → E) : integral (Bar.bd E 2 (Bar.gen t)) =
    tri (t 1) (t 2) (t 3) - tri (t 0) (t 2) (t 3) + tri (t 0) (t 1) (t 3) -
      tri (t 0) (t 1) (t 2) := by
  rw [Bar.bd_gen,Fin.sum_univ_four]
  simp only [map_add,map_smul,integral_gen,smul_eq_mul]
  norm_num [sub_eq_add_neg]
  rfl

lemma int_bound : ∃ K : ℝ, 0 < K ∧ ∀ w, |integral (Bar.bd E 2 w)| ≤ K * ‖w‖ := by
  obtain ⟨K,hK,h⟩ := D_bound
  refine ⟨K,hK,fun w => ?_⟩
  rw [← Real.norm_eq_abs]
  refine Chain.bound (f:=integral.comp (Bar.bd E 2).toLinearMap) ?_ w
  intro t
  change ‖integral (Bar.bd E 2 (Chain.basis t))‖ ≤ K
  rw [← Bar.gen_unit,int_bd,faces,Real.norm_eq_abs]
  apply h

lemma at_peripheral (n : ℕ) :
    integral (Obstruction.mark (meridian^n) longitude) = n * (-2 * D η) := by
  have e := (commute_tc.pow_left n).eq
  rw [Obstruction.mark,map_sub,integral_avg,integral_avg]
  change tri 1 (meridian^n) (meridian^n*longitude) -
    tri 1 longitude (longitude*meridian^n) = _
  simp only [tri,inv_one,one_mul,inv_mul_cancel_left]
  simp only [N,e]
  suffices hh : raw (meridian^n) longitude - raw longitude (meridian^n) = n * (-2*D η) by
    linarith
  simp [raw,B,meridian,longitude,← map_pow,Q_c,prim_left vol_form,Q_unit,c_value]

end ZeroSeminorm.Vol
