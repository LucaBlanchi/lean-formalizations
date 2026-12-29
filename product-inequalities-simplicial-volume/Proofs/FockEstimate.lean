module

public import Proofs.FockCount

@[expose] public section

namespace ProductVolume.Fock

open Finset Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {n : ℕ}

def averaged (F : Form V 3) (G : Form V (n+1)) : Form V (n+3) :=
  (Singular.mass (n+3))⁻¹ • total (path F G)

theorem averaged_eq {F : Form V 3} {G : Form V (n+1)}
    (z : E 1 F = 0) (a : alternating F) (h : alternating G) (b : E 1 G = 0) :
    (((n:ℝ)+1)*((n:ℝ)+2)) • averaged F G = (2:ℝ) • L (matrix F) G := by
  ext x
  have B := total_raw (matrix F) h x
  have R := raw_tail (matrix F) (skew_matrix a) h b x
  have T := path_total (matrix F) (G:=G) x
  rw [shift_matrix z] at T
  simp only [averaged,Pi.smul_apply,smul_eq_mul]
  rw [Singular.mass_succ (n+2),Singular.mass_succ (n+1)]
  push_cast
  have H := Singular.mass_pos (n+1)
  rw [show (n:ℝ)+1+1 = n+2 by ring, show (n:ℝ)+2+1 = n+3 by ring]
  field_simp
  linear_combination ((n:ℝ)+1)*T + ((n:ℝ)+3)*B - 2*R

omit [Nonempty V] in
theorem interior_product {G : Form V (n+1)} {A : Two V} (h : skew A) (a : centered A) :
    J 1 (L A G) = L A (J 1 G) := by
  simp_rw [J_apply,commute h,Pi.one_apply,one_smul,sum_add_distrib,a.create,zero_add,map_sum]

theorem normalized_step {k r : ℕ} (hk : Fintype.card V = 2*k+1) (hr : r < k)
    {F : Form V 3} {G : Form V (2*r+1)}
    (z : E 1 F = 0) (a : alternating F) (f : ∀ x, |F x| ≤ 1)
    (h : alternating G) (b : E 1 G = 0) (e : E 1 (averaged F G) = 0) :
    ((2*r+1:ℝ)*(2*r+2))^2 * dot (averaged F G) (averaged F G) ≤
      4*((r:ℝ)+1)*(k-r : ℝ)*((2*k-1:ℝ)/3) * dot G G := by
  have Y := yang (skew_matrix a) (centered_matrix a) k hk r hr
    (J 1 G) (h.J _) (interior_closed h)
  have R : 0 ≤ rate k r := div_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hr.le))) (by positivity)
  have Z := Y.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (floor_energy a z f hk (by omega)) R) (positive _))
  have C := cocycle_norm (show alternating (averaged F G) from (alternating_total _).smul _) e
  have D := cocycle_norm h b
  have B := congrArg (J 1) (averaged_eq z a h b)
  rw [map_smul,map_smul,interior_product (skew_matrix a) (centered_matrix a)] at B
  have S := congrArg (fun x => dot x x) B
  rw [dot_smul,dot_smul',dot_smul,dot_smul',C] at S
  rw [D] at Z
  push_cast at S
  have P : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  have K : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply le_of_mul_le_mul_left _ P
  have H : rate k r * ((k:ℝ)*(2*k-1)/3) = (r+1:ℝ)*(k-r : ℝ)*((2*k-1:ℝ)/3) := by
    unfold rate;field_simp
  rw [H] at Z
  linarith only [Z,S]

end
end ProductVolume.Fock
