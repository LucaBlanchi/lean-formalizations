module

public import Proofs.SquareLocal

@[expose] public section

namespace ProductVolume.Singular

open Equiv Finset Chain Square
noncomputable section

variable {K : Family} {f : Co K 3}

def onePair (f : Co K 3) (z : K.obj 5) (σ : Perm (Fin 5)) : ℝ :=
  sgn σ * (tri f z (σ 2) (σ 0) (σ 1) * tri f z (σ 2) (σ 3) (σ 4))

theorem square_mean (f : Co K 3) (z : K.obj 5) :
    alternating (AW (alternating f) (alternating f)) (basis (z,z)) =
      (mass 5)⁻¹ * ∑ σ, onePair f z σ := by
  rw [alternating,LinearMap.comp_apply,alt_basis,map_smul,map_sum,smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro σ _
  rw [map_smul,smul_eq_mul,AW_basis]
  have e : σ ∘ front 2 2 = ![σ 0,σ 1,σ 2] := by funext a;fin_cases a <;> rfl
  have e' : σ ∘ back 2 2 = ![σ 2,σ 3,σ 4] := by funext a;fin_cases a <;> rfl
  simp only [K.compose,e,e']
  unfold onePair
  rw [← tri_cycle z (σ 0) (σ 1) (σ 2)]
  rfl

theorem three_pairs (f : Co K 3) (z : K.obj 5) (σ : Perm (Fin 5)) :
    onePair f z σ + onePair f z (σ * swap 1 3) + onePair f z (σ * swap 1 4) =
      sgn σ * pf (tri f z (σ 2)) (σ 0) (σ 1) (σ 3) (σ 4) := by
  have s (i j : Fin 5) (h : i ≠ j) : sgn (swap i j) = -1 := by simp [sgn,Perm.sign_swap h]
  simp only [onePair,sgn_mul,s 1 3 (by decide),s 1 4 (by decide),Perm.mul_apply,
    swap_apply_def, show (2:Fin 5) ≠ 1 by decide,show (2:Fin 5) ≠ 3 by decide,
    show (2:Fin 5) ≠ 4 by decide,show (0:Fin 5) ≠ 1 by decide,
    show (0:Fin 5) ≠ 3 by decide,show (0:Fin 5) ≠ 4 by decide,
    show (3:Fin 5) ≠ 1 by decide,show (4:Fin 5) ≠ 1 by decide,
    show (3:Fin 5) ≠ 4 by decide,show (4:Fin 5) ≠ 3 by decide,ite_true,ite_false]
  rw [tri_skew z (σ 2) (σ 3) (σ 1),pf]
  ring

theorem pf_sum (f : Co K 3) (z : K.obj 5) :
    3 * ∑ σ, onePair f z σ = ∑ σ : Perm (Fin 5),
      sgn σ * pf (tri f z (σ 2)) (σ 0) (σ 1) (σ 3) (σ 4) := by
  simp_rw [← three_pairs, sum_add_distrib]
  have eq (i j : Fin 5) : (∑ σ, onePair f z (σ * swap i j)) = ∑ σ, onePair f z σ :=
    Equiv.sum_comp (Equiv.mulRight (swap i j)) _
  rw [eq,eq];ring

theorem square_point (hf : Closed f) (hb : BoundedBy f 1) (z : K.obj 5) :
    |alternating (AW (alternating f) (alternating f)) (basis (z,z))| ≤ 5/12 := by
  rw [square_mean,abs_mul,abs_of_pos (inv_pos.mpr (mass_pos _)),inv_mul_le_iff₀ (mass_pos _)]
  have B : |3 * ∑ σ, onePair f z σ| ≤ ∑ _σ : Perm (Fin 5), (5/4:ℝ) := by
    rw [pf_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
    rw [abs_mul,sgn_abs,one_mul]
    exact (tri_admissible hf hb z _).absolute _ _ _ _
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),sum_const,card_univ,nsmul_eq_mul] at B
  unfold mass
  linarith

end
end ProductVolume.Singular
