module

public import Matrices.QuarticRows
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Matrices.Quartic
open Polynomial Finset
noncomputable section

def curvePoly {s : ℕ} (a : Fin s → ℚ) : ℚ[X] :=
  ∑ i, C (a i)*X^i.val

theorem curvePoly_coeff {s : ℕ} (a : Fin s → ℚ) (i : Fin s) :
    (curvePoly a).coeff i.val = a i := by
  simp [curvePoly,finsetSum_coeff,Fin.val_inj]

theorem curvePoly_le {s : ℕ} (a : Fin s → ℚ) : (curvePoly a).natDegree ≤ s := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_mul_le.trans (by simp : (C (a i)).natDegree+(X^i.val:ℚ[X]).natDegree ≤ i.val)).trans i.isLt.le

theorem curvePoly_eval {s : ℕ} (a : Fin s → ℚ) (x : ℤ) :
    (curvePoly a).eval (x:ℚ) = ∑ i, (x:ℚ)^i.val*a i := by
  simp only [curvePoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem curve_eliminate {s : ℕ} (a : Fin (s+s) → ℚ) (ha : a ≠ 0)
    (R : ℤ[X]) (hr : R.natDegree = 3) :
    ∃ G : ℚ[X], G ≠ 0 ∧ G.natDegree ≤ 2*s+3 ∧ ∀ x y : ℤ, R.eval x = 27*y^2 →
      (∑ j, (curveRow s x y j:ℚ)*a j) = 0 → G.IsRoot (x:ℚ) := by
  let U := curvePoly (fun i : Fin s => a (i.castAdd s))
  let V := curvePoly (fun i : Fin s => a (i.natAdd s))
  let F := R.map (Int.castRingHom ℚ)
  have hF : F.natDegree = 3 := (natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ)
    (Int.cast_injective (α := ℚ)) R).trans hr
  have hf : F ≠ 0 := by intro h; rw [h,natDegree_zero] at hF; omega
  have hu : U.natDegree ≤ s := curvePoly_le _
  have hv : V.natDegree ≤ s := curvePoly_le _
  refine ⟨C 27*U^2-F*V^2,sub_ne_zero.mpr ?_,?_,?_⟩
  · intro h
    by_cases hV : V = 0
    · have hU : U = 0 := by simpa [hV] using h
      apply ha
      ext i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · exact (curvePoly_coeff (fun j : Fin s => a (j.castAdd s)) k).symm.trans
          (by change U.coeff k.val = 0;rw [hU,coeff_zero])
      · exact (curvePoly_coeff (fun j : Fin s => a (j.natAdd s)) k).symm.trans
          (by change V.coeff k.val = 0;rw [hV,coeff_zero])
    have hd := congrArg natDegree h
    rw [natDegree_C_mul (by norm_num : (27:ℚ) ≠ 0),natDegree_mul hf (pow_ne_zero _ hV),
      hF,natDegree_pow,natDegree_pow] at hd
    omega
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_C_mul (by norm_num : (27:ℚ) ≠ 0),natDegree_pow]; omega
    · refine natDegree_mul_le.trans ?_
      rw [hF,natDegree_pow];omega
  · intro x y he hh
    have hxy : U.eval (x:ℚ) + (y:ℚ)*V.eval (x:ℚ) = 0 := by
      unfold U V
      rw [curvePoly_eval,curvePoly_eval,Finset.mul_sum]
      rw [Fin.sum_univ_add] at hh
      simp only [curveRow,Fin.append_left,Fin.append_right,Int.cast_mul,Int.cast_pow] at hh
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
    have he' : F.eval (x:ℚ) = 27*(y:ℚ)^2 := by
      unfold F
      rw [show (x:ℚ) = Int.castRingHom ℚ x from rfl,eval_map_apply,he]
      simp
    rw [IsRoot.def,eval_sub,eval_mul,eval_mul,eval_C,eval_pow,eval_pow,he',
      eq_neg_of_add_eq_zero_left hxy]
    ring

end
end Matrices.Quartic
