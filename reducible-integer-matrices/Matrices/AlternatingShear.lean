module

public import Matrices.AlternatingShell

@[expose] public section

namespace Matrices
open Matrix Module Submodule
noncomputable section

variable {n r : ℕ}

abbrev AltShear (m : Fin r → ℕ) := (i j : Fin r) → Fin (2^(m j-m i))

def altShearPower (m : Fin r → ℕ) := ∑ i, ∑ j, (m j-m i)

theorem altShear_card (m : Fin r → ℕ) : Fintype.card (AltShear m) = 2^altShearPower m := by
  simp only [AltShear,Fintype.card_pi,Fintype.card_fin,Finset.prod_pow_eq_pow_sum,altShearPower]

def altShearMatrix {m : Fin r → ℕ} (x : AltShear m) : IntSquare r :=
  Matrix.of fun i j => if i = j then 1 else (x i j).val

theorem altShearMatrix_inj {m : Fin r → ℕ} :
    Function.Injective (altShearMatrix (m := m)) := by
  intro x y he
  funext i j
  apply Fin.ext
  by_cases hij : i = j
  · subst j
    have hx := (x i i).isLt
    have hy := (y i i).isLt
    simp only [Nat.sub_self,pow_zero] at hx hy
    omega
  · have hh := congrArg (fun M => M i j) he
    simpa [altShearMatrix,hij] using hh

theorem altShearMatrix_lower {m : Fin r → ℕ} (hm : Monotone m) (x : AltShear m)
    (i j) (hji : j < i) : altShearMatrix x i j = 0 := by
  have hx := (x i j).isLt
  simp only [Nat.sub_eq_zero_of_le (hm hji.le),pow_zero] at hx
  simp [altShearMatrix,hji.ne',show (x i j).val = 0 by omega]

theorem altShearMatrix_det {m : Fin r → ℕ} (hm : Monotone m) (x : AltShear m) :
    ((altShearMatrix x).map (Int.castRingHom ℚ)).det ≠ 0 := by
  have hu : (altShearMatrix x).IsUpperTriangular := fun {i j} h => altShearMatrix_lower hm x i j h
  change ((Int.castRingHom ℚ).mapMatrix (altShearMatrix x)).det ≠ 0
  rw [← RingHom.map_det,Matrix.det_of_isUpperTriangular hu]
  simp [altShearMatrix]

theorem altShearMatrix_bound {m : Fin r → ℕ} (hm : Monotone m) (x : AltShear m)
    (i j) : (2:ℝ)^m i * |(altShearMatrix x i j : ℝ)| ≤ 2^m j := by
  rcases lt_trichotomy i j with hij|rfl|hji
  · have hx : ((x i j).val : ℝ) ≤ 2^(m j-m i) := by exact_mod_cast (x i j).isLt.le
    simp only [altShearMatrix,Matrix.of_apply,ite_eq_right hij.ne,Int.cast_natCast,
      Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_
    rw [← pow_add,Nat.add_sub_of_le (hm hij.le)]
  · simp [altShearMatrix]
  · rw [altShearMatrix_lower hm x i j hji,Int.cast_zero,abs_zero,mul_zero]
    positivity

namespace AltSpace
variable {m : Fin r → ℕ}

theorem shear_span (P : AltSpace n r) (hm : Monotone m) (x : AltShear m) :
    span ℚ (Set.range ((P.basis.B * altShearMatrix x).map (Int.castRingHom ℚ)).col) = P.val := by
  rw [Matrix.map_mul]
  apply Submodule.eq_of_le_of_finrank_le
  · exact (alternating_col_span_mul _ _).trans P.column_span.le
  · rw [← Matrix.rank_eq_finrank_span_cols,Matrix.rank_mul_eq_left_of_det_ne_zero _ _
      (altShearMatrix_det hm x),P.column_rank,P.property]

theorem shear_bound (P : AltSpace n r) (hp : P.shell = m) (x : AltShear m) (i j) :
    |((P.basis.B * altShearMatrix x) i j : ℝ)| ≤ (2*r : ℕ) * (2:ℝ)^m j := by
  have hm := P.shell_mono
  rw [hp] at hm
  rw [Matrix.mul_apply,Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k : Fin r, 2 * (2:ℝ)^m j := by
      apply Finset.sum_le_sum
      intro k _
      rw [Int.cast_mul,abs_mul]
      have h := P.column_bound i k
      rw [hp] at h
      refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (altShearMatrix_bound hm x k j) (by norm_num)
    _ = _ := by simp;ring

theorem shear_inj (hm : Monotone m) {P Q : AltSpace n r} {x y : AltShear m}
    (h : P.basis.B * altShearMatrix x = Q.basis.B * altShearMatrix y) :
    P = Q ∧ x = y := by
  have hp : P = Q := Subtype.ext (by rw [← P.shear_span hm x,h,Q.shear_span hm y])
  subst Q
  refine ⟨rfl,altShearMatrix_inj ?_⟩
  have he := congrArg (fun M => Matrix.map M (Int.castRingHom ℚ)) h
  simp only [Matrix.map_mul] at he
  have hh := alternating_cancel P.column_rank he
  ext i j
  exact Int.cast_injective (α := ℚ) (congrArg (fun M => M i j) hh)

end AltSpace
end
end Matrices
