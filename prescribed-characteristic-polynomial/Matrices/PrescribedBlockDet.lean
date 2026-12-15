module

public import Matrices.PrescribedBlockTest
public import Matrices.AveragingDetBound

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {r n : ℕ} (m : Fin r → ℕ)

theorem upper_iff {K : Type} [CommRing K] (M : Matrix (BlockIndex m) (BlockIndex m) K) :
    Upper m M ↔ M.BlockTriangular Sigma.fst := by
  constructor
  · intro h i j hij
    change unpackBlock M i.1 j.1 i.2 j.2 = 0
    rw [h _ _ hij]
    rfl
  intro h i j hij
  ext a b
  exact @h ⟨i,a⟩ ⟨j,b⟩ hij

def detCost (n : ℕ) := ((n+1 : ℝ)*(n+1)) ^ n

theorem upper_ratio {A B S : Matrix (BlockIndex m) (BlockIndex m) ℝ}
    (hA : Upper m A) (hB : Upper m B) (hb : IsUnit B) (he : A = S * B)
    (hs : frob S ≤ n+1) (i : Fin r) (hi : m i ≤ n) :
    |(unpackBlock A i i).det| ≤ detCost n * |(unpackBlock B i i).det| := by
  have ht : Upper m S := by
    apply (upper_iff m S).mpr
    let _ := hb.invertible
    have hh := ((upper_iff m A).mp hA).mul (Matrix.blockTriangular_inv_of_blockTriangular
      ((upper_iff m B).mp hB))
    rw [he,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (B.isUnit_iff_isUnit_det.mp hb),
      Matrix.mul_one] at hh
    exact hh
  have hd : unpackBlock A i i = unpackBlock S i i * unpackBlock B i i := by
    have hp := data_mul m (M:=S) (N:=B) (B:=fun i => unpackBlock S i i)
      (C:=fun i => unpackBlock B i i) ⟨ht,fun _ => rfl⟩ ⟨hB,fun _ => rfl⟩
    rw [he]
    exact hp.2 i
  rw [hd,det_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have he' (j k) : |unpackBlock S i i j k| ≤ n+1 :=
    (frob_entry S ⟨i,j⟩ ⟨i,k⟩).trans hs
  have hc : (m i : ℝ) ≤ n+1 := by exact_mod_cast hi.trans (Nat.le_succ _)
  apply (matrix_abs_det_le_pow (entry_operator_bound (by positivity) he')).trans
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc (by positivity)) _).trans
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by simp) (by simp)) hi)

end
end Matrices.Prescribed
