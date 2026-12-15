module

public import Matrices.ShortProduct
public import Matrices.PrimitiveNormalize
public import Matrices.HyperplaneCovolume

@[expose] public section


namespace Matrices
open Submodule Module
noncomputable section

def shortProductCost (d : ℕ) : ℝ :=
  ((d+1:ℕ):ℝ)^d * (2:ℝ)^((d+1)*2*d) *
    ((((d+1:ℕ):ℝ)*2^(d+1)*2^(d+1))^(d+1))

theorem primitive_section_short_product {n : ℕ} (P : Submodule ℚ (Fin n → ℚ)) {d : ℕ}
    (hd : finrank ℚ P = d+1) :
    ∃ z : Fin n → ℤ, PrimitiveVector z ∧ z ∈ rationalSection P ∧
      ‖euclideanIntVector z‖^d * successive (euclideanSection P) d ≤
        shortProductCost d * rationalHeight P := by
  obtain ⟨x,hx,hx0,hb⟩ := section_short_product P hd
  obtain ⟨v,hv⟩ := euclideanSection_integral P hx
  have he : euclideanIntVector v = x.val := by
    ext i
    exact (euclideanIntVector_apply v i).trans (hv i).symm
  have hv0 : v ≠ 0 := by
    intro hzero
    apply hx0
    apply Subtype.ext
    rw [← he,hzero]
    simp [euclideanIntVector,castRealVec]
  obtain ⟨a,z,ha,hz,hvz⟩ := primitive_normalize v hv0
  have hcast : euclideanIntVector v = (a:ℤ) • euclideanIntVector z := by
    rw [hvz]
    exact (((euclideanCoordinates n).symm.toLinearMap.restrictScalars ℤ).comp (castRealVec n)).map_smul _ _
  have hzP : z ∈ rationalSection P := by
    have hvP : castRatVec (Fin n) v ∈ P := by
      apply (rationalToReal_mem_realSpan P).mp
      change euclideanCoordinates n (euclideanIntVector v) ∈ realSpan P
      rw [he]
      exact x.property
    have heq : castRatVec (Fin n) v = (a:ℚ) • castRatVec (Fin n) z := by
      rw [hvz]
      ext i
      simp [castRatVec,Pi.smul_apply]
    rw [heq] at hvP
    exact (P.smul_mem_iff (by exact_mod_cast ha.ne' : (a:ℚ) ≠ 0)).mp hvP
  have hn : ‖euclideanIntVector z‖ ≤ ‖x‖ := by
    have hnorm := congrArg norm hcast
    rw [he,norm_zsmul (𝕜 := ℝ),Int.cast_natCast,Real.norm_of_nonneg (Nat.cast_nonneg a)] at hnorm
    change ‖x‖ = (a:ℝ)*‖euclideanIntVector z‖ at hnorm
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [norm_nonneg (euclideanIntVector z)]
  refine ⟨z,hz,hzP,?_⟩
  have hl := zero_le_one.trans (one_le_section_successive P (i := d) (by omega))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn d) hl).trans (by
    simpa only [shortProductCost,mul_assoc] using hb)

end
end Matrices
