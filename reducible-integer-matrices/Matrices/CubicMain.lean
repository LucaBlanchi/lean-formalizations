module

public import Matrices.CubicPolynomialCount
public import Matrices.ExceptionalTransfer

@[expose] public section

namespace Matrices
open Polynomial Finset Filter Real
noncomputable section

theorem cubic_exceptional_polynomials {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
      ((exceptionalPolynomials 3 T).card : ℝ) ≤ C*T^(3+ε) := by
  classical
  obtain ⟨C,hC,h⟩ := cubic_polynomial_count he
  refine ⟨C,hC,?_⟩
  intro T ht
  let S := (weightedIntegral_finite 3 T).toFinset.filter fun f =>
    Irreducible (f.map (Int.castRingHom ℚ)) ∧ ¬FullSymmetric 3 (f.map (Int.castRingHom ℚ))
  have hs : exceptionalPolynomials 3 T ⊆ S.image (Polynomial.map (Int.castRingHom ℚ)) := by
    intro f hf
    obtain ⟨hg,hi⟩ := mem_filter.mp hf
    obtain ⟨g,hmem,rfl⟩ := mem_image.mp hg
    exact mem_image.mpr ⟨g,mem_filter.mpr ⟨hmem,hi⟩,rfl⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans ?_
  rw [Real.rpow_add (by linarith),Real.rpow_ofNat,← mul_assoc]
  apply h ht
  intro f hf
  obtain ⟨hg,hi⟩ := mem_filter.mp hf
  exact ⟨(Set.Finite.mem_toFinset (weightedIntegral_finite 3 T)).mp hg,hi⟩

theorem cubic_exceptional_upper (b : Body) (hu : Prescribed.UniformBound 3)
    (ε : ℝ) (he : 0 < ε) :
    (fun T => (exceptionalCount 3 b T : ℝ) - reducibleCount 3 b T)
      =O[atTop] (fun T : ℝ => T^(6+ε)) := by
  classical
  obtain ⟨U,hU,h1⟩ := hu (ε/2) (by linarith)
  obtain ⟨P,_,h2⟩ := cubic_exceptional_polynomials (show 0 < ε/2 by linarith)
  refine Asymptotics.isBigO_iff.mpr ⟨P*U,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
  have ht0 : 0 < T := by linarith
  have h3 (f : ℚ[X]) (hf : f ∈ exceptionalPolynomials 3 T) :
      (charpolyMultiplicity 3 b T f : ℝ) ≤ U * T^(3+ε/2) := by
    refine le_trans (Nat.cast_le.mpr (charpolyMultiplicity_le_box 3 b T f)) ?_
    obtain ⟨g,hg,rfl⟩ := mem_image.mp (mem_filter.mp hf).1
    have hg' := (Set.Finite.mem_toFinset _).mp hg
    convert h1 g hg'.1 hg'.2.1 ht using 3
    norm_num
  have hle : reducibleCount 3 b T ≤ exceptionalCount 3 b T := by
    rw [exceptional_decomposition (by decide : 0 < 3)]
    omega
  rw [← Nat.cast_sub hle, exceptional_count_exact (by decide : 0 < 3) b ht0.le,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), Nat.cast_sum]
  refine (sum_le_sum h3).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (h2 ht) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.rpow_add ht0]
  congr 2
  ring

end
end Matrices
