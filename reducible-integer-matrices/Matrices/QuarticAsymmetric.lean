module

public import Matrices.QuarticRemainder
public import Matrices.QuarticSquareCount
public import Matrices.QuarticPaired

@[expose] public section

namespace Matrices
open Polynomial Finset Filter Asymptotics
open scoped Classical
noncomputable section

theorem quarticAsymmetric_polynomials (b : Body) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
      (((quarticAsymmetric b T).image Matrix.charpoly).card:ℝ) ≤ C*T^6*T^ε := by
  obtain ⟨C,hC,h⟩ := Quartic.paired_charpoly_count he
  obtain ⟨D,hD,hh⟩ := Quartic.square_charpoly_count he
  refine ⟨C+D,by positivity,?_⟩
  intro T ht
  let P (A : IntSquare 4) := Quartic.Paired (quarticB A) (quarticC A) (quarticD A)
  let U := (quarticAsymmetric b T).filter P
  let V := (quarticAsymmetric b T).filter (fun A => ¬P A)
  have hc : quarticAsymmetric b T = U ∪ V := (filter_union_filter_not_eq P _).symm
  have hp := h ht U (by
    intro A ha
    obtain ⟨ha',hp⟩ := mem_filter.mp ha
    obtain ⟨hx,hy,_⟩ := quarticAsymmetric_criterion ha'
    exact ⟨hx,hy,hp⟩)
  have hs := hh ht V (by
    intro A ha
    obtain ⟨ha',hp⟩ := mem_filter.mp ha
    obtain ⟨hx,hy,hz⟩ := quarticAsymmetric_criterion ha'
    exact ⟨hx,hy,hz.resolve_left hp⟩)
  rw [hc,image_union,add_mul,add_mul]
  exact (Nat.cast_le.mpr (card_union_le _ _)).trans (by rw [Nat.cast_add];exact add_le_add hp hs)

theorem quarticAsymmetric_upper (b : Body) (hu : Prescribed.UniformBound 4)
    (ε : ℝ) (he : 0 < ε) :
    (fun T => ((quarticAsymmetric b T).card : ℝ)) =O[atTop] (fun T : ℝ => T^(12+ε)) := by
  obtain ⟨C,hC,h⟩ := quarticAsymmetric_polynomials b (half_pos he)
  obtain ⟨U,hU,hh⟩ := integerCharpoly_bound hu (half_pos he)
  refine IsBigO.of_bound (C*U) ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
  have ht' : 0 < T := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)]
  have hs := hh ht (quarticAsymmetric b T) (fun _ ha => (quarticAsymmetric_criterion ha).1)
  refine hs.trans ((mul_le_mul_of_nonneg_right (h ht) (by positivity)).trans_eq ?_)
  rw [show ((4:ℕ):ℝ)*(((4:ℕ):ℝ)-1)/2+ε/2 = 6+ε/2 by norm_num,
    Real.rpow_add ht',Real.rpow_add ht',Real.rpow_ofNat,Real.rpow_ofNat,
    show T^ε = T^(ε/2)*T^(ε/2) by rw [← Real.rpow_add ht',add_halves]]
  ring

end
end Matrices
