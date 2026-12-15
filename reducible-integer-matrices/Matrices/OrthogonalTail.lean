module

public import Matrices.ShortRadius
public import Matrices.OrthogonalIncidence
public import Matrices.LineEntryData

@[expose] public section


namespace Matrices
open Real Submodule Module
noncomputable section

theorem primitive_short_orthogonal {n : ℕ} (hn : 3 ≤ n) {R s : ℝ}
    (hR : 0 < R) (hs : 0 < s) {v : Fin n → ℤ} (hv : PrimitiveVector v)
    (hH : ‖euclideanIntVector v‖ ≤ 2*R)
    (hM : s*R^(((n-1:ℕ):ℝ)⁻¹) ≤ orthogonalLastMinimum v) :
    ∃ w : Fin n → ℤ, PrimitiveVector w ∧
      ‖euclideanIntVector w‖ ≤ shortRadius (n-2) R s ∧ dotProduct w v = 0 := by
  have hd : 0 < n-2 := by omega
  have he : n-2+1=n-1 := by omega
  obtain ⟨w,hw,hmem,hb⟩ := primitive_section_short_product (integerHyperplane v)
    (d := n-2) (hv.hyperplane_finrank.trans (by omega))
  rw [hv.hyperplane_height] at hb
  change ‖euclideanIntVector w‖^(n-2)*orthogonalLastMinimum v ≤ _ at hb
  have hrad := shortRadius_power hd hR hs
  rw [he] at hrad
  have hprod : ‖euclideanIntVector w‖^(n-2)*(s*R^(((n-1:ℕ):ℝ)⁻¹)) ≤
      shortRadius (n-2) R s ^ (n-2)*(s*R^(((n-1:ℕ):ℝ)⁻¹)) := by
    calc
      _ ≤ ‖euclideanIntVector w‖^(n-2)*orthogonalLastMinimum v :=
        mul_le_mul_of_nonneg_left hM (pow_nonneg (norm_nonneg _) _)
      _ ≤ shortProductCost (n-2)*‖euclideanIntVector v‖ := hb
      _ ≤ shortProductCost (n-2)*(2*R) := mul_le_mul_of_nonneg_left hH (shortProductCost_pos _).le
      _ = _ := by rw [hrad]; ring
  have hwr : ‖euclideanIntVector w‖ ≤ shortRadius (n-2) R s := by
    apply le_of_pow_le_pow_left₀ hd.ne' (shortRadius_pos (n-2) hR hs).le
    exact le_of_mul_le_mul_right hprod (mul_pos hs (rpow_pos_of_pos hR _))
  exact ⟨w,hw,hwr,(mem_hyperplane_section w).mp hmem⟩

def orthogonalTailCost (n : ℕ) :=
  orthogonalBallCost n * (4*5^n) * (2+shortRadiusConstant (n-2))^(n-1) *
    shortRadiusConstant (n-2)^(n-1)

theorem orthogonal_tail_bound {n : ℕ} (hn : 3 ≤ n) {R s : ℝ} (hR : 1 ≤ R) (hs : 1 ≤ s)
    (V : Finset (Fin n → ℤ))
    (hv : ∀ v ∈ V, PrimitiveVector v ∧ ‖euclideanIntVector v‖ ≤ 2*R ∧
      s*R^(((n-1:ℕ):ℝ)⁻¹) ≤ orthogonalLastMinimum v) :
    (V.card:ℝ) ≤ orthogonalTailCost n * R^n * s^(-((n-1:ℕ):ℝ)/((n-2:ℕ):ℝ)) := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hsp : 0 < s := zero_lt_one.trans_le hs
  have hd : 0 < n-2 := by omega
  let r := shortRadius (n-2) R s
  let R' := (2+shortRadiusConstant (n-2))*R
  have hc := shortRadiusConstant_pos (n-2)
  have hrR : r ≤ R' := (shortRadius_le_radius hd hR hs).trans (by dsimp only [R']; nlinarith)
  have hu := orthogonal_incidence_bound (by omega : 2 ≤ n)
    (R := R') (r := r) (by unfold R'; positivity) (shortRadius_pos _ hp hsp).le hrR V (by
      intro v hm
      have hh := hv v hm
      refine ⟨hh.2.1.trans (by unfold R'; nlinarith),?_⟩
      exact primitive_short_orthogonal hn hp hsp hh.1 hh.2.1 hh.2.2)
  have he := shortRadius_volume hd hp hsp
  have hn1 : n-2+1=n-1 := by omega
  have hn2 : n-2+2=n := by omega
  rw [hn1,hn2] at he
  refine hu.trans_eq ?_
  dsimp only [R',r]
  rw [mul_pow]
  calc
    _ = orthogonalBallCost n*(4*5^n)*(2+shortRadiusConstant (n-2))^(n-1)*
        (R^(n-1)*shortRadius (n-2) R s ^ (n-1)) := by ring
    _ = _ := by rw [he]; unfold orthogonalTailCost; ring

end
end Matrices
