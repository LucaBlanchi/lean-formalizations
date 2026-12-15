module

public import Matrices.ProjectedColumns
public import Matrices.FrameBounds
public import Matrices.RationalFactorHeight
public import Matrices.KernelDim

@[expose] public section


namespace Matrices
open Matrix Module Submodule Polynomial
noncomputable section
variable {n : ℕ}

theorem image_kernel_height (C : Matrix (Fin n) (Fin n) ℤ) {B : ℝ} (hb : 0 ≤ B)
    (hC : ∀ i j, |(C i j : ℝ)| ≤ B) :
    let k := finrank ℚ (imageQ C)
    rationalHeight (imageQ C) * rationalHeight (kernelQ C) ≤
      ((n : ℝ)*B*(k*2^k))^k := by
  intro k
  let W := kernelQ C
  have hd : finrank ℝ (euclideanSpan W)ᗮ = k := by
    have hh := (euclideanSpan W).finrank_add_finrank_orthogonal
    rw [euclideanSpan_finrank] at hh
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hh
    have hq := (C.map (Int.castRingHom ℚ)).toLin'.finrank_range_add_finrank_ker
    rw [finrank_pi,Fintype.card_fin] at hq
    change k + finrank ℚ W = n at hq
    omega
  obtain ⟨v,w,u,h,hv,hs⟩ := exists_reduced_frame (projectedLattice W) (projectedLattice_span W) hd
  have hl (i) : ∃ z, projectedQ C (castRatVec _ z) = v i := by
    have hm : v i ∈ projectedLattice W := hs ▸ subset_span (Set.mem_range_self i)
    obtain ⟨x,hx,hx'⟩ := hm
    obtain ⟨z,hz⟩ := mem_realIntegerLattice.mp
      (show euclideanCoordinates n x ∈ realIntegerLattice n from hx)
    have he : x = euclideanIntVector z := by
      rw [euclideanIntVector,hz,ContinuousLinearEquiv.symm_apply_apply]
    subst x
    exact ⟨z,hx'⟩
  choose z hz using hl
  let y (i) := C *ᵥ z i
  have hi : LinearIndependent ℚ (castRatVec (Fin n) ∘ y) :=
    projected_columns_independent C (z := z) (by simp_rw [hz]; exact hv)
  have he : span ℚ (Set.range (castRatVec (Fin n) ∘ y)) = imageQ C := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨_,(castRatVec_mulVec C (z i)).symm⟩
    · rw [finrank_span_eq_card hi,Fintype.card_fin]
  have hnorm (i) : ‖euclideanIntVector (y i)‖ ≤ ((n : ℝ)*B*(k*2^k)) * ‖w i‖ := by
    rw [show y i = C *ᵥ z i from rfl,← projected_column_image,hz, mul_assoc ((n:ℝ)*B)]
    exact (entry_mulVec_bound hb (A := C.map (Int.castRingHom ℝ)) hC _).trans
      (mul_le_mul_of_nonneg_left (h.norm_v_le i) (by positivity))
  have hh := (rationalHeight_le_columns _ hi he).trans
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hnorm i))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← h.covolume_eq hv hd hs, projectedLattice_covolume, ← div_eq_mul_inv] at hh
  exact (le_div_iff₀ (rationalHeight_pos W)).mp hh

def kernelProductConstant (n k l : ℕ) :=
  max 1 (((n:ℝ) * (((l:ℝ)+1)*(2*max 1 (n:ℝ))^n*(max 1 (n:ℝ))^l) * (k*2^k))^k)

theorem one_le_kernelProductConstant (n k l : ℕ) : 1 ≤ kernelProductConstant n k l :=
  le_max_left _ _

theorem complementary_height_bound {T : ℝ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T) {f g : ℚ[X]}
    (hg : g.Monic) (hc : IsCoprime f g)
    (he : f * g = (A.map (Int.castRingHom ℚ)).charpoly) :
    let B := (A.map (Int.castRingHom ℚ)).toLin'
    let k := f.natDegree
    let l := g.natDegree
    rationalHeight (LinearMap.ker (aeval B f)) * rationalHeight (LinearMap.ker (aeval B g)) ≤
      kernelProductConstant n k l * T^(k*l) := by
  intro B k l
  have hb : B.charpoly = f * g := (Matrix.charpoly_toLin' _).trans he.symm
  have ha : aeval B (f * g) = 0 := by rw [← hb, LinearMap.aeval_self_charpoly]
  have hw := primary_kernel_eq_range hc ha
  have hr := primary_kernel_finrank hc hb
  obtain ⟨G,hG,hdiv,hmap,hd⟩ := rational_charpoly_factor_integral hg (dvd_of_mul_left_eq _ he)
  have he' := polynomial_matrix_entry_bound hT hA (le_refl G.natDegree)
    (fun i _ => factor_coefficient_bound hT hA hG hdiv i)
  have hh := image_kernel_height (aeval A G) (by positivity) he'
  have him : imageQ (aeval A G) = LinearMap.ker (aeval B f) := by
    rw [imageQ, aeval_integer_matrix_toLin, hmap, hw]
  have hker : kernelQ (aeval A G) = LinearMap.ker (aeval B g) := by
    rw [kernelQ, aeval_integer_matrix_toLin, hmap]
  dsimp only at hh
  rw [him,hker,hr,hd] at hh
  apply hh.trans
  rw [Nat.mul_comm k,pow_mul]
  unfold kernelProductConstant
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [← mul_pow]
  unfold k l
  exact le_of_eq (by congr 1; ring)

end
end Matrices
