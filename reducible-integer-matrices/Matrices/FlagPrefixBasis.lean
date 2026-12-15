module

public import Matrices.FlagBasisReal
public import Matrices.RationalHeight
public import Matrices.IntegralGLDiscrete
public import Matrices.QRDomain

@[expose] public section


namespace Matrices
open Matrix Module Submodule InnerProductSpace MeasureTheory
noncomputable section
variable {n : ℕ}

def integralColumns (γ : GL (Fin n) ℤ) : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (unimodularRealBasis γ).map (euclideanCoordinates n).symm.toLinearEquiv

theorem integralColumns_apply (γ : GL (Fin n) ℤ) (i : Fin n) :
    integralColumns γ i = WithLp.toLp 2 ((integralGLMap _ γ).val.col i) := by
  ext j
  exact unimodularRealBasis_apply γ i j

theorem integralColumns_full (γ : GL (Fin n) ℤ) :
    span ℤ (Set.range (integralColumns γ)) = euclideanIntegerLattice n := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_realIntegerLattice.mpr
    refine ⟨γ.val.col i,?_⟩
    funext j
    rw [castRealVec_apply,integralColumns_apply]
    rfl
  · intro x hx
    obtain ⟨z,hz⟩ := mem_realIntegerLattice.mp
      (show euclideanCoordinates n x ∈ realIntegerLattice n from hx)
    apply (mem_span_range_iff_exists_fun ℤ).mpr
    refine ⟨(γ⁻¹).val *ᵥ z,?_⟩
    apply (euclideanCoordinates n).injective
    rw [← hz,map_sum]
    funext i
    rw [Finset.sum_apply,castRealVec_apply]
    have he : γ.val *ᵥ ((γ⁻¹).val *ᵥ z) = z := by rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
    conv_rhs => rw [← he]
    rw [mulVec,dotProduct,Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul,mul_comm,integralColumns_apply,map_zsmul,Pi.smul_apply,zsmul_eq_mul]
    rfl

theorem integralColumns_prefix (γ : GL (Fin n) ℤ) (s : Set (Fin n))
    (W : Submodule ℚ (Fin n → ℚ))
    (h : span ℚ ((fun j k => (γ k j : ℚ)) '' s) = W) :
    span ℝ (integralColumns γ '' s) = euclideanSpan W := by
  rw [← h,euclideanSpan,realSpan_unimodular]
  let e := (euclideanCoordinates n).symm.toLinearEquiv
  have he : ⇑(integralColumns γ) = e.toLinearMap ∘ unimodularRealBasis γ := by
    funext i
    exact Basis.map_apply _ _ _
  rw [he,Set.image_comp,← Submodule.map_span]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change euclideanCoordinates n ((euclideanCoordinates n).symm y) ∈ span ℝ (unimodularRealBasis γ '' s)
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  · intro hx
    exact ⟨euclideanCoordinates n x,hx,(euclideanCoordinates n).symm_apply_apply _⟩

theorem int_prefix_span {E : Type} [AddCommGroup E] [Module ℝ E]
    (b : Basis (Fin n) ℝ E) (s : Set (Fin n)) :
    span ℤ (b '' s) = span ℤ (Set.range b) ⊓ (span ℝ (b '' s)).restrictScalars ℤ := by
  refine le_antisymm (le_inf (span_mono (Set.image_subset_range _ _)) (span_le_restrictScalars ℤ ℝ _)) ?_
  intro x hx
  have hi := (Basis.mem_span_iff_repr_mem ℤ b x).mp hx.1
  have hs := b.repr_support_subset_of_mem_span s hx.2
  rw [← b.linearCombination_repr x,Finsupp.linearCombination_apply]
  apply sum_mem
  intro i h
  obtain ⟨z,hz⟩ := hi i
  change b.repr x i • b i ∈ _
  rw [← hz,algebraMap_smul]
  exact smul_mem _ _ (subset_span (Set.mem_image_of_mem b (hs h)))

end
end Matrices
