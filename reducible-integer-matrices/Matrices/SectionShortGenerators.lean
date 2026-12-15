module

public import Matrices.HeightMinima
public import Matrices.RationalHeightBound
public import Matrices.CoverLast

@[expose] public section


namespace Matrices
open Submodule Module

variable {n : ℕ} (P : Submodule ℚ (Fin n → ℚ))

theorem section_short_generators :
    let d := finrank ℚ P
    let B := (d:ℝ) * 2^d * (2^d * successive (euclideanSection P) (d-1))
    rationalSection P = span ℤ {z : Fin n → ℤ | z ∈ rationalSection P ∧ ‖euclideanIntVector z‖ ≤ B} := by
  intro d B
  let S := {z : Fin n → ℤ | z ∈ rationalSection P ∧ ‖euclideanIntVector z‖ ≤ B}
  have he (v : Fin n → ℤ) : euclideanIntVector v ∈ euclideanSpan P ↔ v ∈ rationalSection P := by
    change euclideanCoordinates n ((euclideanCoordinates n).symm (castRealVec n v)) ∈
      realSpan P ↔ castRatVec _ v ∈ P
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact rationalToReal_mem_realSpan P
  obtain ⟨v,w,u,h,hv,hs⟩ := euclideanSection_reduced P
  have hh := h.norm_le_last hv
  rw [hs] at hh
  let f := (((euclideanCoordinates n).symm.toLinearMap.restrictScalars ℤ).comp (castRealVec n))
  have hi : Function.Injective f := by
    intro x y heq
    have hu : castRealVec n x = castRealVec n y := (euclideanCoordinates n).symm.injective heq
    funext j
    apply Int.cast_injective (α := ℝ)
    simpa using congrFun hu j
  have hsub : euclideanSection P ≤ (Submodule.map f (span ℤ S)).comap
      ((euclideanSpan P).subtype.restrictScalars ℤ) := by
    rw [← hs]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hm : v i ∈ euclideanSection P := hs ▸ subset_span (Set.mem_range_self i)
    obtain ⟨z,hz⟩ := euclideanSection_integral P hm
    have heq : (v i).val = euclideanIntVector z := by
      ext j
      exact (hz j).trans (castRealVec_apply z j).symm
    refine ⟨z,subset_span ?_,heq.symm⟩
    exact ⟨(he z).mp (heq ▸ (v i).property), by rw [← heq]; exact hh i⟩
  apply le_antisymm _ (span_le.mpr fun _ hz => hz.1)
  intro z hz
  let x : euclideanSpan P := ⟨euclideanIntVector z,(he z).mpr hz⟩
  have hx : x ∈ euclideanSection P := by
    change euclideanCoordinates n (euclideanIntVector z) ∈ realIntegerLattice n
    rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
    exact mem_realIntegerLattice.mpr ⟨z,rfl⟩
  obtain ⟨y,hy,hzy⟩ := hsub hx
  have hyz : y = z := hi (show f y = f z from hzy)
  rwa [← hyz]

end Matrices
