module

public import Matrices.BlockLiftSpan
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section


namespace Matrices
open Submodule

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) (P : Submodule ℝ E)
    (v : ι → P)

/-- The section, viewed in the ambient space, is the kernel on the lattice. -/
theorem section_span_ker (hv : span ℤ (Set.range v) = Γ.comap (P.subtype.restrictScalars ℤ)) :
    span ℤ (Set.range (fun i => (v i : E))) =
      Γ ⊓ LinearMap.ker (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) := by
  let f := P.subtype.restrictScalars ℤ
  change span ℤ (Set.range (f ∘ v)) = _
  rw [Set.range_comp, ← Submodule.map_span, hv]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨hy,?_⟩
    change Pᗮ.orthogonalProjectionOnto y.val = 0
    exact orthogonalProjectionOnto_orthogonal_apply_eq_zero y.property
  · rintro ⟨hx,hp⟩
    change Pᗮ.orthogonalProjectionOnto x = 0 at hp
    rw [orthogonalProjectionOnto_eq_zero_iff, orthogonal_orthogonal] at hp
    exact ⟨⟨x,hp⟩,hx,rfl⟩

variable [Fintype ι]

theorem reduced_section_lift (hv : span ℤ (Set.range v) = Γ.comap (P.subtype.restrictScalars ℤ))
    (hs : span ℝ (Set.range v) = ⊤) {w : Pᗮ}
    (hw : w ∈ Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) :
    ∃ (z : E) (t : ι → ℝ), z ∈ Γ ∧ Pᗮ.orthogonalProjectionOnto z = w ∧
      (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧ P.orthogonalProjectionOnto z = ∑ i, t i • v i := by
  obtain ⟨x,hx,rfl⟩ := hw
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp
    (show P.orthogonalProjectionOnto x ∈ span ℝ (Set.range v) by rw [hs]; trivial)
  let a := ∑ i, ⌊c i⌋ • v i
  have ha : (a : E) ∈ Γ := by
    change a ∈ Γ.comap (P.subtype.restrictScalars ℤ)
    rw [← hv]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self i))
  refine ⟨x - a.val,fun i => Int.fract (c i),Γ.sub_mem hx ha,?_,?_,?_⟩
  · rw [map_sub, orthogonalProjectionOnto_orthogonal_apply_eq_zero a.property,sub_zero]
    rfl
  · exact fun i => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  · rw [map_sub,orthogonalProjectionOnto_mem_subspace_eq_self]
    simp only [Int.fract,sub_smul,Finset.sum_sub_distrib,Int.cast_smul_eq_zsmul,hc,a]

/-- Lift the projected generators independently into the half-open cell of the section. -/
theorem reduced_lift_pair (w : κ → Pᗮ)
    (hv : span ℤ (Set.range v) = Γ.comap (P.subtype.restrictScalars ℤ))
    (hs : span ℝ (Set.range v) = ⊤)
    (hw : span ℤ (Set.range w) = Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) :
    ∃ (z : κ → E) (t : ι → κ → ℝ), (∀ j, z j ∈ Γ) ∧
      (∀ j, Pᗮ.orthogonalProjectionOnto (z j) = w j) ∧
      (∀ i j, t i j ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ j, P.orthogonalProjectionOnto (z j) = ∑ i, t i j • v i) ∧
      span ℤ (Set.range (fun i => (v i : E))) ⊔ span ℤ (Set.range z) = Γ := by
  choose z t hz hp ht he using fun j => reduced_section_lift Γ P v hv hs (w := w j)
    (by rw [← hw]; exact subset_span (Set.mem_range_self j))
  refine ⟨z,fun i j => t j i,hz,hp,fun i j => ht j i,he,?_⟩
  apply block_lift_span _ _ _ (section_span_ker Γ P v hv) hz
  change span ℤ (Set.range (fun j => Pᗮ.orthogonalProjectionOnto (z j))) = _
  simp only [hp, hw]

end Matrices
