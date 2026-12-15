module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section


namespace Matrices
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Γ : Submodule ℤ E) (P Q : Submodule ℝ E)

noncomputable def flagLayer := Q ⊓ Pᗮ

noncomputable def flagLayerLattice : Submodule ℤ (flagLayer P Q) :=
  (Γ ⊓ Q.restrictScalars ℤ).map
    ((flagLayer P Q).orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)

theorem flagLayer_zero {x : E} (hx : x ∈ P) :
    (flagLayer P Q).orthogonalProjectionOnto x = 0 := by
  rw [orthogonalProjectionOnto_eq_zero_iff]
  exact orthogonal_le (show flagLayer P Q ≤ Pᗮ from inf_le_right)
    (show x ∈ Pᗮᗮ by rwa [orthogonal_orthogonal])

theorem flagLayer_projection (h : P ≤ Q) {x : E} (hx : x ∈ Q) :
    ((flagLayer P Q).orthogonalProjectionOnto x : E) = (Pᗮ.orthogonalProjectionOnto x : E) := by
  have hm : (Pᗮ.orthogonalProjectionOnto x : E) ∈ flagLayer P Q := by
    refine ⟨?_,(Pᗮ.orthogonalProjectionOnto x).property⟩
    rw [P.orthogonalProjectionOnto_orthogonal]
    exact Q.sub_mem hx (h (P.orthogonalProjectionOnto x).property)
  let y : flagLayer P Q := ⟨_,hm⟩
  have hy : (flagLayer P Q).orthogonalProjectionOnto y.val = y :=
    orthogonalProjectionOnto_mem_subspace_eq_self _
  change (flagLayer P Q).orthogonalProjectionOnto (Pᗮ.orthogonalProjectionOnto x : E) = y at hy
  rw [P.orthogonalProjectionOnto_orthogonal] at hy
  change (flagLayer P Q).orthogonalProjectionOnto (x - (P.orthogonalProjectionOnto x : E)) = y at hy
  rw [map_sub,flagLayer_zero P Q (P.orthogonalProjectionOnto x).property,sub_zero] at hy
  exact congrArg Subtype.val hy

theorem flagLayer_remainder (h : P ≤ Q) {x : E} (hx : x ∈ Q) :
    x - ((flagLayer P Q).orthogonalProjectionOnto x : E) ∈ P := by
  rw [flagLayer_projection P Q h hx,P.orthogonalProjectionOnto_orthogonal]
  change x - (x - (P.orthogonalProjectionOnto x : E)) ∈ P
  rw [sub_sub_cancel]
  exact (P.orthogonalProjectionOnto x).property

theorem flagLayer_finrank (h : P ≤ Q) :
    finrank ℝ P + finrank ℝ (flagLayer P Q) = finrank ℝ Q := by
  have hu : P ⊔ flagLayer P Q = Q := by
    refine le_antisymm (sup_le h inf_le_left) fun x hx => ?_
    exact mem_sup.mpr ⟨_,flagLayer_remainder P Q h hx,_,((flagLayer P Q).orthogonalProjectionOnto x).property,
      sub_add_cancel _ _⟩
  have hi : P ⊓ flagLayer P Q = ⊥ :=
    (P.orthogonal_disjoint.mono_right (show flagLayer P Q ≤ Pᗮ from inf_le_right)).eq_bot
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,hu,hi,finrank_bot,add_zero]

theorem flagLayerLattice_projected (h : P ≤ Q) {v : flagLayer P Q}
    (hv : v ∈ flagLayerLattice Γ P Q) :
    (⟨v.val,v.property.2⟩ : Pᗮ) ∈ Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) := by
  obtain ⟨x,hx,rfl⟩ := hv
  exact ⟨x,hx.1,Subtype.ext (flagLayer_projection P Q h hx.2).symm⟩

theorem flagLayerLattice_discrete (h : P ≤ Q)
    [DiscreteTopology (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ))] :
    DiscreteTopology (flagLayerLattice Γ P Q) := by
  let L := flagLayerLattice Γ P Q
  let Δ := Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
  let f : L → Δ := fun v => ⟨_,flagLayerLattice_projected Γ P Q h v.property⟩
  have hc : Continuous f :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have he : f ⁻¹' ({0} : Set Δ) = ({0} : Set L) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun he => Subtype.ext (Subtype.ext (congrArg (fun y : Δ => y.val.val) he)), by rintro rfl; rfl⟩
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  rw [← he]
  exact (isOpen_discrete _).preimage hc

theorem flagLayerLattice_full
    (hs : span ℝ ((Γ.comap (Q.subtype.restrictScalars ℤ)) : Set Q) = ⊤) :
    span ℝ (flagLayerLattice Γ P Q : Set (flagLayer P Q)) = ⊤ := by
  let F := (flagLayer P Q).orthogonalProjectionOnto.toLinearMap.comp Q.subtype
  have hf : Function.Surjective F := fun y => ⟨⟨y.val,y.property.1⟩,
    orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have he : span ℝ (F '' ((Γ.comap (Q.subtype.restrictScalars ℤ)) : Set Q)) = ⊤ := by
    rw [← map_span, hs, Submodule.map_top, LinearMap.range_eq_top.mpr hf]
  apply top_unique
  rw [← he]
  apply span_mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x.val,⟨hx,x.property⟩,rfl⟩

end Matrices
