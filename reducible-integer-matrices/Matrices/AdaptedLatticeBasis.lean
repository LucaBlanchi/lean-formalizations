module

public import Matrices.ReducedExistence
public import Matrices.ReducedLiftPair
public import Matrices.BlockLiftIndependent
public import Matrices.AdaptedTriangularForm

@[expose] public section


namespace Matrices
open Module Submodule Matrix

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Γ : Submodule ℤ E) (P : Submodule ℝ E)

/-- An integral basis adapted to the section, with the two reduced frames
and the orthonormal coordinates in which its shear lies in the unit cube. -/
structure AdaptedLatticeBasis (k l : ℕ) where
  v : Fin k → P
  w : Fin k → P
  u : Fin k → Fin k → ℝ
  v' : Fin l → Pᗮ
  w' : Fin l → Pᗮ
  u' : Fin l → Fin l → ℝ
  reduced : ReducedFrame v w u
  independent : LinearIndependent ℝ v
  section_span : span ℤ (Set.range v) = Γ.comap (P.subtype.restrictScalars ℤ)
  reduced' : ReducedFrame v' w' u'
  independent' : LinearIndependent ℝ v'
  projected_span : span ℤ (Set.range v') =
    Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
  X : Matrix (Fin k) (Fin l) ℝ
  cube : ∀ i j, X i j ∈ Set.Ico (0 : ℝ) 1
  basis : Basis (Fin k ⊕ Fin l) ℤ Γ
  coords : OrthonormalBasis (Fin k ⊕ Fin l) ℝ E
  first : ∀ i, (basis (Sum.inl i) : E) = (v i : E)
  second : ∀ j, Pᗮ.orthogonalProjectionOnto (basis (Sum.inr j) : E) = v' j
  matrix : coords.toBasis.toMatrix (fun i => (basis i : E)) =
    fromBlocks (diagonal (fun i => ‖w i‖) * Matrix.of u)
      ((diagonal (fun i => ‖w i‖) * Matrix.of u) * X)
      0 (diagonal (fun i => ‖w' i‖) * Matrix.of u')

theorem exists_adapted_lattice_basis {k l : ℕ}
    [DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ))]
    [DiscreteTopology (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ))]
    (hs : span ℝ ((Γ.comap (P.subtype.restrictScalars ℤ)) : Set P) = ⊤)
    (ht : span ℝ (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) : Set Pᗮ) = ⊤)
    (hk : finrank ℝ P = k) (hl : finrank ℝ Pᗮ = l) :
    Nonempty (AdaptedLatticeBasis Γ P k l) := by
  obtain ⟨v,w,u,h,hv,hL⟩ := exists_reduced_frame _ hs hk
  obtain ⟨v',w',u',h',hv',hL'⟩ := exists_reduced_frame _ ht hl
  have hr := hv.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin _).trans hk.symm)
  obtain ⟨z,t,hz,hq,ht',hp,_⟩ := reduced_lift_pair Γ P v v' hL hr hL'
  let p := Pᗮ.orthogonalProjectionOnto.toLinearMap
  have he : p ∘ z = v' := funext hq
  have hi : LinearIndependent ℝ (p ∘ z) := he.symm ▸ hv'
  have hg : span ℤ (Set.range (p ∘ z)) = Γ.map (p.restrictScalars ℤ) := by
    rw [he]; exact hL'
  let b := blockLiftBasis p (hv.map' P.subtype P.ker_subtype) hi
    (section_span_ker Γ P v hL) hz hg
  have hb : (fun i => (b i : E)) = Sum.elim (fun i => (v i : E)) z :=
    funext (blockLiftBasis_apply _ _ _ _ _ _)
  obtain ⟨a,ha⟩ := adapted_triangular_form h h' hk hl z t hp hq
  refine ⟨⟨v,w,u,v',w',u',h,hv,hL,h',hv',hL',Matrix.of t,ht',b,a,?_,?_,?_⟩⟩
  · intro i
    exact congrFun hb (Sum.inl i)
  · intro j
    exact (congrArg Pᗮ.orthogonalProjectionOnto (congrFun hb (Sum.inr j))).trans (hq j)
  · rw [hb]
    exact ha

end Matrices
