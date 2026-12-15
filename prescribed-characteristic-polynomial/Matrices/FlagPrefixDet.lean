module

public import Matrices.FlagPrefixBasis
public import Matrices.FlagDiagonalCoprime

@[expose] public section


namespace Matrices
open Matrix Module Submodule InnerProductSpace MeasureTheory
noncomputable section
variable {n r : ℕ}

theorem unimodular_prefix_det (γ : GL (Fin n) ℤ) (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i j, i ≤ j → p j → p i) (W : Submodule ℚ (Fin n → ℚ))
    (h : span ℚ ((fun j k => (γ k j : ℚ)) '' {j | p j}) = W) :
    (∏ j with p j, |qrUpper (integralGLMap _ γ).val j j|) = rationalHeight W := by
  let V := euclideanSpan W
  let s := {j | p j}
  let b := integralColumns γ
  have hb : span ℝ (b '' s) = V := integralColumns_prefix γ _ _ h
  have hv : ∀ j : s, b j.val ∈ V := fun j => hb ▸ subset_span ⟨j.val,j.property,rfl⟩
  let v : s → V := fun j => ⟨b j.val,hv j⟩
  have hl : LinearIndependent ℝ v :=
    LinearIndependent.of_comp V.subtype (b.linearIndependent.comp _ Subtype.val_injective)
  have he : V.subtype ∘ v = s.domRestrict b := rfl
  have hs : span ℤ (Set.range v) = euclideanSection W := by
    let f := V.subtype.restrictScalars ℤ
    have hm : (span ℤ (Set.range v)).map f =
        euclideanIntegerLattice n ⊓ V.restrictScalars ℤ := by
      rw [Submodule.map_span,← Set.range_comp,show f ∘ v = s.domRestrict b from he,
        Set.range_domRestrict,int_prefix_span,hb,integralColumns_full]
    ext x
    have hi : Function.Injective f := Subtype.val_injective
    have hh := Submodule.comap_map_eq_of_injective hi (span ℤ (Set.range v))
    rw [← hh,hm]
    exact ⟨fun hx => hx.1,fun hx => ⟨hx,x.property⟩⟩
  have hd : Fintype.card s = finrank ℝ V := by
    rw [← hb,← Set.range_domRestrict]
    exact (finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)).symm
  have hu (j : s) : qrQ b j.val ∈ V := by
    apply Submodule.smul_mem
    rw [← hb]
    apply span_mono (Set.image_mono (show Set.Iic j.val ⊆ s from fun i hi => hp _ _ hi j.property))
    exact gramSchmidt_mem_span ℝ b le_rfl
  let u : s → V := fun i => ⟨qrQ b i.val,hu i⟩
  have ho : Orthonormal ℝ u := by
    constructor
    · exact fun i => (qrQ_orthonormal _ b.linearIndependent).1 i.val
    · exact fun _ _ hne => (qrQ_orthonormal _ b.linearIndependent).2 (fun hh => hne (Subtype.ext hh))
  let e := OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hd).ge
  have hr (i j : s) : e.toBasis.toMatrix v i j = qrR b i.val j.val := by
    rw [Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
      show e i = u i by simp [e]]
    rfl
  have ht : (e.toBasis.toMatrix v).IsUpperTriangular := by
    intro i j hji
    rw [hr]
    exact qrR_upper b hji
  let a := basisOfLinearIndependentOfCardEqFinrank' v hl hd
  have ha : ⇑a = v := by simp [a]
  have hev : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      measureReal_def,OrthonormalBasis.coe_toBasis,e.volume_parallelepiped,ENNReal.toReal_one]
  have heq : span ℤ (Set.range a) = euclideanSection W := by rw [ha,hs]
  have heq' : qrUpper (integralGLMap _ γ).val = qrR b := by
    unfold qrUpper
    exact congrArg qrR (funext fun j => (integralColumns_apply γ j).symm)
  rw [rationalHeight,heq']
  rw [← heq,ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain a volume),
    ZSpan.measureReal_fundamentalDomain a volume e.toBasis,hev,mul_one,ha,Basis.det_apply,
    Matrix.det_of_isUpperTriangular ht,Finset.abs_prod]
  simp only [hr]
  exact Finset.prod_subtype (Finset.univ.filter p) (by simp [s]) _

theorem flag_prefix_det (m : Fin (r+1) → ℕ) (γ : GL (Fin (∑ i, m i)) ℤ)
    (W : ℕ → Submodule ℚ (Fin (∑ i, m i) → ℚ)) (h : HasFlagColumns m γ W) (i : Fin r) :
    (∏ j with flagLevel m j < i.succ, |qrUpper (integralGLMap _ γ).val j j|) =
      rationalHeight (W i.succ.val) := by
  apply unimodular_prefix_det γ _ _ _ (h i.succ.castSucc)
  intro j k hjk hk
  apply lt_of_le_of_lt _ hk
  by_contra! hkj
  have hh := orderedBlockIndex_between m hkj ((orderedBlockIndex m).symm k).2
    ((orderedBlockIndex m).symm j).2
  unfold flagLevel at hh
  simp at hh
  exact hjk.not_gt hh

end
end Matrices
