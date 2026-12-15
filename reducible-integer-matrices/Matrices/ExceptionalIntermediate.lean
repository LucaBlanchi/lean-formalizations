module

public import Matrices.ExceptionalPrimitiveBound
public import Mathlib.RingTheory.Polynomial.IsIntegral

@[expose] public section

namespace Matrices
open Polynomial Finset Module NumberField MulAction IntermediateField
attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]

theorem exceptional_pretransitive :
    IsPretransitive (exceptionalAction K L).range (K →ₐ[ℚ] L) := by
  constructor
  intro σ τ
  let : Algebra K L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun a => (σ.commutes a).symm
  let g := τ.liftNormal L
  let e := AlgEquiv.ofBijective g g.bijective
  refine ⟨⟨exceptionalAction K L e,e,rfl⟩,?_⟩
  ext x
  exact τ.liftNormal_commutes L x

theorem exceptional_intermediate [Nontrivial (K →ₐ[ℚ] L)]
    (hp : ¬IsPreprimitive (exceptionalAction K L).range (K →ₐ[ℚ] L)) :
    ∃ F : IntermediateField ℚ K, 2 ≤ finrank ℚ F ∧ 2 ≤ finrank F K := by
  classical
  let G := exceptionalAction K L
  have ht := exceptional_pretransitive (K := K) (L := L)
  let σ : K →ₐ[ℚ] L := Classical.arbitrary _
  have hn : stabilizer G.range σ ≠ ⊤ := by
    intro he
    obtain ⟨τ,hτ⟩ := exists_ne σ
    obtain ⟨g,hg⟩ := ht.exists_smul_eq σ τ
    exact hτ (hg.symm.trans (mem_stabilizer_iff.mp
      (show g ∈ stabilizer G.range σ by rw [he];trivial)))
  have hh : ¬ IsCoatom (stabilizer G.range σ) :=
    fun h => hp ((isCoatom_stabilizer_iff_preprimitive _ σ).mp h)
  obtain ⟨H,hs,hH⟩ := not_forall.mp (show ¬∀ H, stabilizer G.range σ < H → H = ⊤
    from fun h => hh ⟨hn,h⟩) |>.imp fun _ h => not_imp.mp h
  let i := G.rangeRestrict
  have hi : Function.Surjective i := MonoidHom.rangeRestrict_surjective _
  have he : (stabilizer G.range σ).comap i = σ.fieldRange.fixingSubgroup := by
    ext g
    rw [Subgroup.mem_comap,mem_stabilizer_iff,IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro h _ ⟨x,rfl⟩
      exact DFunLike.congr_fun h x
    · intro h
      ext x
      exact h (σ x) ⟨x,rfl⟩
  let W := fixedField (H.comap i)
  have hl := (Subgroup.comap_lt_comap_of_surjective hi).mpr hs
  rw [he] at hl
  have hw : W ≤ σ.fieldRange :=
    (fixedField_le hl.le).trans_eq (IsGalois.fixedField_fixingSubgroup σ.fieldRange)
  let F := W.comap σ
  have hm : F.map σ = W := map_comap_eq_self hw
  have hb : F ≠ ⊥ := by
    intro h
    rw [h,IntermediateField.map_bot] at hm
    have hu := congrArg fixingSubgroup hm
    unfold W at hu
    rw [fixingSubgroup_bot,fixingSubgroup_fixedField] at hu
    exact hH (Subgroup.comap_injective hi (by rw [Subgroup.comap_top];exact hu.symm))
  have htop : F ≠ ⊤ := by
    intro h
    rw [h] at hm
    have hf : (⊤ : IntermediateField ℚ K).map σ = σ.fieldRange := by
      ext y
      simp [IntermediateField.mem_map,AlgHom.mem_fieldRange]
    rw [hf] at hm
    have hu := congrArg fixingSubgroup hm
    unfold W at hu
    rw [fixingSubgroup_fixedField] at hu
    exact hl.ne hu
  have hl' : 0 < finrank ℚ F := finrank_pos
  have hr' : 0 < finrank F K := finrank_pos
  have hf : finrank ℚ F ≠ 1 := fun h => hb (IntermediateField.finrank_eq_one_iff.mp h)
  have hg : finrank F K ≠ 1 := fun h => htop (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
  exact ⟨F,by omega,by omega⟩

end Matrices

namespace Matrices
open Polynomial Finset Module NumberField IntermediateField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K]

theorem exceptional_extend {x : K} (hg : F⟮x⟯ = ⊤)
    (σ : F →ₐ[ℚ] ℂ) {z : ℂ} (hz : z ∈ ((minpoly F x).map σ.toRingHom).roots) :
    ∃ φ : K →ₐ[ℚ] ℂ, φ x = z ∧ ∀ b : F, φ (algebraMap F K b) = σ b := by
  let : Algebra F ℂ := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq fun a => (σ.commutes a).symm
  let pb := PowerBasis.ofAdjoinSimpleEqTop (.of_finite F x) hg
  have hgen : pb.gen = x := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hv : aeval z (minpoly F pb.gen) = 0 := by
    rw [hgen,aeval_def,←eval_map]
    exact isRoot_of_mem_roots hz
  let φ := pb.lift z hv
  refine ⟨φ.restrictScalars ℚ,?_,fun b => φ.commutes b⟩
  change φ x = z
  exact (congrArg φ hgen.symm).trans (pb.lift_gen z hv)

theorem exceptional_relative_inj {x : K} (hg : ℚ⟮x⟯ = ⊤) :
    Function.Injective (fun σ : F →ₐ[ℚ] ℂ => (minpoly F x).map σ.toRingHom) := by
  have hg' : F⟮x⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top _ hg
  intro σ τ he; dsimp only at he
  have hi := IsIntegral.of_finite F x
  have hn := (minpoly.monic hi).map σ.toRingHom
  have hd : ((minpoly F x).map σ.toRingHom).natDegree ≠ 0 := by
    rw [(minpoly.monic hi).natDegree_map];exact (minpoly.natDegree_pos hi).ne'
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ (degree_ne_of_natDegree_ne hd)
  have hv := (mem_roots hn.ne_zero).mpr hz
  obtain ⟨φ,hφ,hφ'⟩ := exceptional_extend hg' σ hv
  obtain ⟨ψ,hψ,hψ'⟩ := exceptional_extend hg' τ (he ▸ hv)
  have heq : φ = ψ := (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
    (fun _ => IsAlgClosed.splits _) x).mp hg (hφ.trans hψ.symm)
  ext b
  rw [← hφ',← hψ',heq]

theorem exceptional_relative_coeff {x : K} (hg : F⟮x⟯ = ⊤)
    {R : ℝ} (hr : 0 ≤ R) (hx : house x ≤ R) (hi : IsIntegral ℤ x) (j : ℕ) :
    IsIntegral ℤ ((minpoly F x).coeff j) ∧
    house ((minpoly F x).coeff j) ≤ 2^(finrank F K) * R^(finrank F K - j) := by
  have hm := minpoly.monic (.of_finite F x)
  have hd := (Field.primitive_element_iff_minpoly_natDegree_eq F x).mp hg
  constructor
  · exact Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hi) hm
      (minpoly.dvd_map_of_isScalarTower ℤ F x) j
  apply exceptional_house_iff.mpr
  intro σ
  let τ : F →ₐ[ℚ] ℂ := σ.toRatAlgHom
  have hh (z : ℂ) (hz : z ∈ ((minpoly F x).map σ).roots) : ‖z‖ ≤ R := by
    obtain ⟨φ,hφ,_⟩ := exceptional_extend hg τ hz
    rw [← hφ]
    exact (norm_embedding_le_house x φ.toRingHom).trans hx
  have hv := coeff_le_of_roots_le j hm (IsAlgClosed.splits _) hh
  rw [coeff_map,hd,mul_comm] at hv
  refine hv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.choose_le_two_pow _ _

end Matrices

namespace Matrices
open Polynomial Finset Module NumberField IntermediateField

theorem exceptional_grid {I : Type*} [Fintype I] {m : ℕ} (u : I → ℂ[X])
    (hi : Function.Injective u) (hd : ∀ i, (u i).natDegree ≤ m) :
    ∃ c : ℕ, c ≤ (Fintype.card I)^2*m ∧ Function.Injective (fun i => (u i).eval (c:ℂ)) := by
  classical
  let V := (univ : Finset (I × I)).filter (fun a => a.1 ≠ a.2)
  let v (a : I × I) := u a.1 - u a.2
  let p := ∏ a ∈ V, v a
  have hn : p ≠ 0 := prod_ne_zero_iff.mpr (fun a ha =>
    sub_ne_zero.mpr (hi.ne (mem_filter.mp ha).2))
  have hl : p.natDegree ≤ (Fintype.card I)^2*m := calc
    _ ≤ ∑ a ∈ V, (v a).natDegree := natDegree_prod_le V v
    _ ≤ ∑ _ ∈ V,m := sum_le_sum (fun a _ => (natDegree_sub_le _ _).trans (max_le (hd a.1) (hd a.2)))
    _ ≤ _ := by
      have hh : V.card ≤ (Fintype.card I)^2 :=
        (card_filter_le _ _).trans_eq (by simp [pow_two])
      simpa using Nat.mul_le_mul_right m hh
  have h : ∃ c : ℕ, c ≤ (Fintype.card I)^2*m ∧ p.eval (c:ℂ) ≠ 0 := by
    by_contra! h
    let N := (Fintype.card I)^2*m
    have hh : (range (N+1)).image (Nat.cast : ℕ → ℂ) ⊆ p.roots.toFinset := by
      intro z hz
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (h c (Nat.lt_succ_iff.mp (mem_range.mp hc))))
    have he := (card_le_card hh).trans ((Multiset.toFinset_card_le _).trans (card_roots' p))
    rw [card_image_of_injective _ Nat.cast_injective,card_range] at he
    exact (Nat.not_succ_le_self N) (he.trans hl)
  obtain ⟨c,hc,hv⟩ := h
  refine ⟨c,hc,?_⟩
  intro i j hij
  by_contra hne
  unfold p at hv
  rw [eval_prod] at hv
  exact (prod_ne_zero_iff.mp hv (i,j) (mem_filter.mpr ⟨mem_univ _,hne⟩))
    (by unfold v;rw [eval_sub]; exact sub_eq_zero.mpr hij)

theorem exceptional_grid_generator {F : Type*} [Field F] [NumberField F]
    (p : F[X]) (hi : Function.Injective (fun σ : F →ₐ[ℚ] ℂ => p.map σ.toRingHom)) :
    ∃ c : ℕ, c ≤ (finrank ℚ F)^2 * p.natDegree ∧ ℚ⟮p.eval (c:F)⟯ = ⊤ := by
  classical
  obtain ⟨c,hc,hg⟩ := exceptional_grid _ hi (fun _ => natDegree_map_le)
  refine ⟨c,by rwa [AlgHom.card ℚ F ℂ] at hc,?_⟩
  apply (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) _).mpr
  intro σ τ he
  apply hg
  have hh (φ : F →ₐ[ℚ] ℂ) : (p.map φ.toRingHom).eval (c:ℂ) = φ (p.eval (c:F)) := by
    have hh := eval_map_apply (p := p) φ.toRingHom (c:F); rw [map_natCast] at hh; exact hh
  exact (hh σ).trans (he.trans (hh τ).symm)

end Matrices

namespace Matrices
open Polynomial Finset Module NumberField IntermediateField

noncomputable def exceptionalThetaConstant (d m : ℕ) : ℝ :=
  (m+1 : ℝ)*2^m*(1+(d:ℝ)^2*m)^m

theorem exceptional_theta_bound {F : Type*} [Field F] [NumberField F]
    {p : F[X]} {d m c : ℕ} (hd : p.natDegree = m) (hc : c ≤ d^2*m)
    {R : ℝ} (hr : 1 ≤ R)
    (hi : ∀ j, IsIntegral ℤ (p.coeff j) ∧ house (p.coeff j) ≤ 2^m*R^(m-j)) :
    IsIntegral ℤ (p.eval (c:F)) ∧ house (p.eval (c:F)) ≤ exceptionalThetaConstant d m * R^m := by
  have hr0 : 0 < R := by linarith
  rw [eval_eq_sum_range,hd]
  refine ⟨IsIntegral.sum _ (fun j _ => (hi j).1.mul ((isIntegral_natCast _).pow _)),?_⟩
  apply exceptional_house_iff.mpr
  intro σ
  rw [map_sum]
  let D := 1+(d:ℝ)^2*m
  have hd1 : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hc' : (c:ℝ) ≤ D := by
    have hh : (c:ℝ) ≤ (d:ℝ)^2*m := by exact_mod_cast hc
    unfold D;linarith
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (m+1), (2:ℝ)^m*R^m*D^m := by
      refine sum_le_sum (fun j hj => ?_)
      rw [map_mul,map_pow,map_natCast,norm_mul,norm_pow,Complex.norm_natCast]
      exact mul_le_mul ((norm_embedding_le_house _ _).trans ((hi j).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.sub_le _ _)) (by positivity))))
        ((pow_le_pow_left₀ (by positivity) hc' _).trans
          (pow_le_pow_right₀ hd1 (Nat.lt_succ_iff.mp (mem_range.mp hj)))) (by positivity) (by positivity)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      unfold exceptionalThetaConstant D
      ring

end Matrices
