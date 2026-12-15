module

public import Matrices.PrescribedArch
public import Matrices.PrescribedMixed

@[expose] public section

namespace Matrices.Prescribed
open Polynomial NumberField Module
open scoped TensorProduct ComplexConjugate
noncomputable section

variable {E : Type} [Field E] [NumberField E] (b : PowerBasis ℚ E)

def powerReal : PowerBasis ℝ (ℝ ⊗[ℚ] E) where
  gen := 1 ⊗ₜ[ℚ] b.gen
  dim := b.dim
  basis := b.basis.baseChange ℝ
  basis_eq_pow i := by
    rw [Basis.baseChange_apply,b.basis_eq_pow,Algebra.TensorProduct.tmul_pow,one_pow]

def powerMixed : PowerBasis ℝ (mixedEmbedding.mixedSpace E) :=
  (powerReal b).map (archEquiv E)

@[simp] theorem powerMixed_gen : (powerMixed b).gen = mixedEmbedding E b.gen := by
  change archEquiv E (1 ⊗ₜ[ℚ] b.gen) = _
  rw [archEquiv_tmul,one_smul]

theorem powerMixed_minpoly :
    minpoly ℝ (powerMixed b).gen = (minpoly ℚ b.gen).map (algebraMap ℚ ℝ) := by
  apply eq_of_dvd_of_natDegree_le_of_leadingCoeff
  · apply minpoly.dvd
    rw [aeval_map_algebraMap,powerMixed_gen]
    change aeval ((mixedEmbedding E).toRatAlgHom b.gen) _ = _
    rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  · rw [natDegree_map,b.natDegree_minpoly,(powerMixed b).natDegree_minpoly]
    exact le_rfl
  rw [(minpoly.monic (powerMixed b).isIntegral_gen).leadingCoeff,
    ((minpoly.monic b.isIntegral_gen).map _).leadingCoeff]

def realEval (i : RealPlaces E) : mixedEmbedding.mixedSpace E →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ => ℝ) i).comp (AlgHom.fst ℝ _ _)

def complexEval (i : ComplexPlaces E) : mixedEmbedding.mixedSpace E →ₐ[ℝ] ℂ :=
  (Pi.evalAlgHom ℝ (fun _ => ℂ) i).comp (AlgHom.snd ℝ _ _)

theorem powerMixed_nonreal (j : ComplexPlaces E) : ((powerMixed b).gen.2 j).im ≠ 0 := by
  intro h
  have he : complexEval j = Complex.conjAe.toAlgHom.comp (complexEval j) := by
    apply (powerMixed b).algHom_ext
    change (powerMixed b).gen.2 j = conj ((powerMixed b).gen.2 j)
    apply Complex.ext <;> simp only [Complex.conj_re,Complex.conj_im,h,neg_zero]
  have hi := DFunLike.congr_fun he (0,fun _ => Complex.I)
  change Complex.I = conj Complex.I at hi
  have hm := congrArg Complex.im hi
  norm_num at hm

theorem mixed_ann (x : mixedEmbedding.mixedSpace E) :
    aeval x (mixedPol x.1 x.2) = 0 := by
  unfold mixedPol
  apply Prod.ext
  · funext i
    change realEval i (aeval x _) = 0
    rw [← aeval_algHom_apply,map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i))
    change aeval (realEval i x) (X-C (x.1 i)) = 0
    simp [realEval]
  funext j
  change complexEval j (aeval x _) = 0
  rw [← aeval_algHom_apply,map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr j))
  change aeval (x.2 j) (quadratic (x.2 j).re (-(x.2 j).im)) = 0
  simp only [quadratic,map_add,map_pow,map_sub,aeval_X,aeval_C,Complex.coe_algebraMap]
  apply Complex.ext <;> simp [sq]


theorem powerMixed_polynomial :
    mixedPol (powerMixed b).gen.1 (powerMixed b).gen.2 =
      (minpoly ℚ b.gen).map (algebraMap ℚ ℝ) := by
  let f : RealPlaces E ⊕ ComplexPlaces E → ℝ[X] :=
    Sum.elim (fun i => X-C ((powerMixed b).gen.1 i))
      (fun j => quadratic ((powerMixed b).gen.2 j).re (-((powerMixed b).gen.2 j).im))
  have hm : ∀ i ∈ Finset.univ, (f i).Monic := by
    rintro (i|i) _
    · exact monic_X_sub_C _
    exact quadratic_monic _ _
  rw [← powerMixed_minpoly]
  symm
  apply eq_of_dvd_of_natDegree_le_of_leadingCoeff (minpoly.dvd ℝ _ (mixed_ann _))
  · change (∏ i,f i).natDegree ≤ _
    rw [natDegree_prod_of_monic _ _ hm,Fintype.sum_sum_type,(powerMixed b).natDegree_minpoly]
    have hd (α β) : (quadratic α β).natDegree = 2 := natDegree_eq_of_degree_eq_some
      (quadratic_degree α β)
    change _ ≤ b.dim
    rw [← b.finrank,← InfinitePlace.card_add_two_mul_card_eq_rank]
    simp [f,hd,RealPlaces,ComplexPlaces,InfinitePlace.nrRealPlaces,InfinitePlace.nrComplexPlaces,mul_comm]
    exact le_of_eq (by congr 3 <;> apply Subsingleton.elim)
  exact (minpoly.monic (powerMixed b).isIntegral_gen).leadingCoeff.trans
    (monic_prod_of_monic _ _ hm).leadingCoeff.symm
end
end Matrices.Prescribed
