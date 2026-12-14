module

public import AiMath.QuantumMSSGram
public import AiMath.QuantumMSSVendor.PaperLib.Analysis.Matrix.SpectralPartition.MultiwayPartition

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix MatrixOrder

/-- The actual MSS theorem produces a set containing at least half the rows,
whose dual Gram principal compression has the sharp two-cell bound. -/
theorem mss_frame_large_subset
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (U : Matrix ι κ ℝ) (θ : ℝ) (hθ : 0≤θ)
    (hU : U.transpose*U=1) (hrow : ∀i,∑j,(U i j)^2≤θ) :
    ∃A : Finset ι, (Fintype.card ι:ℝ)/2≤A.card ∧
      ∀v:ι→ℝ,(∀i∉A,v i=0)→
        dotProduct v ((U*U.transpose)*ᵥv)≤
          (1/Real.sqrt 2+Real.sqrt θ)^2*dotProduct v v := by
  have hiso : Matrix.sumVecMulVec (fun i=>U i)=(1:Matrix κ κ ℝ) := by
    ext j k
    have ht:=congrArg (fun M:Matrix κ κ ℝ=>M j k) hU
    simpa [Matrix.sumVecMulVec_apply,Matrix.mul_apply,Matrix.transpose_apply] using ht
  have hnorm : ∀i,RCLike.re (star (U i) ⬝ᵥ U i)≤θ := by
    intro i
    simpa [dotProduct,pow_two] using hrow i
  obtain ⟨T,hd,hcover,hbound⟩:=Matrix.marcusSpielmanSrivastava_isotropic_partition
    (r:=2) (by norm_num) (fun i=>U i) hθ hiso hnorm
  have hdis : Disjoint (T 0) (T 1) := hd 0 1 (by decide)
  have hcov : T 0 ∪ T 1=Finset.univ := by
    ext i
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    obtain ⟨j,hj⟩:=hcover i
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  have hcards : (T 0).card+(T 1).card=Fintype.card ι := by
    rw [←Finset.card_union_of_disjoint hdis,hcov,Finset.card_univ]
  have hex : ∃j:Fin 2,(Fintype.card ι:ℝ)/2≤(T j).card := by
    have hc : ((T 0).card:ℝ)+((T 1).card:ℝ)=(Fintype.card ι:ℝ) := by exact_mod_cast hcards
    by_cases h0 : (Fintype.card ι:ℝ)/2≤(T 0).card
    · exact ⟨0,h0⟩
    · exact ⟨1,by linarith⟩
  obtain ⟨j,hj⟩:=hex
  refine ⟨T j,hj,fun v hv=>?_⟩
  apply selected_rows_dual_gram_bound U (T j) _ (sq_nonneg _) _ v hv
  intro y
  have hh:=(Matrix.le_iff.mp (hbound j)).dotProduct_mulVec_nonneg y
  simp only [star_trivial,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,
    Matrix.one_mulVec,dotProduct_smul,smul_eq_mul] at hh
  rw [Matrix.dotProduct_finsetSumVecMulVec_mulVec] at hh
  have hs : (∑k,(y k)^2)=dotProduct y y := by simp [dotProduct,pow_two]
  rw [hs]
  exact sub_nonneg.mp hh

#print axioms mss_frame_large_subset
end AiMath.Quantum
