module

public import Matrices.AdelicAdditiveIntegral
public import Matrices.AdelicAdditiveFibre

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem finiteIntegral_primitive (g : FiniteAdelicGL K n) (hg : g ∈ IntegralFiniteGL K n)
    (j : Fin n) : localPrimitive (fun i => g.val i j) := by
  obtain ⟨A,hA⟩ := hg.1
  obtain ⟨B,hB⟩ := hg.2
  have he : B*A = 1 := by
    apply (integralMatrixMap_openEmbedding K n).injective
    rw [map_mul,map_one,show integralMatrixMap K n B = g.inv from hB,
      show integralMatrixMap K n A = g.val from hA,g.inv_val]
  refine ⟨fun i => A i j,fun i => congrArg (fun M => M i j) hA,?_⟩
  intro v
  have hu : IsUnit (∑ i, (B j i v) * (A i j v)) := by
    let f : IntegralAdeles K →+* v.adicCompletionIntegers K :=
      ⟨⟨⟨fun x => x v,rfl⟩,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩
    have hh := congrArg (fun M => f (M j j)) he
    simp only [Matrix.mul_apply,Matrix.one_apply,ite_true,map_one,map_sum,map_mul] at hh
    exact hh.symm ▸ isUnit_one
  obtain ⟨i,_,hi⟩ := IsLocalRing.exists_of_isUnit_sum hu
  exact ⟨i,isUnit_of_mul_isUnit_right hi⟩

theorem additiveStabilizer_first (s : AdelicGL K (n+1)) (u : AdelicVector K n)
    (Y : AdelicGL K n) (i : Fin (n+1)) :
    (s * additiveStabilizer u Y).val i 0 = s.val i 0 := by
  change (s.val * additiveStabMat u Y.val) i 0 = _
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp

theorem additiveFibre_nonprimitive (μ : Measure (AdelicGL K n))
    (f : AdelicGL K (n+1) → ℝ≥0∞)
    (hf : ∀ g, (adelicGLProduct K (n+1) g).2 ∉ IntegralFiniteGL K (n+1) → f g = 0)
    (s : AdelicGL K (n+1)) (hx : ¬localPrimitive (fun i => (s.val i 0).2)) :
    additiveFibre μ f s = 0 := by
  have hh (u : AdelicVector K n) (Y : AdelicGL K n) : f (s * additiveStabilizer u Y) = 0 := by
    apply hf
    intro hg
    apply hx
    have hp := finiteIntegral_primitive _ hg 0
    change localPrimitive (fun i => ((s * additiveStabilizer u Y).val i 0).2) at hp
    simp_rw [additiveStabilizer_first] at hp
    exact hp
  simp [additiveFibre,hh]

end
end Matrices
