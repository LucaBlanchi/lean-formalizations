module

public import Matrices.PrescribedDiscr
public import Mathlib.RingTheory.Discriminant
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace Matrices.Prescribed
open Polynomial NumberField
noncomputable section

variable {E : Type} [Field E] [NumberField E] (b : PowerBasis ℚ E)

theorem power_resultant (q : ℚ[X]) :
    (minpoly ℚ b.gen).resultant q = Algebra.norm ℚ (aeval b.gen q) := by
  classical
  let p := minpoly ℚ b.gen
  have hp := minpoly.monic b.isIntegral_gen
  have hn : (p.aroots ℂ).Nodup :=
    nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable ℚ b.gen))
  have hr (σ : E →ₐ[ℚ] ℂ) : σ b.gen ∈ p.aroots ℂ := by
    rw [mem_roots (hp.map (algebraMap ℚ ℂ)).ne_zero,IsRoot.def,eval_map_algebraMap,aeval_algHom_apply]
    simp
  apply (algebraMap ℚ ℂ).injective
  rw [← resultant_map_map,← natDegree_map (f := algebraMap ℚ ℂ) (p := minpoly ℚ b.gen),
    resultant_eq_prod_eval _ _ _ (by rw [natDegree_map]) (IsAlgClosed.splits _),
    (hp.map _).leadingCoeff,one_pow,one_mul,Algebra.norm_eq_prod_embeddings,
    ← Finset.prod_mk _ hn]
  symm
  refine Finset.prod_bij (fun σ _ => σ b.gen) (fun σ _ => hr σ) ?_ ?_ ?_
  · intro σ _ τ _ h
    exact b.algHom_ext h
  · intro z hz
    have hh : aeval z p = 0 := by
      change z ∈ p.aroots ℂ at hz
      rw [mem_roots (hp.map (algebraMap ℚ ℂ)).ne_zero,IsRoot.def,eval_map_algebraMap] at hz
      exact hz
    exact ⟨b.lift z hh,Finset.mem_univ _,b.lift_gen _ _⟩
  intro σ _
  rw [← aeval_algHom_apply,eval_map_algebraMap]

theorem power_abs_discr :
    |((minpoly ℚ b.gen).map (algebraMap ℚ ℝ)).discr| =
      |(Algebra.discr ℚ b.basis : ℝ)| := by
  have hp : 0 < (minpoly ℚ b.gen).natDegree := by
    rw [b.natDegree_minpoly,← b.finrank]
    exact Module.finrank_pos
  rw [← abs_resultant_deriv ((minpoly.monic b.isIntegral_gen).map _) (by rwa [natDegree_map]),
    derivative_map,natDegree_map,natDegree_map,resultant_map_map,power_resultant,
    Algebra.discr_powerBasis_eq_norm]
  simp [abs_mul,abs_pow]

end
end Matrices.Prescribed
