module

public import Matrices.AdelicAdditiveColumns
public import Matrices.AdelicAdditiveTest

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem additiveColumns_stab {R : Type*} [CommRing R]
    (f : (Fin (n+1) → R) → ℝ≥0∞) (s : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (u : Fin n → R) (Y : Matrix (Fin n) (Fin n) R) :
    additiveColumns f (fun i j => (s * additiveStabMat u Y) i j) =
      f (fun i => s i 0) * additiveColumns (fun x => f (s *ᵥ x)) (Fin.cons u (fun i j => Y i j)) := by
  unfold additiveColumns
  rw [Fin.prod_univ_succ]
  congr 1
  · congr 1
    funext i
    simp [Matrix.mul_apply,Fin.sum_univ_succ]
  · apply Finset.prod_congr rfl
    intro j _
    congr 1
    funext i
    simp [Matrix.mul_apply,mulVec,dotProduct,Fin.sum_univ_succ]

theorem additive_columns_inner (s : AdelicGL K (n+1))
    (hs : (adelicGLProduct K (n+1) s).2 ∈ IntegralFiniteGL K (n+1))
    (hdet : s.val.det = 1) {f : (Fin (n+1) → InfiniteAdeleRing K) → ℝ≥0∞}
    (hf : Measurable f) (Y : AdelicGL K n) :
    (adelicImageVolume Y)⁻¹ *
    (∫⁻ u, additiveTest (additiveColumns f) (s * additiveStabilizer u Y) ∂adelicVectorHaar K n) =
    (adelicSqrtDiscr K)⁻¹ ^ n * f (fun i => (s.val i 0).1) *
      additiveTest (fun y => ∫⁻ u,
        additiveColumns (fun x => f ((adelicGLProduct K (n+1) s).1.val *ᵥ x)) (Fin.cons u y)
          ∂additiveArchVector K n) Y := by
  by_cases hy : (adelicGLProduct K n Y).2 ∈ IntegralFiniteGL K n
  · let G (x : Fin (n+1) → InfiniteAdeleRing K) := f ((adelicGLProduct K (n+1) s).1.val *ᵥ x)
    have hG : Measurable G := hf.comp (continuous_const.matrix_mulVec continuous_id).measurable
    let y := fun i j => (adelicGLProduct K n Y).1.val i j
    let F (u : Fin n → InfiniteAdeleRing K) :=
      adelicImageVolume Y ^ (n+1) * (f (fun i => (s.val i 0).1) * additiveColumns G (Fin.cons u y))
    have hu : Measurable (fun u => additiveColumns G (Fin.cons u y)) := by
      apply (additiveColumns_measurable hG).comp
      apply Measurable.of_eval
      intro i
      cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
      · exact measurable_id
      · exact measurable_const
    have hF : Measurable F := measurable_const.mul (measurable_const.mul hu)
    have he (u : AdelicVector K n) :
        additiveTest (additiveColumns f) (s * additiveStabilizer u Y) =
        if (fun i => (u i).2) ∈ additiveFiniteUnit K n then F (fun i => (u i).1) else 0 := by
      rw [additiveTest,additiveStabilizer_integral_iff _ hs,and_iff_left hy,
        additiveStabilizer_module _ hdet,map_mul,Prod.fst_mul,additiveStabilizer_arch,
        Units.val_mul]
      simp only [F,G,y,additiveFiniteUnit,Set.mem_ofPred_eq]
      congr 1
      exact congrArg (_ * ·) (additiveColumns_stab f _ _ _)
    simp_rw [he]
    rw [additive_vector_split (additiveFiniteUnit_measurable K n) hF,additiveFiniteUnit_mass,mul_one,
      additiveTest,ite_eq_left hy]
    unfold F
    erw [lintegral_const_mul _ ((measurable_const (a:=f (fun i => (s.val i 0).1))).mul hu),lintegral_const_mul _ hu,pow_succ]
    have hc := ENNReal.inv_mul_cancel (adelicImageVolume_ne_zero Y) (adelicImageVolume_ne_top Y)
    conv_rhs => rw [← one_mul (_ * _),← hc]
    unfold G y
    ac_rfl
  · simp only [additiveTest,additiveStabilizer_integral_iff _ hs,hy,and_false,ite_false]
    simp

end
end Matrices
