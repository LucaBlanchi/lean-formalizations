module

public import Matrices.PrescribedArchIntegral
public import Matrices.PrescribedIntertwiner

@[expose] public section
namespace Matrices.Prescribed
open NumberField Matrix Module
noncomputable section

variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] {a : ℕ}

def principalArch (g : GL (Fin a) E) : ArchAdelicGL E a :=
  (adelicGLProduct E a (principalGLMap (𝓞 E) E a g)).1

theorem principal_real (g : GL (Fin a) E) (w : RealPlaces E) (i j : Fin a) :
    ((archGLSplit E a (principalArch g)).1 w).val i j = (mixedEmbedding E (g.val i j)).1 w := by
  rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  rfl

theorem principal_complex (g : GL (Fin a) E) (w : ComplexPlaces E) (i j : Fin a) :
    ((archGLSplit E a (principalArch g)).2 w).val i j = (mixedEmbedding E (g.val i j)).2 w := by
  rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  rfl

theorem mixedAct_principal (g : GL (Fin a) E) (x : Fin a → E) :
    mixedAct (archGLSplit E a (principalArch g))
      (coordPlaces E a (fun i => mixedEmbedding E (x i))) =
      coordPlaces E a (fun i => mixedEmbedding E ((g.val *ᵥ x) i)) := by
  apply Prod.ext
  · funext w i
    change ∑ j, ((archGLSplit E a (principalArch g)).1 w).val i j *
      (mixedEmbedding E (x j)).1 w = (mixedEmbedding E (∑ j,g.val i j * x j)).1 w
    simp only [principal_real,map_sum,map_mul,Prod.fst_sum,Finset.sum_apply,Prod.fst_mul,Pi.mul_apply]
  funext w i
  change ∑ j, ((archGLSplit E a (principalArch g)).2 w).val i j *
    (mixedEmbedding E (x j)).2 w = (mixedEmbedding E (∑ j,g.val i j * x j)).2 w
  simp only [principal_complex,map_sum,map_mul,Prod.snd_sum,Finset.sum_apply,Prod.snd_mul,Pi.mul_apply]

theorem archAction_principal (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E)) (g : GL (Fin a) E) :
    (archAction u (principalArch g)).val =
      (restrictEntries u u g.val).map (algebraMap ℚ ℝ) := by
  let M := restrictEntries u u g.val
  have he (x : ι → ℚ) : placeMatrix u (archGLSplit E a (principalArch g)) *ᵥ
      (fun i => (x i : ℝ)) = fun i => ((M *ᵥ x) i : ℝ) := by
    apply (extendedCoordinates u).injective
    rw [placeMatrix_apply,extendedCoordinates_rat,extendedCoordinates_rat,mixedAct_principal]
    unfold M
    rw [restrictEntries_mulVec]
  ext i j
  have hh := congrFun (he (Pi.single j 1)) i
  have hx : (fun k : ι => (((Pi.single j (1 : ℚ) : ι → ℚ) k) : ℝ)) = Pi.single j (1 : ℝ) := by
    funext k
    by_cases h : k = j <;> simp [h]
  rw [hx,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hh
  exact hh

end
end Matrices.Prescribed
