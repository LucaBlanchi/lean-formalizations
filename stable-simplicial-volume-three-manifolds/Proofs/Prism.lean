module

public import Proofs.Rays

@[expose] public section

namespace JSJLocal

noncomputable section

open Metric Topology Filter Finset Convexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {I J : Type*} [Fintype I] [Fintype J]

theorem combine_vertex (hk : Convex ℝ K) (f : I → Ray K) (i : I) :
    combine hk f (.single i) = f i := by
  classical
  apply vec_injective
  rw [vec_combine]
  simp [StdSimplex.single,Finsupp.single_apply]

theorem combine_linear (hk : Convex ℝ K) (f g : I → Ray K)
    (L : (ℝ × E) →ₗ[ℝ] (ℝ × E)) (h : ∀ i, L (vec (f i)) = vec (g i))
    (w : StdSimplex ℝ I) :
    L (vec (combine hk f w)) = vec (combine hk g w) := by
  rw [vec_combine,vec_combine,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,h]

def project (hk : Convex ℝ K) (f : StdSimplex ℝ I → Ray K) (x : StdSimplex ℝ I) :=
  combine hk (fun i => f (.single i)) x

def prism (hk : Convex ℝ K) (f : StdSimplex ℝ I → Ray K) (t : unitInterval) (x : StdSimplex ℝ I) :=
  combine hk (fun i : Fin 2 => if i = 0 then f x else project hk f x)
    (StdSimplex.equivIcc.symm t)

theorem prism_face (hk : Convex ℝ K) (f : StdSimplex ℝ J → Ray K)
    (φ : I → J) (t : unitInterval) (x : StdSimplex ℝ I) :
    prism hk f t (x.map φ) = prism hk (f ∘ StdSimplex.map φ) t x := by
  simp only [prism, project,combine_face, Function.comp_apply,StdSimplex.map_single]
  rfl

theorem prism_linear (hk : Convex ℝ K) (f g : StdSimplex ℝ I → Ray K)
    (L : (ℝ × E) →ₗ[ℝ] (ℝ × E)) (h : ∀ x, L (vec (f x)) = vec (g x))
    (t : unitInterval) (x : StdSimplex ℝ I) :
    L (vec (prism hk f t x)) = vec (prism hk g t x) := by
  apply combine_linear
  intro i
  split
  · exact h x
  · exact combine_linear hk _ _ L (fun i => h (.single i)) x

theorem prism_interval :
    Continuous (fun t : unitInterval => (StdSimplex.equivIcc.symm t : StdSimplex ℝ (Fin 2))) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff.mpr
  apply continuous_pi
  intro i
  fin_cases i
  · simp [StdSimplex.equivIcc]
    exact continuous_const.sub continuous_subtype_val
  · simp [StdSimplex.equivIcc]
    exact continuous_subtype_val

theorem prism_continuous (hk : Convex ℝ K) (hK : K ⊆ closedBall (0:E) 1)
    {f : StdSimplex ℝ I → Ray K} (hf : Continuous f) :
    Continuous (fun u : unitInterval × StdSimplex ℝ I => prism hk f u.1 u.2) := by
  let g := fun i : Fin 2 => fun u : unitInterval × StdSimplex ℝ I =>
    if i = 0 then f u.2 else project hk f u.2
  apply combine_continuous hk hK (f := g) _ (prism_interval.comp continuous_fst)
  intro i
  by_cases hi : i = 0
  · simp only [g,hi,ite_true]
    exact hf.comp continuous_snd
  · simp only [g,hi,ite_false,project]
    exact combine_continuous hk hK (f := fun i _ => f (.single i))
      (fun i => continuous_const) continuous_snd

theorem prism_ends (hk : Convex ℝ K) (f : StdSimplex ℝ I → Ray K) (x : StdSimplex ℝ I) :
    prism hk f 0 x = f x ∧ prism hk f 1 x = project hk f x ∧
    (project hk f x).1.val ∈ convexHull ℝ (Set.range fun i => (f (.single i)).1.val) := by
  refine ⟨?_,?_, combine_hull _ (fun i => f (.single i)) x⟩ <;>
    simp [prism, StdSimplex.equivIcc_symm_zero, StdSimplex.equivIcc_symm_one, combine_vertex]

end
end JSJLocal
