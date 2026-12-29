module

public import Proofs.Prism

@[expose] public section

namespace JSJLocal

open Metric Topology Filter Finset Convexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {I : Type*} [Fintype I]

theorem combine_constant (hk : Convex ℝ K) (f : I → Ray K) (w : StdSimplex ℝ I)
    {z : E} (hz : ∀ i, (f i).1.val = z) : (combine hk f w).1.val = z := by
  have hc := combine_hull hk f w
  exact convexHull_min (s := Set.range fun i => (f i).1.val)
    (t := {z}) (Set.range_subset_iff.mpr hz) (convex_singleton _) hc

theorem prism_constant (hk : Convex ℝ K) (f : StdSimplex ℝ I → Ray K)
    {z : E} (hz : ∀ x, (f x).1.val = z) (t : unitInterval) (x : StdSimplex ℝ I) :
    (prism hk f t x).1.val = z := by
  apply combine_constant
  intro i
  split
  · exact hz x
  · exact combine_constant hk _ _ (fun j => hz (.single j))

theorem prism_project (hk : Convex ℝ K) (hK : K ⊆ closedBall (0:E) 1)
    (f : C(StdSimplex ℝ I, Ray K)) :
    ∃ g : C(StdSimplex ℝ I, Ray K), ∃ H : ContinuousMap.Homotopy f g,
      (∀ t x, H (t,x) = prism hk f t x) ∧
      (∀ x, (g x).1.val ∈ convexHull ℝ (Set.range fun i => (f (.single i)).1.val)) ∧
      ∀ t i, H (t, .single i) = f (.single i) := by
  let g : C(StdSimplex ℝ I, Ray K) :=
    ⟨project hk f, combine_continuous hk hK (f := fun i _ => f (.single i))
      (fun i => continuous_const) continuous_id⟩
  let H : ContinuousMap.Homotopy f g :=
    ⟨⟨fun u => prism hk f u.1 u.2, prism_continuous hk hK f.continuous⟩,
      fun x => (prism_ends hk f x).1,fun x => (prism_ends hk f x).2.1⟩
  refine ⟨g,H,fun _ _ => rfl,fun x => (prism_ends hk f x).2.2,?_⟩
  intro t i
  change prism hk f t (.single i) = f (.single i)
  apply vec_injective
  simp only [prism,project,combine_vertex,ite_self,vec_combine]
  rw [← sum_smul, StdSimplex.total_of_fintype, one_smul]

end JSJLocal
