module

public import Proofs.Barycentric
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

@[expose] public section

namespace JSJLocal

noncomputable section

open Metric Topology Filter Finset Convexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {I J α : Type*} [TopologicalSpace α] [Fintype I] [Fintype J]

abbrev Ray (K : Set E) := Cusp K × Set.Ioi (0 : ℝ)

def vec (x : Ray K) : ℝ × E := (x.2, x.2.val • x.1.val)

theorem vec_injective : Function.Injective (vec (K := K)) := by
  intro x y he
  have hh : x.2.val = y.2.val := congrArg Prod.fst he
  have he' : x.2.val • x.1.val = y.2.val • y.1.val := congrArg Prod.snd he
  rw [← hh] at he'
  exact Prod.ext (cusp_ext (smul_right_injective _ (ne_of_gt x.2.property) he')) (Subtype.ext hh)

def amt (f : I → Ray K) (w : StdSimplex ℝ I) (i : I) := w.weights i * (f i).2.val

omit [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem amt_nonneg (f : I → Ray K) (w : StdSimplex ℝ I) (i : I) : 0 ≤ amt f w i :=
  mul_nonneg (w.weights_nonneg i) (f i).2.property.le

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem total_pos (f : I → Ray K) (w : StdSimplex ℝ I) : 0 < ∑ i, amt f w i := by
  obtain ⟨i,hi,hu⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, w.weights i ≠ 0 by
    rw [w.total_of_fintype]; exact one_ne_zero)
  exact sum_pos' (fun i _ => amt_nonneg f w i)
    ⟨i,hi,mul_pos ((w.weights_nonneg i).lt_of_ne (Ne.symm hu)) (f i).2.property⟩

def combine (hk : Convex ℝ K) (f : I → Ray K) (w : StdSimplex ℝ I) : Ray K :=
  (⟨univ.centerMass (amt f w) (fun i => (f i).1.val),
     hk.centerMass_mem (fun i _ => amt_nonneg f w i) (total_pos f w) (fun i _ => (f i).1.mem)⟩,
   ⟨_,total_pos f w⟩)

theorem vec_combine (hk : Convex ℝ K) (f : I → Ray K) (w : StdSimplex ℝ I) :
    vec (combine hk f w) = ∑ i, w.weights i • vec (f i) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  · rw [Prod.snd_sum]
    change (∑ i, amt f w i) • univ.centerMass (amt f w) (fun i => (f i).1.val) = _
    rw [centerMass,smul_inv_smul₀ (total_pos f w).ne']
    exact sum_congr rfl fun i _ => mul_smul _ _ _

theorem combine_continuous (hk : Convex ℝ K) (hK : K ⊆ closedBall (0:E) 1)
    {f : I → α → Ray K} {w : α → StdSimplex ℝ I}
    (hf : ∀ i, Continuous (f i)) (hw : Continuous w) :
    Continuous (fun a => combine hk (fun i => f i a) (w a)) := by
  let d := fun i a => amt (fun j => f j a) (w a) i
  have hd (i) : Continuous (d i) :=
    ((StdSimplex.continuous_weights_apply ℝ i).comp hw).mul
      (continuous_subtype_val.comp (hf i).snd)
  apply Continuous.prodMk
  · apply continuous_iff_continuousAt.mpr
    intro u
    obtain ⟨i⟩ := (w u).nonempty
    have H := bary_at (f i u).1 hk hK (w := d) (f := fun i a => (f i a).1)
      (fun j a => amt_nonneg _ _ _) (fun j => (hd j).continuousAt)
      (fun j => (hf j).fst.continuousAt) univ (total_pos (fun i => f i u) (w u))
    apply H.congr
    refine Eventually.of_forall fun a => cusp_ext ?_
    have hp : 0 < ∑ i, d i a := total_pos (fun i => f i a) (w a)
    simp only [bary,dite_eq_left hp]
    rfl
  · exact Continuous.subtype_mk (continuous_finsetSum _ (fun i _ => hd i)) _

theorem combine_face (hk : Convex ℝ K) (f : J → Ray K) (w : StdSimplex ℝ I) (φ : I → J) :
    combine hk f (w.map φ) = combine hk (f ∘ φ) w := by
  apply vec_injective
  rw [vec_combine,vec_combine]
  let g := fun j (a : ℝ) => a • vec (f j)
  have he := Finsupp.sum_mapDomain_index (s := w.weights) (f := φ) (h := g)
    (fun j => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  rw [Finsupp.sum_fintype _ g (fun _ => zero_smul _ _),
      Finsupp.sum_fintype _ (fun a m => g (φ a) m) (fun _ => zero_smul _ _)] at he
  exact he

theorem combine_hull (hk : Convex ℝ K) (f : I → Ray K) (w : StdSimplex ℝ I) :
    (combine hk f w).1.val ∈ convexHull ℝ (Set.range fun i => (f i).1.val) :=
  centerMass_mem_convexHull univ (fun i _ => amt_nonneg f w i) (total_pos f w)
    (fun i _ => Set.mem_range_self i)

end
end JSJLocal
