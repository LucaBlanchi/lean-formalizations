module

public import Proofs.Geo.Width
public import Proofs.Geo.Homotopy

/-! The mesh of successive barycentric subdivisions tends to zero. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

lemma point_raise (y : Sing (Body (n+1)) (m+1)) (t : I) (z : Body (m+1)) :
    run ((shrink n).raise y (fun _ => trivial)) (join t z) =
      (shrink n).f (t,run y z) :=
  (shrink n).run_raise y _ t z

lemma affine_raise (y : Sing (Body (n+1)) (m+1)) (v : Vec (n+1)) (w : Vec (m+1))
    (e : ∀ t, eval v (run y t) = eval w t) (u : Body (m+2)) :
    eval v (run ((shrink n).raise y (fun _ => trivial)) u) =
      eval (Fin.cases (eval v (center n)) w) u := by
  obtain ⟨⟨t,z⟩,rfl⟩ := join_surj (m+1) u
  dsimp only [Function.uncurry]
  refine (congrArg (eval v) (point_raise y t z)).trans ?_
  rw [eval_shrink,e,eval_join]
  simp

lemma raise_narrows (i : Fin (m+2)) {x : Sing (Body (m+1)) (m+1)} (h : Narrows x (ratio m)) :
    Narrows ((shrink (m+1)).raise (post (facet (m+1) i) x) (fun _ => trivial)) (ratio (m+1)) := by
  intro v D hv
  obtain ⟨w,hw,ew⟩ := h (v ∘ omitAt (m+1) i) D (fun a b => hv _ _)
  have he (t : Body (m+1)) : eval v (run (post (facet (m+1) i) x) t) = eval w t := by
    rw [run_post,ContinuousMap.comp_apply,eval_face,ew]
  let a := eval v (center (m+1))
  let p : Vec (m+2) := Fin.cases a w
  have b (j : Fin (m+1)) :
      a - w j ≤ ratio (m+1)*D ∧ w j - a ≤ ratio (m+1)*D := by
    have e := hv.center_diff (run (post (facet (m+1) i) x) (StdSimplex.single j))
    rw [he,eval_single] at e
    exact e
  refine ⟨p,?_,?_⟩
  · intro j k
    cases j using Fin.cases <;> cases k using Fin.cases <;> simp only [p,Fin.cases_zero,Fin.cases_succ]
    · rw [sub_self]
      exact mul_nonneg (ratio_nonneg _) hv.nonneg
    · exact (b _).1
    · exact (b _).2
    exact hw.mono (mul_le_mul_of_nonneg_right (ratio_step _) hv.nonneg) _ _
  exact affine_raise _ _ _ he

lemma subModel_narrows (m : ℕ) : Carries (fun x => Narrows x (ratio m)) (subModel (A:=A) (m+1)) := by
  induction m with
  | zero =>
    have e : subModel (A:=A) 1 = cell (model 1) := by
      rw [subModel_step,bd_cell,Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul,sd_zero,
        coneCenter,(shrink _).cone_cell _ (fun _ => trivial)]
      congr 1
      ext t i
      have : i = 0 := by omega
      subst i
      simp
    rw [e]
    apply carries_cell
    intro v D hv
    refine ⟨v,fun i j => ?_,fun _ => rfl⟩
    rw [show i=j by omega,sub_self]
    exact mul_nonneg (ratio_nonneg _) hv.nonneg
  | succ m ih =>
    rw [subModel_step,bd_cell,map_sum,coneCenter,map_sum]
    refine Carries.sum fun i _ => ?_
    have q : run (face i (model (m+2))) = facet (m+1) i := rfl
    simp only [map_smul,sd_cell,q]
    apply Carries.smul
    have e : ∀ c : Sc A (Body (m+1)) (m+1), Carries (fun x => Narrows x (ratio m)) c →
        Carries (fun x => Narrows x (ratio (m+1)))
          ((shrink (m+1)).cone (push (facet (m+1) i) c)) := by
      intro c t
      refine t.map (f:=((shrink (m+1)).cone.comp (push (facet (m+1) i)))) fun x hx => ?_
      rw [LinearMap.comp_apply,push_cell,(shrink (m+1)).cone_cell (post (facet (m+1) i) x) (fun _ => trivial)]
      exact carries_cell (raise_narrows i hx)
    exact e _ ih

lemma iter_narrows (m k : ℕ) :
    Carries (fun x => Narrows x ((ratio m)^k)) (iterate (A:=A) k (cell (model (m+1)))) := by
  induction k with
  | zero => rw [iterate_zero,pow_zero];exact carries_cell (narrows_id _)
  | succ k ih =>
    rw [iterate_step,pow_succ']
    refine ih.map (f:=sd) fun x hx => ?_
    rw [sd_cell]
    refine (subModel_narrows (A:=A) m).map (f:=push (run x)) fun y hy => ?_
    rw [push_cell]
    exact carries_cell (hx.compose hy)

def weights (x : Body (m+1)) : Vec (m+1) := x.weights

lemma mesh (k : ℕ) (x : Sing (Body (m+1)) (m+1)) (h : x ∈ (iterate (A:=A) k (cell (model (m+1)))).support)
    (t u : Body (m+1)) : dist (weights (run x t)) (weights (run x u)) ≤ (ratio m)^k := by
  rw [dist_pi_le_iff (pow_nonneg (ratio_nonneg m) k)]
  intro i
  have a : Osc (coord i) 1 := by intro j l;unfold coord;split_ifs <;> norm_num
  obtain ⟨v,hv,he⟩ := iter_narrows (A:=A) m k x h _ 1 a
  rw [mul_one] at hv
  rw [Real.dist_eq]
  change |(run x t).weights i - (run x u).weights i| ≤ _
  rw [←eval_coord,←eval_coord,he,he,abs_sub_le_iff]
  exact ⟨hv.eval_diff t u,hv.eval_diff u t⟩

end CyclicBar.Geo
