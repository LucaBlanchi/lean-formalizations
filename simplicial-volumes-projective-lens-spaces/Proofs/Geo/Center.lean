module

public import Proofs.Geo.Cone

/-! Straight-line contraction to the barycenter of a standard simplex. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

def center (m : ℕ) : Body (m+1) :=
  make (fun _ => 1 / ((m:ℝ)+1)) (fun _ => by positivity) (by
    simp [show (m:ℝ)+1 ≠ 0 by positivity])

@[simp] lemma center_val (m : ℕ) (i : Fin (m+1)) :
    (center m).weights i = 1 / ((m:ℝ)+1) := by simp [center]

def segmentToCenter (t : I) (x : Body (m+1)) : Body (m+1) :=
  make (fun i => t.val*(center m).weights i + (1-t.val)*x.weights i)
    (fun i => add_nonneg (mul_nonneg t.property.1 (by exact (center m).nonneg i))
      (mul_nonneg (sub_nonneg.mpr t.property.2) (by simp)))
    (by rw [sum_add_distrib,←mul_sum,←mul_sum,StdSimplex.total_of_fintype,
          StdSimplex.total_of_fintype];ring)

def shrink (m : ℕ) : Contraction (Set.univ : Set (Body (m+1))) where
  center := center m
  mem := trivial
  f := Function.uncurry segmentToCenter
  cont := by
    apply Continuous.continuousOn
    apply make_cont
    intro i
    simp only [Function.uncurry,segmentToCenter,make_val]
    fun_prop
  into := by intros;trivial
  start x _ := by ext i;simp [Function.uncurry,segmentToCenter]
  stop x _ := by ext i;simp [Function.uncurry,segmentToCenter]

lemma eval_shrink (v : Vec (m+1)) (t : I) (x : Body (m+1)) :
    eval v ((shrink m).f (t,x)) = t.val*eval v (center m)+(1-t.val)*eval v x := by
  change eval v (segmentToCenter t x) = _
  simp only [eval,segmentToCenter,make_val,add_mul,mul_assoc,sum_add_distrib,mul_sum]

def coneCenter (c : Sc A (Body (m+1)) n) := (shrink m).cone c

lemma coneCenter_cell (x : Sing (Body (m+1)) n) :
    coneCenter (A:=A) (cell x) = cell ((shrink m).raise x (fun _ => trivial)) :=
  (shrink m).cone_cell _ _

lemma bd_center (c : Sc A (Body (m+1)) (n+1)) (h : bd c = 0) : bd (coneCenter c) = c := by
  rw [coneCenter,(shrink m).bd_cone (inside_univ c),h,map_zero,sub_zero]

lemma bd_center_zero (c : Sc A (Body (m+1)) 0) : bd (coneCenter c) = c :=
  (shrink m).bd_cone_zero (inside_univ c)

end CyclicBar.Geo
