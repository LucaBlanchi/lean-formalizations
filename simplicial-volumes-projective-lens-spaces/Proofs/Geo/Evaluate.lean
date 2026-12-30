module

public import Proofs.Geo.Body

/-! Affine scalar functions on the simplex and restrictions to faces. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

abbrev Vec (m : ℕ) := Fin m → ℝ

def eval (v : Vec m) (x : Body m) := ∑ i, x.weights i * v i

lemma eval_single (v : Vec m) (i : Fin m) :
    eval v (StdSimplex.single i) = v i := by
  simp [eval,Finsupp.single_apply]

def coord (i : Fin m) : Vec m := fun j => if i=j then 1 else 0
@[simp] lemma eval_coord (x : Body m) (i : Fin m) : eval (coord i) x = x.weights i := by
  simp [eval,coord]

lemma eval_ext {x y : Body m} (h : ∀ v, eval v x = eval v y) : x = y := by
  ext i
  simpa using h (coord i)

lemma eval_join (v : Vec (m+1)) (t : I) (x : Body m) :
    eval v (join t x) = t.val*v 0 + (1-t.val)*eval (fun i => v i.succ) x := by
  rw [eval,Fin.sum_univ_succ,eval,mul_sum]
  simp [mul_assoc]

lemma eval_map (f : Fin m → Fin n) (v : Vec n) (x : Body m) :
    eval v (StdSimplex.map f x) = eval (v ∘ f) x := by
  have t {k} (x : Body k) (v : Vec k) :
      eval v x = x.weights.sum (fun i r => r*v i) := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    rfl
  rw [t,t,StdSimplex.weights_map,Finsupp.sum_mapDomain_index
    (fun _ => by simp) (fun _ _ _ => by simp [add_mul])]
  rfl


abbrev omitAt (m : ℕ) (i : Fin (m+1)) := i.succAbove

lemma eval_face (v : Vec (m+1)) (i : Fin (m+1)) (x : Body m) :
    eval v (facet m i x) = eval (v ∘ omitAt m i) x := eval_map _ _ _

lemma facet_zero (x : Body m) : facet m 0 x = join 0 x := by
  apply eval_ext
  intro v
  rw [eval_face,eval_join]
  simp [omitAt]
  rfl

lemma facet_join (t : I) (x : Body m) (i : Fin (m+1)) :
    facet (m+1) i.succ (join t x) = join t (facet m i x) := by
  apply eval_ext
  intro v
  have e : omitAt (m+1) i.succ 0 = 0 := by simp [omitAt]
  have f (j : Fin m) : omitAt (m+1) i.succ j.succ = (omitAt m i j).succ := by
    apply Fin.ext
    unfold omitAt Fin.succAbove
    split_ifs <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at * <;> omega
  rw [eval_face,eval_join,eval_join,eval_face]
  simp only [Function.comp_apply,e,f];rfl

lemma facet_end (x : Body 1) : facet 1 (1:Fin 2) x = join 1 x := by
  apply eval_ext
  intro v
  rw [eval_face,eval_join]
  have e : omitAt 1 1 0 = 0 := by rfl
  simp [eval,e]

end CyclicBar.Geo
