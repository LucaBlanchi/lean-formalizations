module

public import Proofs.Raw

@[expose] public section

namespace ZeroSeminorm
namespace Raw

noncomputable section

open Chain

variable {X : Type*} {n : ℕ}

def raiseDegree (f : R X n →L[ℝ] R X n) : R X n →L[ℝ] R X (n+1) :=
  extend (fun x : Fin (n+1) → X => cone (x 0) n (f (basis x))) ‖f‖ (fun x =>
    (cone_bound _ _).trans ((f.le_opNorm _).trans (by rw [norm_basis,mul_one])))

theorem raise_basis (f : R X n →L[ℝ] R X n) (x : Fin (n+1) → X) :
    raiseDegree f (basis x) = cone (x 0) n (f (basis x)) := extend_basis _ _ _ _

theorem raise_equiv (f : R X n →L[ℝ] R X n) (a : X → X)
    (h : ∀ x, f (push a n x) = push a n (f x)) (x : R X n) :
    raiseDegree f (push a n x) = push a (n+1) (raiseDegree f x) := by
  have he : (raiseDegree f).comp (push a n) = (push a (n+1)).comp (raiseDegree f) := by
    apply Chain.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply,push_basis,raise_basis,cone_push]
    rw [← h, push_basis]
    rfl
  exact DFunLike.congr_fun he x

/-- Bounded contracting homotopy for an equivariant chain endomorphism A
preserving vertices, by coning from the first vertex. -/
structure VertexMap.{u} (X : Type u) where
  act : ∀ n : ℕ, R X n →L[ℝ] R X n
  comm : ∀ n x, bd X n (act (n+1) x) = act n (bd X n x)
  vertex : ∀ x : Fin 1 → X, ∃ y : Fin 1 → X, act 0 (basis x) = basis y

namespace VertexMap

variable (A : VertexMap X)

def diff (n : ℕ) := ContinuousLinearMap.id ℝ (R X n) - A.act n

def homotopy : ∀ n : ℕ, R X n →L[ℝ] R X (n+1)
  | 0 => raiseDegree (A.diff 0)
  | n+1 => raiseDegree (A.diff (n+1) - (homotopy n).comp (bd X n))

theorem equiv (a : X → X) (h : ∀ n x, A.act n (push a n x) = push a n (A.act n x))
    (n : ℕ) (x : R X n) :
    A.homotopy n (push a n x) = push a (n+1) (A.homotopy n x) := by
  induction n with
  | zero =>
    rw [homotopy]
    apply raise_equiv
    intro y
    simp only [diff,sub_apply,ContinuousLinearMap.id_apply,h,map_sub]
  | succ n ih =>
    rw [homotopy]
    apply raise_equiv
    intro y
    simp only [diff,sub_apply,ContinuousLinearMap.id_apply,h,map_sub,bd_push,
      ContinuousLinearMap.comp_apply,ih]

theorem base (x : R X 0) : bd X 0 (A.homotopy 0 x) = A.diff 0 x := by
  have he : (bd X 0).comp (A.homotopy 0) = A.diff 0 := by
    apply Chain.ext
    intro y
    obtain ⟨z,hz⟩ := A.vertex y
    rw [ContinuousLinearMap.comp_apply,homotopy,raise_basis]
    simp only [diff,sub_apply,ContinuousLinearMap.id_apply,hz,map_sub,bd_cone_zero]
    abel
  exact DFunLike.congr_fun he x

theorem step (n : ℕ)
    (he : ∀ y, bd X n (A.homotopy n (bd X n y)) = A.diff n (bd X n y))
    (x : R X (n+1)) :
    bd X (n+1) (A.homotopy (n+1) x) = A.diff (n+1) x - A.homotopy n (bd X n x) := by
  have hh : (bd X (n+1)).comp (A.homotopy (n+1)) =
      A.diff (n+1) - (A.homotopy n).comp (bd X n) := by
    apply Chain.ext
    intro y
    rw [ContinuousLinearMap.comp_apply,homotopy,raise_basis,bd_cone]
    simp only [sub_apply,ContinuousLinearMap.comp_apply,map_sub,he]
    simp only [diff,sub_apply,ContinuousLinearMap.id_apply,map_sub,A.comm,sub_self,sub_zero]
  exact DFunLike.congr_fun hh x

theorem identity (n : ℕ) (x : R X (n+1)) :
    bd X (n+1) (A.homotopy (n+1) x) = A.diff (n+1) x - A.homotopy n (bd X n x) := by
  induction n with
  | zero => exact A.step 0 (fun y => A.base _) x
  | succ n ih =>
    apply A.step
    intro y
    rw [ih,bd_bd,map_zero,sub_zero]

end VertexMap
end
end Raw
end ZeroSeminorm
