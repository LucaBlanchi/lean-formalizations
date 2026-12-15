module

public import Matrices.PrescribedNatural
public import Matrices.PrescribedShift

@[expose] public section

namespace Matrices.Prescribed

open Matrix Polynomial

variable {K : Type*} [Field K] {n : ℕ} (a b : Fin (n+1) → ℕ)

/-- Rational translations in the centralizer produce every simultaneous
offset in the distance-h projections. No choice of algebraic closure, or
of Jordan bases, enters this statement. -/
theorem interOffset_surjective {f : K[X]} (hf : f.Separable)
    (B : ∀ i, Matrix (Fin (a i)) (Fin (a i)) K)
    (C : ∀ i, Matrix (Fin (b i)) (Fin (b i)) K)
    (hB : ∀ i, aeval (B i) f = 0) (hC : ∀ i, aeval (C i) f = 0)
    (Y : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (a i.succ)) K)
    (Z : ∀ i : Fin n, Matrix (Fin (b i.castSucc)) (Fin (b i.succ)) K)
    (hq : ∀ i : Fin n,
      Function.Injective (interProjection hf (hC i.castSucc) (hC i.succ) (Z i)).mulVec)
    (X : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (b i.succ)) K)
    (hx : ∀ i : Fin n, X i * C i.succ = B i.castSucc * X i) :
    ∃ v : ∀ i, Matrix (Fin (a i)) (Fin (b i)) K,
      (∀ i,v i * C i = B i * v i) ∧
      ∀ i : Fin n, interProjection hf (hB i.castSucc) (hC i.succ)
        (v i.castSucc * Z i - Y i * v i.succ) = X i := by
  let p (i : Fin n) := interProjection hf (hB i.castSucc) (hB i.succ) (Y i)
  let q (i : Fin n) := interProjection hf (hC i.castSucc) (hC i.succ) (Z i)
  obtain ⟨w,hw⟩ := offsetShift_surjective a b p q hq X
  let v (i) := interProjection hf (hB i) (hC i) (w i)
  have hv (i) : v i * C i = B i * v i := interProjection_commutes hf _ _ _
  refine ⟨v,hv,fun i => ?_⟩
  have he : w i.castSucc * q i - p i * w i.succ = X i := congrFun hw i
  have hq' : q i * C i.succ = C i.castSucc * q i := interProjection_commutes hf _ _ _
  have hp' : p i * B i.succ = B i.castSucc * p i := interProjection_commutes hf _ _ _
  have ht := congrArg (interProjection hf (hB i.castSucc) (hC i.succ)) he
  rw [map_sub,projection_right hf (hB i.castSucc) (hC i.castSucc) (hC i.succ) _ hq',
    projection_left hf (hB i.castSucc) (hB i.succ) (hC i.succ) hp',
    projection_characterization hf (hB i.castSucc) (hC i.succ) (hx i)
      (by rw [sub_self];exact Submodule.zero_mem _)] at ht
  rw [map_sub,projection_left hf (hB i.castSucc) (hC i.castSucc) (hC i.succ) (hv i.castSucc),
    projection_right hf (hB i.castSucc) (hB i.succ) (hC i.succ) _ (hv i.succ)]
  exact ht

end Matrices.Prescribed
