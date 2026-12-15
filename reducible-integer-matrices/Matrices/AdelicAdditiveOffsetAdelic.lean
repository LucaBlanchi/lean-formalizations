module

public import Matrices.AdelicAdditiveOffsetLift

@[expose] public section

namespace Matrices.Prescribed
open Matrix
noncomputable section

theorem offset_all_adelic {K R : Type*} [Field K] [CommRing R] {n : ℕ} (φ : K →+* R) (a b : Fin (n+1) → ℕ)
    (B : ∀ i, Matrix (Fin (a i)) (Fin (a i)) K)
    (C : ∀ i, Matrix (Fin (b i)) (Fin (b i)) K)
    (Y : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (a i.succ)) K)
    (Z : ∀ i : Fin n, Matrix (Fin (b i.castSucc)) (Fin (b i.succ)) K)
    (h : ∀ i : Fin n, OffsetStep (B i.castSucc) (B i.succ) (C i.castSucc) (C i.succ) (Y i) (Z i))
    (X : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (b i.succ)) R) :
    ∃ v : ∀ i, Matrix (Fin (a i)) (Fin (b i)) R,
      (∀ i, v i*(C i).map φ = (B i).map φ*v i) ∧
      ∀ (P : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (a i.succ)) R)
        (Q : ∀ i : Fin n, Matrix (Fin (b i.castSucc)) (Fin (b i.succ)) R),
      ∃ w : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (b i.succ)) R,
        ∀ i : Fin n,
          v i.castSucc * ((Z i).map φ + Q i*(C i.succ).map φ - (C i.castSucc).map φ*Q i) -
          ((Y i).map φ + P i*(B i.succ).map φ - (B i.castSucc).map φ*P i) * v i.succ +
          (w i*(C i.succ).map φ - (B i.castSucc).map φ*w i) = X i := by
  obtain ⟨v,hv,hw⟩ := offset_all_baseChange φ a b B C Y Z h X
  obtain ⟨w,he⟩ := hw 0 0
  simp only [Pi.zero_apply, Matrix.zero_mul, Matrix.mul_zero, add_zero, sub_zero] at he
  refine ⟨v,hv,?_⟩
  intro P Q
  refine ⟨fun i => w i - v i.castSucc * Q i + P i * v i.succ,?_⟩
  intro i
  rw [← he i]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (v i.castSucc) ((C i.castSucc).map φ), hv, Matrix.mul_assoc, hv]
  abel

end
end Matrices.Prescribed
