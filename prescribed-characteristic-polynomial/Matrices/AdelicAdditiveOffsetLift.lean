module

public import Matrices.AdelicAdditiveOffsets

@[expose] public section

namespace Matrices.Prescribed
open Matrix
noncomputable section

theorem offset_all_baseChange {K R : Type*} [Field K] [CommRing R] {n : ℕ} (φ : K →+* R) (a b : Fin (n+1) → ℕ)
    (B : ∀ i, Matrix (Fin (a i)) (Fin (a i)) K)
    (C : ∀ i, Matrix (Fin (b i)) (Fin (b i)) K)
    (Y : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (a i.succ)) K)
    (Z : ∀ i : Fin n, Matrix (Fin (b i.castSucc)) (Fin (b i.succ)) K)
    (h : ∀ i : Fin n, OffsetStep (B i.castSucc) (B i.succ) (C i.castSucc) (C i.succ) (Y i) (Z i))
    (X : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (b i.succ)) R) :
    ∃ v : ∀ i, Matrix (Fin (a i)) (Fin (b i)) R,
      (∀ i, v i*(C i).map φ = (B i).map φ*v i) ∧
      ∀ (P : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (a i.succ)) K)
        (Q : ∀ i : Fin n, Matrix (Fin (b i.castSucc)) (Fin (b i.succ)) K),
      ∃ w : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (b i.succ)) R,
        ∀ i : Fin n,
          v i.castSucc * (Z i + Q i*C i.succ - C i.castSucc*Q i).map φ -
          (Y i + P i*B i.succ - B i.castSucc*P i).map φ * v i.succ +
          (w i*(C i.succ).map φ - (B i.castSucc).map φ*w i) = X i := by
  classical
  let I := Σ i : Fin n, Fin (a i.castSucc) × Fin (b i.succ)
  let t (j : I) := X j.1 j.2.1 j.2.2
  let e (j : I) (i : Fin n) : Matrix (Fin (a i.castSucc)) (Fin (b i.succ)) K :=
    Matrix.of fun u v => if (⟨i,u,v⟩ : I) = j then 1 else 0
  have he (i : Fin n) : (∑ j : I, t j • (e j i).map φ) = X i := by
    ext u v
    simp [Matrix.sum_apply,e,apply_ite φ,t]
    exact Fintype.sum_ite_eq (⟨i,u,v⟩ : I) t
  choose V hV hW using fun j : I => offset_all a b B C Y Z h (e j)
  refine ⟨fun i => ∑ j : I, t j • (V j i).map φ,?_,?_⟩
  · intro i
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, hV]
  · intro P Q
    choose W hw using fun j => hW j P Q
    refine ⟨fun i => ∑ j : I, t j • (W j i).map φ,?_⟩
    intro i
    rw [← he i]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.map_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← smul_sub, ← smul_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hw j i]
    simp only [Matrix.map_add φ (map_add φ),Matrix.map_sub φ (map_sub φ), Matrix.map_mul]

end
end Matrices.Prescribed
