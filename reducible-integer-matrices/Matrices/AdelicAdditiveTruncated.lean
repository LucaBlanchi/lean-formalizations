module

public import Matrices.BlockUnipotentMap
public import Matrices.AdelicAdditiveUpperShear

@[expose] public section

namespace Matrices.Prescribed
open Matrix
noncomputable section

variable {K : Type*} [CommRing K] {r d : ℕ} {m : Fin r → ℕ}
    {Z : BlockFamily m K}

def truncateLayers (d : ℕ) (M : BlockFamily m K) : BlockFamily m K :=
  fun i j => if j.val-i.val < d then M i j else 0

def Truncated (Z : BlockFamily m K) (d : ℕ) :=
  {M : BlockFamily m K // (∀ i j, j < i → M i j = 0) ∧ (∀ i, M i i = Z i i) ∧
    (∀ i j : Fin r, j.val=i.val+1 →
      ∃ P : Matrix (Fin (m i)) (Fin (m j)) K, M i j = Z i j + P * M j j - M i i * P) ∧
    (∀ i j : Fin r, d ≤ j.val-i.val → M i j = 0)}

def truncatedAct (hd : 2 ≤ d) (γ : blockUnipotent m K) (M : Truncated Z d) : Truncated Z d := by
  refine ⟨truncateLayers d (upperConj M.val γ),?_,?_,?_,?_⟩
  · intro i j h
    simp [truncateLayers,upperConj_upper M.val γ M.property.1 i j h]
  · intro i
    rw [truncateLayers,ite_eq_left (by omega),(upperConj_recurs M.val γ M.property.1).diag]
    exact M.property.2.1 _
  · intro i j h
    simp only [truncateLayers,ite_eq_left (show j.val - i.val < d by omega),Nat.sub_self,
      ite_eq_left (show 0 < d by omega),(upperConj_recurs M.val γ M.property.1).diag]
    exact adjacent_conjugate _ _ M.property.1 i j h _ (M.property.2.2.1 i j h)
  · intro i j h
    exact ite_eq_right h.not_gt

theorem upperConj_one (M : BlockFamily m K) : upperConj M 1 = M := by
  apply flattenBlock_injective
  change (1 : Matrix (BlockIndex m) (BlockIndex m) K) * flattenBlock M * 1 = flattenBlock M
  rw [Matrix.one_mul, Matrix.mul_one]

theorem truncatedAct_inv (hd : 2 ≤ d) (γ : blockUnipotent m K) (M : Truncated Z d) :
    truncatedAct hd γ⁻¹ (truncatedAct hd γ M) = M := by
  apply Subtype.ext
  funext i j
  rcases lt_or_ge j i with hij|hij
  · rw [(truncatedAct hd γ⁻¹ (truncatedAct hd γ M)).property.1 _ _ hij,M.property.1 _ _ hij]
  by_cases h : j.val-i.val < d
  · change truncateLayers d _ i j = _
    rw [truncateLayers,ite_eq_left h]
    have he : AgreeBelow (unpackBlock ((γ⁻¹)⁻¹).val.val) (truncatedAct hd γ M).val
        (unpackBlock ((γ⁻¹)⁻¹).val.val) (upperConj M.val γ) d := by
      intro i j _ h
      exact ⟨rfl, ite_eq_left h⟩
    rw [(upperConj_recurs _ γ⁻¹ (truncatedAct hd γ M).property.1).congr
      (upperConj_recurs _ γ⁻¹ (upperConj_upper M.val γ M.property.1)) he i j hij h,
      ← upperConj_mul,mul_inv_cancel,upperConj_one]
  · rw [(truncatedAct hd γ⁻¹ (truncatedAct hd γ M)).property.2.2.2 _ _ (le_of_not_gt h),
        M.property.2.2.2 _ _ (le_of_not_gt h)]

def truncatedPerm (Z : BlockFamily m K) (hd : 2 ≤ d) (γ : blockUnipotent m K) :
    Truncated Z d ≃ Truncated Z d where
  toFun := truncatedAct hd γ
  invFun := truncatedAct hd γ⁻¹
  left_inv := truncatedAct_inv hd γ
  right_inv M := by simpa only [inv_inv] using truncatedAct_inv hd γ⁻¹ M

def mapBlocks {R : Type*} [CommRing R] (φ : K →+* R) (M : BlockFamily m K) :
    BlockFamily m R := fun i j => (M i j).map φ

theorem upperConj_map {R : Type*} [CommRing R] (φ : K →+* R) (M : BlockFamily m K)
    (γ : blockUnipotent m K) :
    upperConj (mapBlocks φ M) (unipotentMap m φ γ) = mapBlocks φ (upperConj M γ) := by
  apply flattenBlock_injective
  change γ.val.inv.map φ * (flattenBlock M).map φ * γ.val.val.map φ =
    (γ.val.inv * flattenBlock M * γ.val.val).map φ
  rw [Matrix.map_mul,Matrix.map_mul]

theorem mapBlocks_upper {R : Type*} [CommRing R] (φ : K →+* R) {M : BlockFamily m K}
    (hM : ∀ i j, j < i → M i j = 0) : ∀ i j, j < i → mapBlocks φ M i j = 0 := by
  intro i j h
  simp [mapBlocks,hM _ _ h]

end
end Matrices.Prescribed
