module

public import Matrices.AdelicAdditiveTruncated

@[expose] public section

namespace Matrices.Prescribed
open Matrix
noncomputable section

variable {K R : Type*} [CommRing K] [CommRing R] {r d : ℕ} {m : Fin r → ℕ}
    {Z : BlockFamily m K}

theorem truncated_shift (hd : 2 ≤ d) (φ : K →+* R)
    (γ : blockUnipotent m K) (u : blockUnipotent m R) (M : Truncated Z d) :
    (∀ i j : Fin r, i ≤ j → j.val-i.val < d →
      upperConj (mapBlocks φ M.val) (unipotentMap m φ γ*u) i j =
      upperConj (mapBlocks φ (truncatedAct hd γ M).val) u i j) ∧
    ∀ i j : Fin r, j.val-i.val = d →
      upperConj (mapBlocks φ M.val) (unipotentMap m φ γ*u) i j =
      (upperConj M.val γ i j).map φ +
      upperConj (mapBlocks φ (truncatedAct hd γ M).val) u i j := by
  rw [upperConj_mul,upperConj_map]
  have h₁ := upperConj_recurs _ u (mapBlocks_upper φ (upperConj_upper M.val γ M.property.1))
  have h₂ := upperConj_recurs _ u (mapBlocks_upper φ (truncatedAct hd γ M).property.1)
  have he : AgreeBelow (unpackBlock (u⁻¹).val.val) (mapBlocks φ (upperConj M.val γ))
      (unpackBlock (u⁻¹).val.val) (mapBlocks φ (truncatedAct hd γ M).val) d := by
    intro i j _ hij
    refine ⟨rfl,?_⟩
    change _ = (truncateLayers d (upperConj M.val γ) i j).map φ
    rw [truncateLayers,ite_eq_left hij]
    rfl
  refine ⟨h₁.congr h₂ he,?_⟩
  intro i j h
  have hij : i < j := by omega
  rw [h₁.upper i j hij,h₂.upper i j hij,h₁.shift_congr h₂ (by rw [h];exact he),
    (he i i le_rfl (by omega)).2,(he j j le_rfl (by omega)).2]
  have hz : mapBlocks φ (truncatedAct hd γ M).val i j = 0 := by
    simp [mapBlocks,(truncatedAct hd γ M).property.2.2.2 _ _ h.ge]
  rw [hz,zero_add]
  simp only [mapBlocks,sub_eq_add_neg,add_assoc]

end
end Matrices.Prescribed
