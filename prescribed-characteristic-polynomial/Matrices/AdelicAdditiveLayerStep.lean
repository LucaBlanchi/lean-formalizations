module

public import Matrices.AdelicAdditiveLayerSplit

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n h : ℕ} {m : Fin (n+h+2) → ℕ}
local notation "A" => AdeleRing (𝓞 K) K
local notation "U" => blockUnipotent m A
local notation "φ" => algebraMap K A

local notation "a" => upperLayerL (n:=n) (h:=h) m
local notation "b" => upperLayerR (n:=n) (h:=h) m

def layerDiagonalEquiv : OffsetLayer a b K ≃ (layerDiagonal a b K).range :=
  Equiv.ofBijective (fun x => ⟨_,x,rfl⟩) (by
    constructor
    · intro x y he
      have hh := congrArg Subtype.val he
      ext i j k
      exact diagonalAdele_injective K (congrArg (fun z : AdelicLayer a b K => z i j k) hh)
    · rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩)

theorem layer_step_sum (Z : BlockFamily m K) (u : U)
    (w : BlockFamily m A → ℝ≥0∞)
    (hl : ∀ N P : BlockFamily m A,
      (∀ i j : Fin (n+h+2), i ≤ j → j.val - i.val < h+2 → N i j = P i j) → w N = w P)
    (f : AdelicLayer a b K → ℝ≥0∞) :
    (∑' z : Truncated Z (h+2+1), w (upperConj (mapBlocks φ z.val) u) *
      f (upperLayer (n:=n) (h:=h) (mapBlocks φ z.val) u)) =
    ∑' z : Truncated Z (h+2), w (upperConj (mapBlocks φ z.val) u) *
      layerPeriod (layerDiagonal a b K).range f (upperLayer (n:=n) (h:=h) (mapBlocks φ z.val) u) := by
  let e := Equiv.ofBijective _ (removeLastLayer_bijective (n:=n) (h:=h) Z)
  let g (z : Truncated Z (h+2) × OffsetLayer a b K) :=
    w (upperConj (mapBlocks φ z.1.val) u) *
      f (layerDiagonal a b K z.2 + upperLayer (n:=n) (h:=h) (mapBlocks φ z.1.val) u)
  refine Eq.trans ?_ ((e.tsum_eq g).trans ?_)
  · apply tsum_congr
    intro z
    have h₁ := upperConj_recurs _ u (mapBlocks_upper φ z.property.1)
    have h₂ := upperConj_recurs _ u (mapBlocks_upper φ (removeLastLayer z).property.1)
    have he : AgreeBelow (unpackBlock (u⁻¹).val.val) (mapBlocks φ z.val)
        (unpackBlock (u⁻¹).val.val) (mapBlocks φ (removeLastLayer z).val) (h+2) := by
      intro i j _ hij
      refine ⟨rfl,?_⟩
      change _ = (truncateLayers (h+2) z.val i j).map φ
      rw [truncateLayers,ite_eq_left hij]
      rfl
    refine congrArg₂ (· * ·) (hl _ _ (h₁.congr h₂ he)) (congrArg f ?_)
    funext l
    let i := windowL h l.castSucc
    let j := windowR h l.succ
    have hij : i < j := by simp [i,j,windowL,windowR];omega
    have hd : j.val-i.val=h+2 := by simp [i,j,windowL,windowR];omega
    change upperConj (mapBlocks φ z.val) u i j = (z.val i j).map φ +
      upperConj (mapBlocks φ (removeLastLayer z).val) u i j
    rw [h₁.upper i j hij,h₂.upper i j hij,h₁.shift_congr h₂ (by rw [hd];exact he),
      (he i i le_rfl (by omega)).2,(he j j le_rfl (by omega)).2]
    have hz : mapBlocks φ (removeLastLayer z).val i j = 0 := by
      simp [mapBlocks,(removeLastLayer z).property.2.2.2 _ _ hd.ge]
    rw [hz,zero_add]
    simp only [mapBlocks,sub_eq_add_neg,add_assoc]
  · rw [ENNReal.tsum_prod']
    apply tsum_congr
    intro z
    unfold g layerPeriod
    dsimp only
    rw [ENNReal.tsum_mul_left]
    exact congrArg (_ * ·) ((layerDiagonalEquiv (n:=n) (h:=h) (m:=m) (K:=K)).tsum_eq
      (fun q => f (q.val + upperLayer (n:=n) (h:=h) (mapBlocks φ z.val) u)))

end
end Matrices.Prescribed
