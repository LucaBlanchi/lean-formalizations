module

public import Matrices.AdelicAdditiveLayerMean
public import Matrices.AdelicAdditiveTruncatedShift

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

instance truncated_countable (Z : BlockFamily m K) (d : ℕ) : Countable (Truncated Z d) := by
  let _ : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have hc : Countable (BlockFamily m K) := by unfold BlockFamily Matrix; infer_instance
  exact Subtype.val_injective.countable

theorem layerPeriod_translate {E : Type*} [AddCommGroup E] (Γ : AddSubgroup E) (f : E → ℝ≥0∞)
    {t : E} (ht : t ∈ Γ) (p : E) : layerPeriod Γ f (t+p) = layerPeriod Γ f p := by
  let c : Γ := ⟨t,ht⟩
  exact (show layerPeriod Γ f (t+p) = ∑' x : Γ, f ((Equiv.addRight c x).val+p) by
    simp only [layerPeriod,c,Equiv.coe_addRight,AddSubgroup.coe_add,add_assoc]).trans
      ((Equiv.addRight c).tsum_eq (fun x => f (x.val+p)))

theorem truncated_layer_mean
    (Z : BlockFamily m K)
    (hs : ∀ i : Fin n,
      let l := windowL h i.castSucc
      let l' := windowL h i.succ
      let j := windowR h i.castSucc
      let j' := windowR h i.succ
      OffsetStep (Z l l) (Z l' l') (Z j j) (Z j' j') (Z l l') (Z j j'))
    (w : BlockFamily m A → ℝ≥0∞)
    (hw : ∀ z : Truncated Z (h+2), Measurable (fun u : U => w (upperConj (mapBlocks φ z.val) u)))
    (hl : ∀ N P : BlockFamily m A,
      (∀ i j : Fin (n+h+2), i ≤ j → j.val - i.val < h+2 → N i j = P i j) → w N = w P)
    (f : AdelicLayer a b K → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u in adelicUnipotentCell K m, ∑' z : Truncated Z (h+2),
      w (upperConj (mapBlocks φ z.val) u) *
        layerPeriod (layerDiagonal a b K).range f (upperLayer (n:=n) (h:=h) (mapBlocks φ z.val) u)
        ∂adelicUnipotentHaar K m) =
      (∫⁻ u in adelicUnipotentCell K m, ∑' z : Truncated Z (h+2),
        w (upperConj (mapBlocks φ z.val) u) ∂adelicUnipotentHaar K m) *
        ∫⁻ x, f x ∂layerAddHaar a b K := by
  refine upperLayer_average (fun i => Z i i) Z (fun _ => rfl) hs
    (fun z : Truncated Z (h+2) => mapBlocks φ z.val)
    (fun z => mapBlocks_upper φ z.property.1) ?_ ?_
    (fun z u => w (upperConj (mapBlocks φ z.val) u)) hw (fun _ _ _ => hl _ _) f hf ?_
  · intro z i
    simp only [mapBlocks,z.property.2.1]
  · intro z i j hij
    obtain ⟨P,hP⟩ := z.property.2.2.1 i j hij
    refine ⟨P.map φ,?_⟩
    simp only [mapBlocks,hP,Matrix.map_add φ (map_add φ),Matrix.map_sub φ (map_sub φ),Matrix.map_mul]
  · rintro ⟨_,γ,rfl⟩ u
    let d : 2 ≤ h+2 := by omega
    let g (z : Truncated Z (h+2)) := w (upperConj (mapBlocks φ z.val) u) *
        layerPeriod (layerDiagonal a b K).range f (upperLayer (n:=n) (h:=h) (mapBlocks φ z.val) u)
    refine Eq.trans ?_ ((truncatedPerm Z d γ).tsum_eq g)
    apply tsum_congr
    intro z
    obtain ⟨h₁,h₂⟩ := truncated_shift d φ γ u z
    refine congrArg₂ (· * ·) (hl _ _ h₁) ?_
    let t : OffsetLayer a b K := fun i =>
      upperConj z.val γ (windowL h i.castSucc) (windowR h i.succ)
    have ht : upperLayer (n:=n) (h:=h) (mapBlocks φ z.val) (unipotentMap m φ γ*u) =
        layerDiagonal a b K t + upperLayer (n:=n) (h:=h) (mapBlocks φ (truncatedAct d γ z).val) u := by
      funext i
      exact h₂ _ _ (by simp [windowL,windowR];omega)
    exact (congrArg (layerPeriod (layerDiagonal a b K).range f) ht).trans
      (layerPeriod_translate (layerDiagonal a b K).range f (t:=layerDiagonal a b K t) ⟨t,rfl⟩ _)

end
end Matrices.Prescribed
