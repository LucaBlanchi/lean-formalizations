module

public import Matrices.AdelicAdditiveAdjacentFactor
public import Matrices.FlagSummedAverage

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {r : ℕ} {m : Fin (r+1) → ℕ}
local notation "φ" => algebraMap K (AdeleRing (𝓞 K) K)

def adjacentChoice (Z : BlockFamily m K) (z : Truncated Z 2) (i : Fin r) :
    LinearMap.range (sylvester (Z i.castSucc i.castSucc) (Z i.succ i.succ)) := by
  refine ⟨z.val i.castSucc i.succ - Z i.castSucc i.succ,?_⟩
  obtain ⟨P,hP⟩ := z.property.2.2.1 i.castSucc i.succ rfl
  rw [hP,z.property.2.1,z.property.2.1]
  refine ⟨P,?_⟩
  change P * Z i.succ i.succ - Z i.castSucc i.castSucc * P = _
  abel

omit [NumberField K] in
theorem adjacentChoice_injective (Z : BlockFamily m K) : Function.Injective (adjacentChoice Z) := by
  intro x y he
  apply Subtype.ext
  funext i j
  rcases lt_trichotomy j i with h|h|h
  · rw [x.property.1 _ _ h,y.property.1 _ _ h]
  · subst j;rw [x.property.2.1,y.property.2.1]
  by_cases hh : 2 ≤ j.val-i.val
  · rw [x.property.2.2.2 _ _ hh,y.property.2.2.2 _ _ hh]
  let k : Fin r := ⟨i.val,by omega⟩
  have hi : i = k.castSucc := rfl
  have hj : j = k.succ := Fin.ext (by simp [k];omega)
  rw [hi,hj]
  have H : x.val k.castSucc k.succ - Z k.castSucc k.succ = y.val k.castSucc k.succ - Z k.castSucc k.succ :=
    congrArg Subtype.val (congrFun he k)
  exact sub_left_inj.mp H

theorem shortTheta_adjacent_le (Z : BlockFamily m K) (f : BlockTest m K)
    (hf : ∀ i j, Measurable (f i j)) :
    shortTheta Z 2 f ≤ ∏ i : Fin r, adjacentMean (Z i.castSucc i.castSucc) (Z i.succ i.succ)
      (Z i.castSucc i.succ) (f i.castSucc i.succ) := by
  let G (i : Fin r) (W : LinearMap.range (sylvester (Z i.castSucc i.castSucc) (Z i.succ i.succ))) :=
    ∫⁻ x in adelicRectCell K (m i.castSucc) (m i.succ),
      f i.castSucc i.succ ((Z i.castSucc i.succ + W.val).map φ - x * (Z i.succ i.succ).map φ +
      (Z i.castSucc i.castSucc).map φ * x) ∂rectHaar K (m i.castSucc) (m i.succ)
  have hc : Countable (Truncated Z 2) := by
    let _ : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
    have hc : Countable (BlockFamily m K) := by unfold BlockFamily Matrix; infer_instance
    exact Subtype.val_injective.countable
  unfold shortTheta
  rw [lintegral_tsum (f := fun z : Truncated Z 2 => fun u =>
    shortTest 2 f (upperConj (mapBlocks φ z.val) u))
    (fun z => (shortTest_measurable 2 f hf _).aemeasurable)]
  apply le_trans _ (tsum_pi_prod_le G)
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (adjacentChoice_injective Z)
    (fun x => ∏ i, G i (x i)))
  exact le_of_eq (tsum_congr fun z => by
    rw [shortFactor_integral z.val z.property.1 f hf]
    apply Finset.prod_congr rfl
    intro i _
    have he : Z i.castSucc i.succ + (adjacentChoice Z z i).val = z.val i.castSucc i.succ := by
      change Z i.castSucc i.succ + (z.val i.castSucc i.succ - Z i.castSucc i.succ) = _
      abel
    unfold G
    rw [he,z.property.2.1,z.property.2.1])

theorem theta_upper (Z : BlockFamily m K) (hs : OffsetConditions Z) (f : BlockTest m K)
    (hf : ∀ i j, Measurable (f i j)) :
    shortTheta Z (r+1+1) f ≤
      (∏ i : Fin r, adjacentMean (Z i.castSucc i.castSucc) (Z i.succ i.succ)
        (Z i.castSucc i.succ) (f i.castSucc i.succ)) * longCost (r+1+1) f := by
  rw [upperLayer_extraction (by omega) Z hs f hf]
  exact mul_le_mul_left (shortTheta_adjacent_le Z f hf) _

end
end Matrices.Prescribed
