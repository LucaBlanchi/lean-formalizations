module

public import Matrices.AdelicAdditiveReference

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {r : ℕ} {m : Fin (r+1) → ℕ}
local notation "φ" => algebraMap K (AdeleRing (𝓞 K) K)

theorem shortTest_all (f : BlockTest m K) (N : BlockFamily m (AdeleRing (𝓞 K) K)) :
    shortTest (r+1+1) f N = ∏ p : UpperPair (r+1), f p.val.1 p.val.2 (N p.val.1 p.val.2) := by
  symm
  apply Finset.prod_bij (fun p _ => p.val)
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.property,by omega⟩
  · intro i _ j _ he
    exact Subtype.ext he
  · intro p hp
    exact ⟨⟨p,(Finset.mem_filter.mp hp).2.1⟩,Finset.mem_univ _,rfl⟩
  · intros; rfl

theorem theta_majorize {I : Type*} [Countable I] {β : Fin r → Type*} [∀ i, Countable (β i)]
    (M : I → BlockFamily m K) (hM : Function.Injective M)
    (hu : ∀ x i j, j < i → M x i j = 0)
    (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) K) (hd : ∀ x i, M x i i = B i)
    (Z : ∀ i : Fin r, β i → Matrix (Fin (m i.castSucc)) (Fin (m i.succ)) K)
    (p : I → ∀ i, β i)
    (hz : ∀ x (i : Fin r), M x i.castSucc i.succ - Z i (p x i) ∈
      LinearMap.range (sylvester (B i.castSucc) (B i.succ)))
    (hs : ∀ i j : Fin r, i < j → ∀ y z,
      OffsetStep (B i.castSucc) (B i.succ) (B j.castSucc) (B j.succ) (Z i y) (Z j z))
    (f : BlockTest m K) (hf : ∀ i j, Measurable (f i j)) :
    (∫⁻ u in adelicUnipotentCell K m, ∑' x : I, ∏ ij : UpperPair (r+1),
        f ij.val.1 ij.val.2 (upperConj (mapBlocks φ (M x)) u ij.val.1 ij.val.2)
          ∂adelicUnipotentHaar K m) ≤
      (∏ i : Fin r, ∑' y : β i, adjacentMean (B i.castSucc) (B i.succ)
        (Z i y) (f i.castSucc i.succ)) * longCost (r+1+1) f := by
  choose R hB hZ using fun t : ∀ i, β i => reference_exists B (fun i => Z i (t i))
  choose z he using fun x => reference_member B _ _ (hB (p x)) (hZ (p x)) (M x) (hu x) (hd x) (hz x)
  let J := Σ t : ∀ i, β i, Truncated (R t) (r+1+1)
  let e (x : I) : J := ⟨p x,z x⟩
  have hi : Function.Injective e := by
    intro x y heq
    apply hM
    rw [← he x,← he y]
    exact congrArg (fun t : J => t.2.val) heq
  let G (t : J) (u : blockUnipotent m (AdeleRing (𝓞 K) K)) :=
    shortTest (r+1+1) f (upperConj (mapBlocks φ t.2.val) u)
  have hc : Countable (BlockFamily m K) := by
    let _ : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
    unfold BlockFamily Matrix
    infer_instance
  have hc' : ∀ t, Countable (Truncated (R t) (r+1+1)) := fun _ => Subtype.val_injective.countable
  have he' : (∫⁻ u in adelicUnipotentCell K m, ∑' t : J, G t u ∂adelicUnipotentHaar K m) =
      ∑' t : ∀ i, β i, shortTheta (R t) (r+1+1) f := by
    have H (u : blockUnipotent m (AdeleRing (𝓞 K) K)) : (∑' t : J, G t u) =
        ∑' t, ∑' y : Truncated (R t) (r+1+1), G ⟨t,y⟩ u := ENNReal.tsum_sigma' _
    simp_rw [H]
    exact lintegral_tsum (f := fun t u => ∑' y : Truncated (R t) (r+1+1), G ⟨t,y⟩ u) (fun t =>
      (Measurable.tsum (fun y : Truncated (R t) (r+1+1) =>
        shortTest_measurable (r+1+1) f hf (mapBlocks φ y.val))).aemeasurable)
  apply le_trans _ (le_trans he'.le ?_)
  · apply lintegral_mono
    intro u
    apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective hi (fun t => G t u))
    exact le_of_eq (tsum_congr fun x => by
      change _ = shortTest _ _ (upperConj (mapBlocks φ (z x).val) u)
      rw [he,shortTest_all])
  · apply le_trans _ (mul_le_mul_left (tsum_pi_prod_le fun i y =>
      adjacentMean (B i.castSucc) (B i.succ) (Z i y) (f i.castSucc i.succ)) _)
    rw [← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro t
    have H := theta_upper (R t) (reference_offset B _ _ (hB t) (hZ t)
      (fun i j hij => hs i j hij _ _)) f hf
    simp_rw [hB t,hZ t] at H
    exact H

end
end Matrices.Prescribed
