module

public import Matrices.AdelicAdditiveAdjacentValue

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
local notation "A" => AdeleRing (𝓞 K) K
local notation "U" => blockUnipotent m A
local notation "φ" => algebraMap K A
theorem shortFactor_prod (N : BlockFamily m K) (hN : ∀ i j, j < i → N i j = 0)
    (f : BlockTest m K) (u : U) :
    shortTest 2 f (upperConj (mapBlocks φ N) u) =
      ∏ p : UpperPair r, shortFactor N f p (unipotentToCoordinates m A u p) := by
  let s := Finset.univ.filter fun p : UpperPair r => p.val.2.val=p.val.1.val+1
  symm
  rw [← Finset.prod_subset (Finset.subset_univ s) (by
    intro p _ hp
    simp [shortFactor,show p.val.2.val ≠ p.val.1.val+1 from fun he =>
      hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)])]
  apply Finset.prod_bij (fun p _ => p.val)
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.property,by omega⟩
  · intro i _ j _ he
    exact Subtype.ext he
  · rintro ⟨i,j⟩ hij
    obtain ⟨_,hi,hj⟩ := Finset.mem_filter.mp hij
    change i < j at hi
    change j.val-i.val < 2 at hj
    exact ⟨⟨(i,j),hi⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,show j.val=i.val+1 by omega⟩,rfl⟩
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    rw [upperConj_adjacent _ (mapBlocks_upper φ hN) _ _ _ h,shortFactor,ite_eq_left h]
    rfl

theorem shortFactor_integral {m : Fin (r+1) → ℕ} (N : BlockFamily m K)
    (hN : ∀ i j, j < i → N i j = 0)
    (f : BlockTest m K) (hf : ∀ i j, Measurable (f i j)) :
    (∫⁻ u in adelicUnipotentCell K m, shortTest 2 f (upperConj (mapBlocks φ N) u)
      ∂adelicUnipotentHaar K m) =
    ∏ i : Fin r, ∫⁻ x in adelicRectCell K (m i.castSucc) (m i.succ),
      f i.castSucc i.succ ((N i.castSucc i.succ).map φ - x * (N i.succ i.succ).map φ +
      (N i.castSucc i.castSucc).map φ * x) ∂rectHaar K (m i.castSucc) (m i.succ) := by
  simp_rw [shortFactor_prod N hN f]
  rw [upperProduct_integral _ (shortFactor_measurable N f hf)]
  let s := Finset.univ.filter fun p : UpperPair (r+1) => p.val.2.val=p.val.1.val+1
  rw [← Finset.prod_subset (Finset.subset_univ s) (by
    intro p _ hp
    simp [shortFactor,show p.val.2.val ≠ p.val.1.val+1 from fun he =>
      hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩),adelicRectCell_volume])]
  symm
  apply Finset.prod_bij (fun i _ => (⟨(i.castSucc,i.succ),by simp⟩ : UpperPair (r+1)))
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  · intro i _ j _ he
    exact Fin.ext (congrArg (fun p : UpperPair (r+1) => p.val.1.val) he)
  · rintro ⟨⟨i,j⟩,hij⟩ hp
    have H : j.val=i.val+1 := (Finset.mem_filter.mp hp).2
    exact ⟨⟨i.val,by omega⟩,Finset.mem_univ _,Subtype.ext (Prod.ext rfl (Fin.ext H.symm))⟩
  · intro i _
    simp [shortFactor]

end
end Matrices.Prescribed
