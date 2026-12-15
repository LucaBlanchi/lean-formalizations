module

public import Matrices.FlagEntryPattern

@[expose] public section


namespace Matrices
open Matrix Module MeasureTheory Metric
noncomputable section

variable {r p : ℕ} [Fact p.Prime] (m : Fin (r+1) → ℕ)

theorem flagEntry_lower (hm : ∀ i, 0 < m i) (b : Body)
    (B : FlagDiagonal m (ZMod p)) (hb : HasCyclicLabels m B)
    (F : Fin r → RatSpace (∑ i, m i)) (hs : flagSteps m ⊥ F)
    {T : ℝ} (ht : (2 * p * cellHeightCost (flagEntryDimension m))^2 ≤ T)
    (hd : chainHeight m F ≤ Real.sqrt T) :
    let d := flagEntryDimension m
    ∃ s : Finset (Mat (∑ i, m i)), (∀ A ∈ s, InRegion b T A ∧ HasPattern m A.charpoly true ∧
      ∀ i, (F i).map A.toLin' ≤ F i) ∧
      (T/2)^d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
        s.card * ((p:ℝ) ^ d * chainHeight m F) := by
  classical
  intro d
  obtain ⟨γ,hγ⟩ := flagExtension_columns F hs
  obtain ⟨v,hv⟩ := flagEntry_lift m B
  have hp := (Fact.out : p.Prime).pos
  have he : (fun i : Fin r => flagExtension F i.succ.val) = F := funext (flagExtension_inner F)
  obtain ⟨hf,hc⟩ := flagEntry_ball_lower m γ _ hγ v hp ht (by rwa [he])
  let f (z : FlagEntry (flagLevel m) → ℤ) :=
    (flagIntMatrix (flagLevel m) γ (v + p • z)).map (Int.castRingHom ℚ)
  have hi : Function.Injective f := by
    intro x y h
    have hh := flagIntMatrix_injective (flagLevel m) γ (a₁ := v + p • x) (a₂ := v + p • y)
      (by
        ext i j
        exact Int.cast_injective (α := ℚ) (Matrix.ext_iff.mpr h i j))
    funext a
    have hz := congrFun (add_left_cancel hh) a
    simp only [Pi.smul_apply, nsmul_eq_mul] at hz
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne' : (p:ℤ) ≠ 0) hz
  refine ⟨hf.toFinset.image f,?_,?_⟩
  · intro A hA
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨flagIntMatrix_region b _ (hf.mem_toFinset.mp hz),
      flagEntry_pattern m hm γ B hb _ (hv z),flagIntMatrix_invariant m F γ hγ _⟩
  · rw [he,Set.ncard_eq_toFinset_card _ hf] at hc
    rw [Finset.card_image_of_injective _ hi]
    exact hc

end
end Matrices
