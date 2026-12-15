module

public import Matrices.AdelicAdditiveLabel
public import Matrices.AdelicAdditivePhysicalAverage

@[expose] public section

namespace Matrices.Prescribed.Factors
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {n r a b : ℕ} (F : Factors n r) (w : Columns n r)
  {s t : Fin (countActive w)} {K : Type} [Field K] [NumberField K]

theorem labelFrame_exists (he : primary w s = primary w t)
    (u : (Fin (F.dims w s) → ℚ) ≃ₗ[ℚ] (Fin a → K))
    (v : (Fin (F.dims w t) → ℚ) ≃ₗ[ℚ] (Fin b → K))
    (p : PowerBasis ℚ K)
    (hu : ∀ x,u (F.standardBlock w s *ᵥ x) = p.gen • u x)
    (hv : ∀ x,v (F.standardBlock w t *ᵥ x) = p.gen • v x) :
    ∃ e : RationalFrame K a b ≃ F.Label w s t,
      ∀ M, (e M).val = restrictEntries u v M.val := by
  have hr := restrictEntries_range u v p hu hv
  have hmk (M : RationalFrame K a b) :
      restrictEntries u v M.val * F.standardBlock w t =
        F.standardBlock w s * restrictEntries u v M.val ∧
        Function.Injective (restrictEntries u v M.val).mulVec := by
    constructor
    · have h : restrictEntries u v M.val ∈ LinearMap.ker (sylvester
          (F.standardBlock w s) (F.standardBlock w t)) := hr ▸ LinearMap.mem_range_self _ _
      exact sub_eq_zero.mp h
    · intro x y heq
      obtain ⟨L,hL⟩ := M.property
      have hh := congrArg u heq
      rw [restrictEntries_mulVec,restrictEntries_mulVec] at hh
      apply v.injective
      simpa only [Matrix.mulVec_mulVec,hL,Matrix.one_mulVec] using congrArg L.mulVec hh
  let f : RationalFrame K a b → F.Label w s t :=
    fun M => ⟨restrictEntries u v M.val,fun _ => hmk M,fun h => (h he).elim⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (restrictEntries_injective u v (congrArg Subtype.val h))
    · intro Z
      obtain ⟨hc,hi⟩ := Z.property.1 he
      have hk : Z.val ∈ LinearMap.ker (sylvester (F.standardBlock w s) (F.standardBlock w t)) :=
        sub_eq_zero.mpr hc
      rw [← hr] at hk
      obtain ⟨M,hM⟩ := hk
      have hin := restrictEntries_full u v M (hM.symm ▸ hi)
      obtain ⟨L,hL⟩ := M.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hin)
      refine ⟨⟨M,LinearMap.toMatrix' L,?_⟩,Subtype.ext hM⟩
      apply Matrix.mulVec_injective
      funext x
      rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,Matrix.one_mulVec]
      exact DFunLike.congr_fun hL x
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl⟩

end
end Matrices.Prescribed.Factors
