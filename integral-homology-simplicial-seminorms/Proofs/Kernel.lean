module

public import Proofs.Periods
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

namespace ZeroSeminorm

noncomputable section

open Filter Topology Cardinal TopologicalSpace

universe u v
variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type v} [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuum-sized family of independent vectors of seminorm zero. -/
def Large (G : Type*) [SeminormedAddCommGroup G] [NormedSpace ℝ G] : Prop :=
  ∃ x : Exponent → G, LinearIndependent ℝ x ∧ ∀ r, ‖x r‖ = 0

theorem Large.transfer (he : Large E) (i : E →L[ℝ] F) (hi : Function.Injective i) :
    Large F := by
  obtain ⟨x,hx,h0⟩ := he
  refine ⟨i ∘ x, hx.map' i.toLinearMap (LinearMap.ker_eq_bot.mpr hi), fun r => ?_⟩
  apply le_antisymm _ (norm_nonneg _)
  exact (i.le_opNorm (x r)).trans (by rw [h0,mul_zero])

theorem Large.dimensional (he : Large E) :
    𝔠 ≤ Module.rank ℝ (nullSpace E) ∧ ¬ T2Space E := by
  obtain ⟨x,hx,h0⟩ := he
  have hn (r) : SeparationQuotient.mk (x r) = 0 := by
    rw [← norm_eq_zero, SeparationQuotient.norm_mk, h0]
  have hi : LinearIndependent ℝ (fun r => (⟨x r,hn r⟩ : nullSpace E)) :=
    LinearIndependent.of_comp (nullSpace E).subtype hx
  constructor
  · have h := hi.cardinal_lift_le_rank
    rw [Cardinal.mk_Ioo_real zero_lt_one, lift_continuum, lift_uzero] at h
    exact h
  · intro h
    let r : Exponent := ⟨1/2, by constructor <;> norm_num⟩
    exact hx.ne_zero r ((SeparationQuotient.mk_eq_mk.mp (show
      SeparationQuotient.mk (x r) = SeparationQuotient.mk (0:E) from hn r)).eq)

/-- The upper bound from separability applies to any unreduced subquotient of the
continuous dual. It suffices that functionals are determined on a countable dense set. -/
theorem rank_control {T : Type u} [NormedAddCommGroup T] [NormedSpace ℝ T] [SeparableSpace T]
    (Z : Submodule ℝ (T →L[ℝ] ℝ)) (B : @Submodule ℝ Z Real.semiring
      (inferInstance : SeminormedAddCommGroup Z).toAddCommGroup.toAddCommMonoid
      (inferInstance : NormedSpace ℝ Z).toModule) :
    Module.rank ℝ (nullSpace (↥Z ⧸ B)) ≤ 𝔠 := by
  let f : Z → (ℕ → ℝ) := fun z => z.val ∘ denseSeq T
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (ContinuousLinearMap.ext (congrFun
      ((denseRange_denseSeq T).equalizer x.val.continuous y.val.continuous he)))
  refine (rank_le_card _ _).trans ((mk_le_of_injective Subtype.val_injective).trans
    ((mk_le_of_surjective B.mkQ_surjective).trans ?_))
  have h := Cardinal.lift_mk_le_lift_mk_of_injective hf
  simpa only [mk_arrow,mk_nat,mk_real,lift_continuum,lift_aleph0,
    continuum_power_aleph0,lift_uzero] using h

theorem large_quotient (B : Submodule ℝ E) (L : ℕ → E →ₗ[ℝ] ℝ)
    (x : Exponent → E)
    (hB : ∀ z ∈ B, ∃ M : ℝ, ∀ j, |L j z| ≤ M)
    (hx : ∀ r, Tendsto (fun j => L j (x r) * ((j:ℝ)+1) ^ (-(r:ℝ))) atTop (𝓝 1))
    (hcl : ∀ r, x r ∈ closure (B : Set E)) : Large (E ⧸ B) :=
  ⟨_,periods_independent B L x hB hx,fun r =>
    (QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure
      (S := B.toAddSubgroup) (m := x r)).mpr (hcl r)⟩

end
end ZeroSeminorm
