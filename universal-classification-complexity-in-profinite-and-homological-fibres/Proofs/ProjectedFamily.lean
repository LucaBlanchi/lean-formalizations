module

public import Proofs.Strong
public import Proofs.PositiveFamily

@[expose] public noncomputable section

namespace ProfiniteFibres.Euler
open Classical
open ProfiniteFibres.Dilation Machine
def DSpecial (E : ℕ → ℕ → Prop) :=
  ∃ (K : Type) (_ : Group K) (A : Type) (_ : CommGroup A) (_ : IsMulTorsionFree A)
    (j : RankFour →* A) (B : Type) (_ : Group B)
    (q : B →* Delta (1 : Torus →* MulAut K)) (α : ℕ → B →* MulAut A),
    Localized j ∧ Groups E q α ∧ Tower.Towers q α ∧
    (∀ i, Ordinary.Chains.CyclicTorsion (q.comp (SemidirectProduct.rightHom (φ:=α i)))) ∧
    (∃ w, (∀ b, Commute w b) ∧ (∀ b : B ≃* B, (∀ x, q (b x) = q x) → b w = w) ∧
      ∀ i, (∀ a, α i w a = a^2) ∧ Ordinary.Projected (α i) w) ∧
    ∀ i (U : Subgroup (Ext (α i))) [U.FiniteIndex], Positive U

open Surface SemidirectProduct
theorem positive_projected {E : ℕ → ℕ → Prop} (h : Tower.ProjectedFamilies E) : DSpecial E := by
  obtain ⟨A,_,_,j,hj,h⟩ := h
  have : Group.IsFinitelyPresented Sigma := fp six
  have : Group.ResiduallyFinite Sigma := residual six (by decide) (by decide)
  obtain ⟨B,_,q,α,hg,ht,hc,w,_,ha,hp⟩ := h Sigma (torsion six (by decide) (by decide)) 1
  obtain ⟨hw,hf,hh⟩ := hp (fun _ => rfl)
  refine ⟨Sigma,inferInstance,A,inferInstance,inferInstance,j,B,inferInstance,q,α,hj,hg,ht,hc,⟨w,hw,hf,fun i => ⟨ha i,hh i⟩⟩,?_⟩
  intro i U _
  obtain ⟨s,hs⟩ := (hg.2.1 i).2.2.2.2.2
  have hh := lifted_detects.retract (q.comp rightHom) s hs
  exact (hh.restrict U).positive

theorem universal_projected : ∃ E, Universal E ∧ WordModel E ∧ Surface.Both E ∧
    Tower.ProjectedFamilies E ∧ DSpecial E := by
  obtain ⟨E,h,hw,hb⟩ := Surface.universal_both
  have hp := Tower.strong hw
  exact ⟨E,h,hw,hb,hp,positive_projected hp⟩


end ProfiniteFibres.Euler
