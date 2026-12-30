module

public import Proofs.Pairing
public import Proofs.TowerFamily

@[expose] public noncomputable section

namespace ProfiniteFibres.Euler
open Classical
open ProfiniteFibres.Dilation Machine

def DFamily (E : ℕ → ℕ → Prop) :=
  ∃ (K : Type) (_ : Group K) (A : Type) (_ : CommGroup A) (_ : IsMulTorsionFree A)
    (j : RankFour →* A) (B : Type) (_ : Group B)
    (q : B →* Delta (1 : Torus →* MulAut K)) (α : ℕ → B →* MulAut A),
    Localized j ∧ Groups E q α ∧ Tower.Towers q α ∧
    ∀ i (U : Subgroup (Ext (α i))) [U.FiniteIndex], Positive U

open Surface SemidirectProduct

lemma lifted_detects : Detects (Delta (1 : Torus →* MulAut Sigma)) := by
  let p : Delta (1 : Torus →* MulAut Sigma) →* Sigma := {
    toFun := SemidirectProduct.left
    map_one' := rfl
    map_mul' := by intro x y; simp }
  exact detects_sigma.retract p SemidirectProduct.inl (fun _ => rfl)

theorem positive_family {E : ℕ → ℕ → Prop} (h : Tower.Prescribed E) : DFamily E := by
  obtain ⟨A,_,_,j,hj,h⟩ := h
  have : Group.IsFinitelyPresented Sigma := fp six
  have : Group.ResiduallyFinite Sigma := residual six (by decide) (by decide)
  obtain ⟨B,_,q,α,hg,ht⟩ := h Sigma (torsion six (by decide) (by decide)) 1
  refine ⟨Sigma,inferInstance,A,inferInstance,inferInstance,j,B,inferInstance,q,α,hj,hg,ht,?_⟩
  intro i U _
  obtain ⟨s,hs⟩ := (hg.2.1 i).2.2.2.2.2
  have hh := lifted_detects.retract (q.comp rightHom) s hs
  exact (hh.restrict U).positive

theorem universal_positive : ∃ E, Universal E ∧ WordModel E ∧ Surface.Both E ∧
    Tower.Prescribed E ∧ DFamily E := by
  obtain ⟨E,h,hw,hb,hp⟩ := Tower.tower_family
  exact ⟨E,h,hw,hb,hp,positive_family hp⟩

end ProfiniteFibres.Euler
