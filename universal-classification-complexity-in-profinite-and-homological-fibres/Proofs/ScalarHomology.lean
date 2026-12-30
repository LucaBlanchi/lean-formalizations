module

public import Proofs.Projected
public import Proofs.AllCoefficients
public import Proofs.Seminorm

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
open Chains
def RealComparison {G D : Type} [Group G] [Group D] (p : G →* D) :=
  Bounded.IsometricComparison p ∧ Isometry p ∧
  OrdinaryComparison p ℚ ∧ OrdinaryComparison p ℝ ∧
  HomologyComparison p ℚ ∧ HomologyComparison p ℝ

def IntegralComparison {G D : Type} [Group G] [Group D] (p : G →* D) :=
  HomologyComparison p ℤ ∧ ∀ (M : Type) [AddCommGroup M], OrdinaryComparison p M

def Projected {A B : Type} [CommGroup A] [Group B] (α : B →* MulAut A) (w : B) :=
  ∀ (U : Subgroup (Ext α)) [U.FiniteIndex], RealComparison (forget U) ∧
    (w ∈ (down U).range → IntegralComparison (forget U))

open ProfiniteFibres.Dilation
variable {A B : Type} [CommGroup A] [Group B] [IsMulTorsionFree A]
  {α : B →* MulAut A} {w : B} {j : RankFour →* A}

omit [IsMulTorsionFree A] in
lemma ordinary_bounded (U : Subgroup (Ext α)) : Bounded.IsometricComparison (forget U) := by
  apply Bounded.abelian (down U).rangeRestrict_surjective
  intro x y
  exact Subtype.ext (fibre_commute U (fibre _ x) (fibre _ y))

theorem scalar_comparison (h : Localized j) (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2) :
    Projected α w := by
  intro U _
  have : Module.Injective ℤ ℚ := (Module.Baer.of_divisible ℚ).injective
  have : Module.Injective ℤ ℝ := (Module.Baer.of_divisible ℝ).injective
  have hq : OrdinaryComparison (forget U) ℚ := all_projections U h hw ha
  have hr : OrdinaryComparison (forget U) ℝ := all_projections U h hw ha
  refine ⟨⟨ordinary_bounded U,seminorm (ordinary_bounded U),hq,hr,duality (field_cogen _) hq,
    duality (field_cogen _) hr⟩,?_⟩
  intro hU
  have : Module.Injective ℤ (AddCircle (1:ℚ)) := (Module.Baer.of_divisible _).injective
  exact ⟨duality integral_cogen (full_scalar U h hw ha hU),
    all_coefficients (fun _ _ _ => full_scalar U h hw ha hU)⟩

end ProfiniteFibres.Ordinary
