module

public import Proofs.Chains
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains

def Cogenerates (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :=
  ∀ (V : Type) [AddCommGroup V] [Module R V] (v : V), (∀ L : V →ₗ[R] M, L v = 0) → v = 0

lemma integral_cogen : Cogenerates ℤ (AddCircle (1:ℚ)) := by
  intro V _ i v h
  have e : i = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  subst i
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  exact h ((show V →+ AddCircle (1:ℚ) from c).toIntLinearMap)

lemma field_cogen (K : Type) [Field K] : Cogenerates K K := by
  intro V _ _ v h
  by_contra hn
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_ne_zero K hn
  exact hL (h L)

variable {R M V : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]

lemma separate (h : Cogenerates R M) (S : Submodule R V) (x : V)
    (hx : ∀ L : V →ₗ[R] M, (∀ y ∈ S, L y = 0) → L x = 0) : x ∈ S := by
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply h
  intro f
  apply hx (f.comp S.mkQ)
  intro y hy
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero S).mpr hy,map_zero]

end Chains
end ProfiniteFibres.Ordinary
