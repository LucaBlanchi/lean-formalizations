module

public import Proofs.RegularRF
public import Proofs.Family

@[expose] public noncomputable section

namespace ProfiniteFibres.FreeBase
open Classical

open Monoid SemidirectProduct
variable {X Y K : Type} [Group K]

lemma trivial_centralizer {G : Type} [Group G] [Infinite G] (hi : Independent G)
    (U : Subgroup G) [U.FiniteIndex] {x : G} (h : ∀ a ∈ U, Commute a x) : x = 1 := by
  obtain ⟨y,hy,hn,_,_⟩ := witness U 1
  apply Or.resolve_right _ hn
  apply hi U x y
  intro g hg
  exact (h _ (U.mul_mem (U.mul_mem hg hy) (U.inv_mem hg))).symm

lemma independent_free [Nonempty Y] : Independent (Free (Y ⊕ Y) K) := by
  have := free_infinite (K × Y)
  let e := (FreeGroup.freeGroupCongr (Equiv.prodSumDistrib K Y Y)).trans (free_equiv (K × Y)).symm
  exact independent_of_equiv e independent_double

lemma shift_centralizer [Nonempty Y] (U : Subgroup (Regular (Y ⊕ Y) K)) [U.FiniteIndex]
    (x : Regular (Y ⊕ Y) K) (h : Centralizes U SemidirectProduct.inl x) : x = 1 := by
  let V := U.comap SemidirectProduct.inl
  let n := V.normalCore.index
  have hn : n ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have he (v : Free (Y ⊕ Y) K) (hv : v ∈ V) :
      v * x.left = x.left * shift _ _ x.right v := by
    have hh := congrArg SemidirectProduct.left (h _ hv).eq
    simpa using hh
  have hz : x.right = 1 := by
    by_contra hx
    let a : Y ⊕ Y := .inl (Classical.arbitrary Y)
    let v : Free (Y ⊕ Y) K := FreeGroup.of (1,a)
    let f : Free (Y ⊕ Y) K →* Z := FreeGroup.lift fun w =>
      if w.1 = 1 then Multiplicative.ofAdd 1 else 1
    have hh := congrArg f (he (v ^ n) (V.normalCore_le (V.normalCore.pow_index_mem _)))
    rw [map_mul,map_mul,map_pow,map_pow,map_pow] at hh
    simp [v,f,hx] at hh
    exact hn (by exact_mod_cast congrArg Multiplicative.toAdd hh)
  have := free_infinite (Letters (Y ⊕ Y) K)
  have hl : x.left = 1 := by
    apply trivial_centralizer independent_free V
    intro a ha
    have hh := he _ ha
    rw [hz,map_one,MulAut.one_apply] at hh
    exact hh
  exact SemidirectProduct.ext hl hz

lemma independent_regular [Nonempty Y] : Independent (Regular (Y ⊕ Y) K) := by
  intro U _ x y h
  exact (alternative independent_free (across h)).imp
    (shift_centralizer U _) (shift_centralizer U _)

abbrev BaseK (Y K : Type) [Group K] := Coprod (Base Y) K

def equiv_regular (Y K : Type) [Group K] : BaseK Y K ≃* Regular (Y ⊕ Y) K :=
  ((free_equiv Y).coprodCongr (MulEquiv.refl K)).trans (regular_equiv _ _)

lemma independent_K [Nonempty Y] : Independent (BaseK Y K) :=
  independent_of_equiv (equiv_regular _ _) independent_regular

lemma rf_K [Finite Y] [Group.ResiduallyFinite K] : Group.ResiduallyFinite (BaseK Y K) := by
  have : Group.ResiduallyFinite (Regular (Y ⊕ Y) K) := residual_regular
  exact residual_inj (equiv_regular _ _).toMonoidHom (equiv_regular _ _).injective

lemma no_torsion_semidirect {G : Type} [Group G] (hG : NoTorsion G) (hK : NoTorsion K)
    (α : K →* MulAut G) : NoTorsion (SemidirectProduct G K α) := by
  intro x n hn he
  have hh : rightHom x = 1 := hK _ n hn (by rw [← map_pow,he,map_one])
  obtain ⟨a,rfl⟩ := (semidirect_ker x).mp hh
  rw [← map_pow] at he
  rw [hG _ n hn (inl_injective (he.trans (map_one _).symm)),map_one]

lemma torsion_K (h : NoTorsion K) : NoTorsion (BaseK Y K) := by
  have ht : NoTorsion (Free (Y ⊕ Y) K) :=
    fun x n hn he => pow_left_injective hn (he.trans (one_pow _).symm)
  intro x n hn he
  apply (equiv_regular _ _).injective
  rw [map_one]
  exact no_torsion_semidirect ht h _ _ n hn (by rw [← map_pow,he,map_one])

end ProfiniteFibres.FreeBase
