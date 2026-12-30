module

public import Proofs.Geo.Quotient

/-! Comparison with integral p-adic volume at denominator zero. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

open Spectrum

def integralClass (A : X.Subcomplex) (z : Chains ℤ_[p] X m) (u : Oriented A z) :
    homology ℤ_[p] A m :=
  ⟨(relations ℤ_[p] A m).mkQ z, Submodule.mem_map.mpr ⟨_,(mem_cycles A _).mpr u.1,rfl⟩⟩

lemma le_mass {K : Type*} [NormedCommRing K] (α : homology K A m) (c : Chains K X m)
    (e : (relations K A m).mkQ c = α.val) (v : RelativeCycle A c) :
    classVolume A α ≤ relMass A c := by
  unfold classVolume
  refine csInf_le ?_ ⟨c,v,e,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨x,_,_,rfl⟩
  exact sum_nonneg fun _ _ => norm_nonneg _

lemma embed_mass (A : X.Subcomplex) (x : Chains ℤ_[p] X m) :
    relMass A (change (embed p) x) = relMass A x := by
  have t : (change (embed p) x).support = x.support := by
    ext y
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff]
    exact not_congr PadicInt.coe_eq_zero
  rw [relMass,relMass,relativeSupport,relativeSupport,t]
  exact sum_congr rfl fun _ _ => PadicInt.norm_def.symm

variable {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ}
    {z : Chains ℤ_[p] X m} {c : Chains ℚ_[p] X m} {a : c.support → ℤ}

lemma field_le (u : Oriented A z) :
    classVolume A (orientationClass A z u) ≤ classVolume A (integralClass A z u) := by
  refine le_csInf ⟨_,z,u.1,rfl,rfl⟩ ?_
  rintro _ ⟨x,v,h,rfl⟩
  rw [←embed_mass]
  apply le_mass _ _ _ (change_cycle _ v)
  have f : x-z ∈ relations ℤ_[p] A m := (Submodule.Quotient.eq _).mp h
  have e := change_rel (embed p) f
  rw [map_sub] at e
  exact (Submodule.Quotient.eq _).mpr e

lemma denominator_zero (u : Oriented A z) (w : Represents A z c) (q : Costs p c a)
    (g : Highest a 0) : classVolume A (integralClass A z u) ≤ relMass A c := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  obtain ⟨x,e⟩ := integral_chain p 0 c (fun i => by
    rw [q i,←zpow_natCast];exact zpow_le_zpow_right₀ hp (g.1 i))
  rw [pow_zero,one_smul] at e
  change change (embed p) x = c at e
  have v := cycle_of_embed x (e.symm ▸ represents_cycle u w)
  rw [←e,embed_mass]
  apply le_mass _ _ _ v
  apply (Submodule.Quotient.eq _).mpr
  apply u.inject
  · rw [←mem_cycles]
    exact Submodule.sub_mem _ ((mem_cycles A x).mpr v) ((mem_cycles A z).mpr u.1)
  rw [map_sub,e]
  exact w

end Profile

end CapVolume
