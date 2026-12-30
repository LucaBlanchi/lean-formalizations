module

public import Proofs.Geo.Cheap

/-! The single-simplex obstruction modulo p² and the cost p+1. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

open Spectrum

def NoSingle (p : ℕ) (z : Chains ℤ X m) :=
  ∀ (i : X _⦋m⦌) (a : Profile.Mod p 2), IsUnit a →
    Finsupp.single i a - (p:Profile.Mod p 2) • castTo (Profile.Mod p 2) z ∉
      relations (Profile.Mod p 2) ⊥ m

variable {z : Chains ℤ X (m+1)}

lemma obstruction (g : Generator z) (v : Precision p z) (u : NoSingle p z)
    (h : p+1 ≤ supportVolume (ZMod p) z) :
    (p:ℝ)+1 ≤ basedMass ⊥ (castTo ℚ_[p] z) := by
  apply lower g.1
  intro c e
  have t := orientation g v
  have w : Profile.Represents ⊥ (castTo ℤ_[p] z) c := by rw [Profile.Represents,cast_trans];exact e.2
  by_contra! r
  by_cases b : ∀ i : c.support, ‖c i‖ ≤ 1
  · obtain ⟨a,l,d,_⟩ := cost_exists c
    have q : Highest a 0 := by
      have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      refine ⟨fun i => (zpow_le_zpow_iff_right₀ hp).mp ?_,by simp⟩
      rw [←d]
      simpa using b i
    have j := denominator_zero t w d q
    rw [←based_eq _ (castTo ℤ_[p] z) rfl] at j
    exact (not_le_of_gt r) ((show (p:ℝ)+1 ≤ supportVolume (ZMod p) z by exact_mod_cast h).trans
      ((lower_integral g).trans j))
  obtain ⟨i,h⟩ := not_forall.mp b
  obtain ⟨x,a,d,q⟩ := isolated_digit c r i (not_le.mp h)
  have f := t.reduce x 2 1 (by rw [a,←smul_sub];exact Submodule.smul_mem _ _ w)
  rw [q,cast_trans,pow_one] at f
  exact u i _ (d.map (PadicInt.toZModPow 2)) f

def twoTerm (p : ℕ) (i j : X _⦋m⦌) : Chains ℤ X m :=
  Finsupp.single i 1 + Finsupp.single j (p:ℤ)

lemma two_term {a : ℤ} {i j : X _⦋m+1⦌} (g : Generator z)
    (v : Precision p z) (u : NoSingle p z) (h : p+1 ≤ supportVolume (ZMod p) z)
    (d : Multiple z (twoTerm p i j) ((p:ℤ)*a)) (e : ¬(p:ℤ) ∣ a) :
    basedMass ⊥ (castTo ℚ_[p] z) = (p:ℝ)+1 := by
  refine le_antisymm ?_ (obstruction g v u h)
  have t : Multiple z (twoTerm p i j) ((p:ℤ)^1*a) := by rwa [pow_one]
  apply (t.denominator e).trans
  let s : Fin 2 → X _⦋m+1⦌ := ![i,j]
  let x : Fin 2 → ℚ_[p] := ![1,(p:ℚ_[p])]
  have q : castTo ℚ_[p] (twoTerm p i j) = pack s x := by
    simp [pack,Fin.sum_univ_two,s,x,twoTerm,castTo]
  rw [q,pow_one]
  apply (mul_le_mul_of_nonneg_left (pack_mass s x) (Nat.cast_nonneg _)).trans
  simp [Fin.sum_univ_two,x,Padic.norm_p,mul_add,mul_inv_cancel₀
    (show (p:ℝ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)]

end Degree

end CapVolume
