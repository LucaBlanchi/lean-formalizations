module

public import Proofs.Geo.Depth

/-! Quantitative upper bounds at prime divisors of the degree. -/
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

variable {z y : Chains ℤ X m} {a : ℤ}

lemma inverse_norm (u : ¬(p:ℤ) ∣ a) : ‖(((p:ℤ)^k*a:ℤ):ℚ_[p])⁻¹‖ = (p:ℝ)^k := by
  have g : (a:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp u
  have f : ‖(a:ℤ_[p])‖ = 1 := BoundaryMinors.unit_norm (by rwa [map_intCast])
  rw [PadicInt.norm_intCast_eq_padic_norm] at f
  push_cast
  rw [norm_inv,norm_mul,norm_pow,Padic.norm_p,f,mul_one,inv_pow,inv_inv]

lemma field_cost (y : Chains ℤ X m) :
    relMass ⊥ (castTo ℚ_[p] y) ≤ y.support.card := by
  rw [←cast_trans (embed p),embed_mass]
  apply (integral_cost _).trans
  apply Nat.cast_le.mpr
  simpa only [one_smul] using card_le_card (scale_support (1:ℤ_[p]) y)

lemma scale_cost (b : ℚ_[p]) (c : Chains ℚ_[p] X m) :
    relMass ⊥ (b • c) ≤ ‖b‖ * relMass ⊥ c := by
  rw [empty_mass,empty_mass,mul_sum]
  simp only [Finsupp.smul_apply,smul_eq_mul,norm_mul]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro i hi
  by_contra e
  exact Finsupp.mem_support_iff.mp hi (by simp [Finsupp.notMem_support_iff.mp e])

lemma Multiple.denominator (h : Multiple z y ((p:ℤ)^k*a)) (u : ¬(p:ℤ) ∣ a) :
    basedMass ⊥ (castTo ℚ_[p] z) ≤ (p:ℝ)^k * relMass ⊥ (castTo ℚ_[p] y) := by
  have f : ((↑((p:ℤ)^k*a)):ℚ_[p]) ≠ 0 := by
    exact Int.cast_ne_zero.mpr (mul_ne_zero
      (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
      (fun r => u (by rw [r];exact dvd_zero _)))
  refine (upper (h.scale _ (inv_mul_cancel₀ f))).trans ((scale_cost _ _).trans ?_)
  rw [inverse_norm u]

end Degree

end CapVolume
