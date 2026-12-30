module

public import Proofs.Geo.Reduction
public import Proofs.Geo.Count

/-! Coefficient ideals after clearing a common denominator. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

def cutoff (l : ℕ) (a : ℤ) := ((l:ℤ)+a).toNat

lemma clear_coeff (p h : ℕ) [Fact p.Prime] (x : ℚ_[p]) (b : ‖x‖ ≤ (p:ℝ)^h) :
    ‖(p:ℚ_[p])^h * x‖ ≤ 1 := by
  have hp := (Fact.out : p.Prime).pos
  rw [norm_mul,norm_pow,Padic.norm_p,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  exact b

lemma integral_chain (p h : ℕ) [Fact p.Prime] (c : Chains ℚ_[p] X m)
    (b : ∀ i : c.support, ‖c i‖ ≤ (p:ℝ)^h) :
    ∃ x : Chains ℤ_[p] X m, change PadicInt.Coe.ringHom x = (p:ℚ_[p])^h • c := by
  let f (z : ℚ_[p]) : ℤ_[p] := if u : ‖z‖ ≤ (p:ℝ)^h then ⟨_,clear_coeff p h z u⟩ else 0
  have g : f 0 = 0 := by
    apply PadicInt.coe_eq_zero.mp
    simp [f]
  refine ⟨c.mapRange f g,?_⟩
  ext i
  have e : ‖c i‖ ≤ (p:ℝ)^h := by
    by_cases q : i ∈ c.support
    · exact b ⟨i,q⟩
    rw [Finsupp.notMem_support_iff.mp q,norm_zero]
    positivity
  change ((f (c i) : ℤ_[p]) : ℚ_[p]) = _
  rw [show f (c i) = _ from dite_eq_left e]
  rfl

lemma exact_cutoff (x : ℤ_[p]) (y : ℚ_[p]) (a : ℤ)
    (e : (x:ℚ_[p]) = (p:ℚ_[p])^h * y) (t : ‖y‖ = (p:ℝ)^a) (l : ℕ) :
    PadicInt.toZModPow (h+l) x * (p:Mod p (h+l))^(cutoff l a) = 0 := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have g : (0:ℝ) < p := zero_lt_one.trans_le hp
  rw [←map_natCast (PadicInt.toZModPow (h+l)) p,←map_pow,←map_mul,
    ←RingHom.mem_ker,PadicInt.ker_toZModPow,←PadicInt.norm_le_pow_iff_mem_span_pow]
  rw [norm_mul,norm_pow,PadicInt.norm_p,PadicInt.norm_def,e,norm_mul,norm_pow,Padic.norm_p,t,
    inv_pow,inv_pow,←zpow_natCast,←zpow_natCast,←zpow_neg,←zpow_neg,
    ←zpow_add₀ g.ne',←zpow_add₀ g.ne']
  apply zpow_le_zpow_right₀ hp
  unfold cutoff
  omega

end Profile

end CapVolume
