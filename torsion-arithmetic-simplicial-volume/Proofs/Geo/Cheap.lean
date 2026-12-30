module

public import Proofs.Geo.Prescribe

/-! A p-adic cycle below p+1 has at most one nonintegral coefficient. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

open Spectrum BoundaryMinors

lemma small_others (c : Chains ℚ_[p] X m) (t : relMass ⊥ c < (p:ℝ)+1)
    (i : c.support) (h : 1 < ‖c i‖) :
    ‖c i‖ = (p:ℝ) ∧ ∀ j, j ≠ i.val → ‖c j‖ < 1 := by
  have b := large_norm _ h
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have l : (0:ℝ) < p := by linarith
  rw [empty_mass] at t
  constructor
  · have r : ‖c i‖ < (p:ℝ)+1 :=
      (single_le_sum (f:=fun i => ‖c i‖) (fun _ _ => norm_nonneg _) i.property).trans_lt t
    refine le_antisymm ?_ b
    by_contra! e
    have d : 1 < ‖(p:ℚ_[p]) * c i‖ := by
      rw [norm_mul,Padic.norm_p,lt_inv_mul_iff₀ l,mul_one]
      exact e
    have f := large_norm _ d
    rw [norm_mul,Padic.norm_p,le_inv_mul_iff₀ l] at f
    nlinarith
  intro j hj
  by_cases e : j ∈ c.support
  · have a : ∑ k ∈ ({j,i.val} : Finset _), ‖c k‖ ≤ ∑ k ∈ c.support, ‖c k‖ :=
      sum_le_sum_of_subset_of_nonneg (insert_subset e (singleton_subset_iff.mpr i.property))
        (fun _ _ _ => norm_nonneg _)
    rw [sum_pair hj] at a
    linarith
  rw [Finsupp.notMem_support_iff.mp e,norm_zero]
  exact zero_lt_one

lemma isolated_digit (c : Chains ℚ_[p] X m) (t : relMass ⊥ c < (p:ℝ)+1)
    (i : c.support) (h : 1 < ‖c i‖) :
    ∃ x : Chains ℤ_[p] X m, change (embed p) x = (p:ℚ_[p])^1 • c ∧
      IsUnit (x i) ∧ change (PadicInt.toZModPow 2) x =
        Finsupp.single i.val (PadicInt.toZModPow 2 (x i)) := by
  obtain ⟨r,l⟩ := small_others c t i h
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨x,e⟩ := integral_chain p 1 c (fun j => by
    rw [pow_one]
    by_cases q : j.val = i.val
    · rw [q,r]
    exact (l _ q).le.trans hp.le)
  have f (j : X _⦋m⦌) : ‖x j‖ = (p:ℝ)⁻¹ * ‖c j‖ := by
    have q : (x j:ℚ_[p]) = (p:ℚ_[p])^1 * c j := DFunLike.congr_fun e j
    rw [PadicInt.norm_def,q,pow_one,norm_mul,Padic.norm_p]
  refine ⟨x,e,PadicInt.isUnit_iff.mpr ?_,?_⟩
  · rw [f,r,inv_mul_cancel₀ (by linarith)]
  ext j
  by_cases q : j = i.val
  · simp [q]
  rw [Finsupp.single_eq_of_ne q,change_apply]
  apply small_norm 1
  rw [f,Int.natCast_one,zpow_neg,zpow_one]
  simpa using mul_lt_mul_of_pos_left (l _ q) (by positivity : 0 < (p:ℝ)⁻¹)

end Degree

end CapVolume
