module

public import Proofs.Geo.Integral

/-! A nonintegral representative pays a uniform extra cost. -/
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

lemma penalty (q : ℝ) (hq : 2 ≤ q) (h : ℕ) (u : 0 < h) :
    q - 2 + q⁻¹ ≤ q^h - 1 - h*(1-q⁻¹) := by
  induction h, u using Nat.le_induction with
  | base => simp;linarith
  | succ n _ ih =>
    rw [pow_succ,Nat.cast_succ]
    have v := one_le_pow₀ (show 1 ≤ q by linarith) (n:=n)
    have w := mul_le_mul_of_nonneg_left hq (zero_le_one.trans v)
    have d : 0 ≤ q⁻¹ := inv_nonneg.mpr (by linarith)
    linarith

lemma field_interval {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ} {z : Chains ℤ_[p] X m}
    (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ) :
    min (classVolume A (integralClass A z u))
      ((freeCount B m ε:ℝ) + multiplicity A m * ((p:ℝ)-2+(p:ℝ)⁻¹)) ≤
      classVolume A (orientationClass A z u) ∧
    classVolume A (orientationClass A z u) ≤ classVolume A (integralClass A z u) := by
  refine ⟨orientation_lower u ?_,field_le u⟩
  intro c w e
  obtain ⟨a,h,q,d⟩ := cost_exists c
  by_cases k : h = 0
  · subst h;exact min_le_of_left_le (denominator_zero u w q d)
  have f := (torsion_bound u v ε w e q d).2.1
  apply min_le_of_right_le
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left
    (penalty _ hp h (Nat.pos_of_ne_zero k)) (Nat.cast_nonneg _))) f
  apply le_add_of_nonneg_right
  exact sum_nonneg fun _ _ => sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (one_le_pow₀ (show (1:ℝ) ≤ p by linarith)))

end Profile

end CapVolume
