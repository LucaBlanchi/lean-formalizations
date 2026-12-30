module

public import Proofs.Geo.Balance
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Accounting for coefficients of largest norm. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

def Peaks (a : I → ℤ) (h ν : ℕ) :=
  0 < h → ν ≤ (univ.filter (fun i => a i = h)).card

lemma Peaks.excess {a : I → ℤ} {ν : ℕ} (u : Peaks a h ν) (g : ℤ → ℝ)
    (e : ∀ i, 0 ≤ g i) (f : h = 0 → g 0 = 0) :
    ν * g h ≤ ∑ i, g (a i) := by
  by_cases d : h = 0
  · rw [d,Nat.cast_zero,f d,mul_zero]
    exact sum_nonneg fun _ _ => e _
  let s := univ.filter (fun i => a i = h)
  calc
    _ ≤ (s.card:ℝ) * g h := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (u (Nat.pos_of_ne_zero d))) (e _)
    _ = ∑ i ∈ s, g (a i) := by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_congr rfl fun i hi => congrArg g (mem_filter.mp hi).2.symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => e _)

lemma power_cutoff (q : ℝ) (hq : 2 ≤ q) (i : ℤ) : (cutoff 1 i:ℝ) ≤ q^i := by
  rcases lt_or_ge i 0 with u|u
  · rw [show cutoff 1 i = 0 by unfold cutoff;omega,Nat.cast_zero]
    have := zero_lt_two.trans_le hq
    positivity
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le u
  rw [show cutoff 1 n = 1+n by unfold cutoff;omega,zpow_natCast]
  push_cast
  have v := one_add_mul_le_pow (show (-2:ℝ) ≤ q-1 by linarith) n
  rw [show (1:ℝ) + (q-1) = q by ring] at v
  exact le_trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (by linarith))) v

lemma power_paid (q : ℝ) (hq : 2 ≤ q) (i : ℤ) : paid q i ≤ q^i := by
  rcases le_or_gt i 0 with u|u
  · rw [paid,ite_eq_left u]
  apply le_trans _ (power_cutoff q hq i)
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le u.le
  rw [paid_nat,show cutoff 1 n = 1+n by unfold cutoff;omega]
  push_cast
  have := zero_lt_two.trans_le hq
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (by simp [this.le]))

variable {a : I → ℤ} {T : J → ℕ} {b ν : ℕ}

lemma costs (g : ProfileIneq a b T h) (t : Peaks a h ν) (q : ℝ) (hq : 2 ≤ q) :
    ((b:ℝ) + deepCount T h + ν*(q^h - h - 1) ≤ ∑ i, q^(a i)) ∧
    ((b:ℝ) + ∑ j, (1 - (q^(T j - h))⁻¹)) + ν*(q^h - 1 - h*(1-q⁻¹)) ≤ ∑ i, q^(a i) ∧
    (0 < h → ν * q^h ≤ ∑ i, q^(a i)) := by
  have hp := zero_lt_two.trans_le hq
  refine ⟨?_,?_,?_⟩
  · have u := t.excess (fun i => q^i - (cutoff 1 i:ℝ))
      (fun i => sub_nonneg.mpr (power_cutoff q hq i)) (by simp [cutoff])
    rw [sum_sub_distrib,zpow_natCast,show cutoff 1 h = h+1 by unfold cutoff;omega,
      Nat.cast_add,Nat.cast_one] at u
    linarith [g.first]
  · have u := t.excess (fun i => q^i - paid q i)
      (fun i => sub_nonneg.mpr (power_paid q hq i)) (by simp [paid])
    rw [sum_sub_distrib,zpow_natCast,paid_nat] at u
    linarith [g.weighted q (by linarith)]
  intro h'
  have w := t.excess (fun i => q^i) (fun _ => by positivity) (fun r => (h'.ne' r).elim)
  rwa [zpow_natCast] at w

end Profile

end CapVolume
