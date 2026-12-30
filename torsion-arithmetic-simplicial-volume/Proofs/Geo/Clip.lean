module

public import Proofs.Geo.Weights

/-! Evaluating layers on the two kinds of summands in the torsion profile. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

def paid (q : ℝ) (a : ℤ) := if a ≤ 0 then q^a else 1 + (a:ℝ)*(1-q⁻¹)

lemma paid_nat (q : ℝ) (h : ℕ) : paid q h = 1 + (h:ℝ)*(1-q⁻¹) := by
  by_cases e : h = 0
  · simp [paid,e]
  simp [paid,e]

lemma W_cut (q : ℝ) (hq : 0 < q) (n : ℕ) (a : ℤ) (e : 0 ≤ (n:ℤ)+a) :
    W q⁻¹ n (fun i => (cutoff i a:ℝ)) 1 = paid q a := by
  induction n generalizing a with
  | zero =>
    have t : 0 ≤ a := by omega
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le t
    rw [W,paid_nat]
    simp [cutoff];ring
  | succ n ih =>
    rw [W,show (fun i : ℕ => (cutoff (i+1) a:ℝ)) = fun i => (cutoff i (a+1):ℝ) from by
      funext i;congr 1;unfold cutoff;omega,ih _ (by omega)]
    by_cases h : a < 0
    · have u : a+1 ≤ 0 := by omega
      have g : cutoff 1 a = 0 := by unfold cutoff;omega
      rw [g,paid,paid,ite_eq_left u,ite_eq_left h.le,zpow_add₀ hq.ne',zpow_one]
      push_cast;field_simp;ring
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h)
    rw [show (i:ℤ)+1 = ↑(i+1:ℕ) by simp,paid_nat,paid_nat]
    have t : cutoff 1 (i:ℤ) = i+1 := by unfold cutoff;omega
    rw [t];push_cast;ring

lemma W_min (q : ℝ) (hq : 0 < q) (n i : ℕ) (e : i ≤ n) :
    W q⁻¹ n (fun l => (min l i : ℕ)) 0 = 1 - (q^i)⁻¹ := by
  have t := W_add q⁻¹ n (fun l => (min l i : ℕ)) (fun l => (cutoff l (-(i:ℤ)):ℝ)) 0 1
  have v : (fun l => (↑(min l i : ℕ):ℝ) + cutoff l (-(i:ℤ))) = fun l : ℕ => (l:ℝ)*1+0 := by
    funext l;rw [mul_one,add_zero,←Nat.cast_add];congr 1;unfold cutoff;omega
  rw [v,zero_add,W_line,W_cut _ hq _ _ (by omega),paid,ite_eq_left (by omega),zpow_neg,
    zpow_natCast] at t
  linarith

end Profile

end CapVolume
