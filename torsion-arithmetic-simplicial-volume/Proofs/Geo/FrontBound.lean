module

public import Proofs.Geo.Suffix

/-! The support and logarithmic bounds in Proposition 4.1. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Front

open BoundaryMinors

open Profile Module

variable {z : Chains ℤ X m}

lemma power (hz : RelativeCycle A z) (u : Detects A z) (p : d+1 ≤ m) :
    Finite (Tor X (d+1)) ∧ Nat.card (Tor X (d+1)) ≤ slots (d+1)^z.support.card := by
  obtain ⟨T,B,e⟩ := incidence (rational z).support d
  obtain ⟨n,s,c,h,a,w⟩ := pick_minor B
  obtain ⟨f,t⟩ := torsion_card hz u p e s c h w
  refine ⟨f,t.trans (Nat.pow_le_pow_right (by unfold slots; omega) ?_)⟩
  simpa [same_support] using a

lemma logarithm (hz : RelativeCycle A z) (u : Detects A z) (v : Detects A (rational z))
    (p : d+1 ≤ m) (a : 1 < slots (d+1)) :
    (suffix X m (d+1) : ℝ) + Real.logb (slots (d+1)) (Nat.card (Tor X (d+1))) ≤
      z.support.card := by
  obtain ⟨f,n,g,b⟩ := joint hz u v p
  have t : 0 < Nat.card (Tor X (d+1)) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨0,1,one_ne_zero,smul_zero _⟩⟩,f⟩
  have l : 1 < (slots (d+1):ℝ) := by exact_mod_cast a
  have h := Real.logb_le_logb_of_le l (show 0 < (Nat.card (Tor X (d+1)):ℝ) by exact_mod_cast t)
    (show (Nat.card (Tor X (d+1)):ℝ) ≤ (slots (d+1):ℝ)^n by exact_mod_cast g)
  rw [Real.logb_pow,Real.logb_self_eq_one l,mul_one] at h
  exact (add_le_add le_rfl h).trans (by exact_mod_cast b)

end Front

end CapVolume
