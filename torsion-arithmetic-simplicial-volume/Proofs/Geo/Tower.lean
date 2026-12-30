module

public import Proofs.Geo.Family
public import Proofs.Geo.FrontBound

/-! Stable weightless and p-adic volumes for towers with maps of fixed degree. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Stable

open Degree Profile Spectrum

variable {ι : Type*} {F : Family ι m} {a : ℤ} {b C : ℝ}

lemma field_bound {K : Type*} [Field K] {z : Chains ℤ X m}
    (h : RelativeCycle ⊥ z) (v : Detects ⊥ (castTo K z)) (l : d ≤ m) :
    Module.finrank K (Cohomology K X d) ≤ supportVolume K z := by
  obtain ⟨c,e,t⟩ := minimum (R:=K) h
  rw [←t,Front.cap_dimension _ _ (change_cycle _ h) v d l,
    ←cap_congr ⊥ c _ ((Submodule.Quotient.eq _).mpr e.2) d l]
  have u := bound ⊥ c e.1 (d%2)
  exact (single_le_sum (f:=fun i => Module.finrank K (cap ⊥ c i).range)
    (fun _ _ => Nat.zero_le _) (show d ∈ degrees m (d%2) by simp [degrees,l])).trans u

lemma tower_lower [Nonempty ι] (g : F.Rank p b) :
    b ≤ F.weight (ZMod p) ∧ F.weight (ZMod p) ≤ F.volume ℤ_[p] := by
  refine ⟨le_normalized _ ?_,normalized_mono _ (fun _ => Nat.cast_nonneg _) ?_⟩
  · intro i
    obtain ⟨e,d,l,h⟩ := g i
    exact (le_div_iff₀ (Nat.cast_pos.mpr (F.positive i))).mpr
      (h.trans (Nat.cast_le.mpr (field_bound (F.generator i).1 e l)))
  exact fun i => lower_integral (F.generator i)

lemma tower_zero (v : F.Unbounded) (u : a ≠ 0) (t : F.Fixed a C) :
    F.weight ℚ = 0 ∧ F.volume ℚ_[p] = 0 ∧
    (¬(p:ℤ) ∣ a → F.weight (ZMod p) = 0 ∧ F.volume ℤ_[p] = 0) := by
  have g : (a:ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr u
  choose y h l using t
  have e (i : ι) := (card_mass (y i)).trans (l i)
  refine ⟨vanish v (fun _ => Nat.cast_nonneg _) (C:=C) ?_,
    vanish v (fun i => volume_nonneg (F.generator i).1) (C:=‖(a:ℚ_[p])⁻¹‖ * C) ?_,fun j => ?_⟩
  · intro i
    exact (Nat.cast_le.mpr ((h i).card _ (inv_mul_cancel₀ (Int.cast_ne_zero.mpr u)))).trans (e i)
  · intro i
    refine (upper ((h i).scale _ (inv_mul_cancel₀ g))).trans ((scale_cost _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((field_cost _).trans (e i)) (norm_nonneg _)
  exact ⟨vanish v (fun _ => Nat.cast_nonneg _) fun i =>
    (Nat.cast_le.mpr ((h i).good j).1).trans (e i),vanish v
    (fun i => volume_nonneg (F.generator i).1) fun i => ((h i).good j).2.1.trans (e i)⟩

end Stable

end CapVolume
