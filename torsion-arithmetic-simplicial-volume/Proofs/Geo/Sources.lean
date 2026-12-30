module

public import Proofs.Geo.Built

/-! The single-tower conclusions from maps and homological rank growth. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace External

open Degree Profile Spectrum Stable CategoryTheory
variable {Y : SSet.{u}} {Z : SSet.{v}}

variable {ι : Type*} {F : Family.{u} ι m}

lemma tower_rank {b : ℝ} (g : ∀ i, Detects ⊥ (castTo (ZMod p) (F.cycle i)) ∧
    ∃ d ≤ m+1, b * F.degree i ≤ Module.finrank (ZMod p)
      (homology (ZMod p) (⊥ : (F.space i).Subcomplex) d)) : F.Rank p b := by
  intro i
  obtain ⟨v,d,e,u⟩ := g i
  have t := (of_rank (p:=p) (X:=F.space i) (d:=d) le_rfl).rank
    (change_cycle _ (F.generator i).1) v e
  exact ⟨v,d,e,u.trans (Nat.cast_le.mpr t)⟩

lemma sources {a : ℤ} (S : Finset ℕ) (R : ℕ → ℝ)
    (v : F.Unbounded) (u : a ≠ 0) (t : FixedSource F.cycle a)
    (h : ∀ p : ℕ, p.Prime → p ∉ S → ¬(p:ℤ) ∣ a)
    (g : ∀ p : ℕ, ∀ [Fact p.Prime], p ∈ S → ∀ i,
      Detects ⊥ (castTo (ZMod p) (F.cycle i)) ∧
      ∃ d ≤ m+1, R p * F.degree i ≤ Module.finrank (ZMod p)
        (homology (ZMod p) (⊥ : (F.space i).Subcomplex) d)) :
    ∀ p : ℕ, ∀ [Fact p.Prime],
      F.weight ℚ = 0 ∧ F.volume ℚ_[p] = 0 ∧
      (p ∉ S → F.weight (ZMod p) = 0 ∧ F.volume ℤ_[p] = 0) ∧
      (p ∈ S → R p ≤ F.weight (ZMod p) ∧ F.weight (ZMod p) ≤ F.volume ℤ_[p]) := by
  intro p _
  obtain ⟨C,_,w⟩ := fixed_cost t
  obtain ⟨b,e,j⟩ := tower_zero (p:=p) v u (C:=C) w
  obtain ⟨i,_⟩ := v 0
  let _ : Nonempty ι := ⟨i⟩
  exact ⟨b,e,fun l => j (h p Fact.out l),fun l => tower_lower (tower_rank (g p l))⟩

end External

end CapVolume
