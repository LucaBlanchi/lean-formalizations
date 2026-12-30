module

public import Proofs.Geo.Dimension
public import Proofs.Geo.FundMass

/-! The residual Betti sum and a deep-torsion criterion for the rational p-adic volume. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

def fieldSum (p : ℕ) [Fact p.Prime] (X : SSet.{u}) (m ε : ℕ) :=
  ∑ i ∈ degrees m ε, Module.finrank (ZMod p) (Cohomology (ZMod p) X i)

variable {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ} {z : Chains ℤ_[p] X m}

lemma field_eq (v : Complete p X m B r t) (ε : ℕ) :
    fieldSum p X m ε = freeCount B m ε + Fintype.card (Factors r m ε) := by
  unfold Factors
  rw [fieldSum,sum_subtype (degrees m ε) (p:=(· ∈ degrees m ε)) (fun _ => Iff.rfl),
    Fintype.card_sigma,freeCount,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have g := (degree_mem i).1
  rw [residue_dim (v i (by omega)) (v (i.val+1) (by omega)),Fintype.card_sum,
    Fintype.card_fin,Fintype.card_fin,add_assoc]

lemma residual_lower (u : Oriented A z) (v : Complete p X m B r t) (ε : ℕ)
    (g : ∀ i, freeCount B m ε + Fintype.card (Factors r m ε) ≤ p^(exponents r t m ε i)) :
    (fieldSum p X m ε : ℝ) ≤ basedMass A (change (embed p) z) := by
  rw [field_eq v,Nat.cast_add]
  apply deep_lower u v.reading
  intro i
  refine ⟨?_,g i⟩
  rcases i with ⟨i,j|j⟩
  · have := (degree_mem i).1
    exact (v i (by omega)).1 j
  have := (degree_mem i).1
  exact (v (i.val+1) (by omega)).1 j

end Profile

end CapVolume
