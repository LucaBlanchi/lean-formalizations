module

public import Proofs.Geo.Penalty

/-! Class volumes expressed without a choice of quotient representative. -/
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

def basedMass {K : Type*} [CommRing K] [Norm K] (A : X.Subcomplex) (z : Chains K X m) :=
  sInf (Set.ofPred fun r : ℝ => ∃ c : Chains K X m, RelativeCycle A c ∧
    c-z ∈ relations K A m ∧ relMass A c = r)

lemma based_eq {K : Type*} [CommRing K] [Norm K] (α : homology K A m)
    (z : Chains K X m) (e : (relations K A m).mkQ z = α.val) :
    basedMass A z = classVolume A α := by
  unfold basedMass classVolume
  rw [←e]
  congr 1
  ext x
  simp only [Set.mem_ofPred]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ =>
    (Submodule.Quotient.eq _).symm

variable {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ} {z : Chains ℤ_[p] X m}

lemma interval (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ) :
    min (basedMass A z) ((freeCount B m ε:ℝ) + multiplicity A m * ((p:ℝ)-2+(p:ℝ)⁻¹)) ≤
      basedMass A (change (embed p) z) ∧ basedMass A (change (embed p) z) ≤ basedMass A z := by
  rw [based_eq (integralClass _ z u) _ rfl,based_eq (orientationClass _ z u) _ rfl]
  exact field_interval u v ε

lemma deep_lower (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ)
    (g : ∀ i, 0 < exponents r t m ε i ∧
      freeCount B m ε + Fintype.card (Factors r m ε) ≤ p^(exponents r t m ε i)) :
    (freeCount B m ε:ℝ) + Fintype.card (Factors r m ε) ≤ basedMass A (change (embed p) z) := by
  rw [based_eq (orientationClass _ z u) _ rfl]
  exact deep_volume u v ε g

end Profile

end CapVolume
