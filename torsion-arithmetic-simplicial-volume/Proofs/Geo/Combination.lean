module

public import Proofs.Geo.Bezout

/-! Combining map degrees by finite integral linear combinations. -/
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

omit [Fintype I] in
lemma combine {z : Chains ℤ X m} {S : Finset I} {d : I → ℤ}
    (a : I → ℤ) (y : I → Chains ℤ X m)
    (e : ∑ i ∈ S, a i * d i = 1) (h : ∀ i, Multiple z (y i) (d i)) :
    Degree.Represents z (∑ i ∈ S, a i • y i) := by
  constructor
  · rw [←mem_cycles]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ ((mem_cycles _ _).mpr (h i).1))
  have g : ∑ i ∈ S, a i • (y i - d i • z) ∈ relations ℤ ⊥ m :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (h i).2)
  simpa only [smul_sub,smul_smul,sum_sub_distrib,←sum_smul,e,one_smul,cast_self] using g

omit [Fintype I] in
lemma combine_cost {z : Chains ℤ X m} {S : Finset I} {d : I → ℤ}
    (a : I → ℤ) (y : I → Chains ℤ X m)
    (e : ∑ i ∈ S, a i * d i = 1) (h : ∀ i, Multiple z (y i) (d i))
    (l : ∀ i, mass (y i) ≤ b) :
    basedMass ⊥ z ≤ (∑ i ∈ S, ‖a i‖) * b := by
  apply (mass_attain (combine a y e h)).trans
  apply (mass_sum _ _).trans
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    rw [mass_smul]
    exact mul_le_mul_of_nonneg_left (l i) (norm_nonneg _)

lemma largest (D d : I → ℕ) :
    ∃ p : Nat.Primes, ∀ q : Nat.Primes, growth D d q ≤ growth D d p := by
  let T := Set.range (fun p : Nat.Primes => retain D p)
  let U := (Set.toFinite T).toFinset
  have v : ∀ s, s ∈ U ↔ s ∈ T := fun s => Set.Finite.mem_toFinset _
  have g : U.Nonempty := ⟨_,(v _).mpr ⟨⟨2,Nat.prime_two⟩,rfl⟩⟩
  obtain ⟨S,u,h⟩ := exists_max_image U (fun s : Finset I => ∏ i ∈ s, (d i + 1)) g
  obtain ⟨p,rfl⟩ := (v _).mp u
  exact ⟨p,fun q => h _ ((v _).mpr ⟨q,rfl⟩)⟩

end Stable

end CapVolume
