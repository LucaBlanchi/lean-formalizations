module

public import Proofs.Geo.Threshold
public import Proofs.Geo.Scale

/-! Finiteness of the exceptional primes from a single minimal-support multiple. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

open BoundaryMinors

variable {z : Chains ℤ X (m+1)}

lemma optimal_multiple (g : Generator z) :
    ∃ (y : Chains ℤ X (m+1)) (a : ℤ),
      a ≠ 0 ∧ Multiple z y a ∧ y.support.card = supportVolume ℚ z := by
  obtain ⟨w⟩ := generator_test g
  obtain ⟨s,x,h⟩ := w.present (R:=ℚ) g.1
  obtain ⟨n,u,v,e,t⟩ := coordinates x
  have f (i : Fin n) : RelativeCycle ⊥ (pack s (v i)) := by
    refine (packed _ _).mpr (fun j => ?_)
    exact t (fun k => incidence X m (s k) j) (h.1 j) i
  choose a d using fun i => g.2.1 _ (f i)
  have ex : ∃ i, a i ≠ 0 := by
    by_contra! r
    have q (i : Fin n) : ∑ j, v i j * w.weight (s j) = 0 := by
      have j : pack s (v i) ∈ relations ℤ ⊥ (m+1) := by simpa [r] using d i
      have c := w.vanishes _ j
      rw [w.pack_apply] at c
      simpa using c
    have b := h.2
    simp_rw [←e,sum_mul] at b
    rw [sum_comm] at b
    simp_rw [mul_assoc,←mul_sum] at b
    have q' (i : Fin n) : ∑ j, (v i j:ℚ) * w.weight (s j) = 0 := by exact_mod_cast q i
    simp [q'] at b
  obtain ⟨i,j⟩ := ex
  have l : Multiple z (pack s (v i)) (a i) := ⟨f i,d i⟩
  refine ⟨_,_,j,l,le_antisymm ?_ (l.card _ (inv_mul_cancel₀ (Int.cast_ne_zero.mpr j)))⟩
  simpa using pack_count s (v i)

def Agreement (p : ℕ) [Fact p.Prime] (z : Chains ℤ X m) :=
  supportVolume (ZMod p) z = supportVolume ℚ z ∧
  basedMass ⊥ (castTo ℤ_[p] z) = (supportVolume ℚ z:ℝ) ∧
  basedMass ⊥ (castTo ℚ_[p] z) = (supportVolume ℚ z:ℝ)

lemma good_prime (dim : 2 ≤ m+1) (g : Generator z)
    {y : Chains ℤ X (m+1)} {a : ℤ} (h : Multiple z y a)
    (s : y.support.card = supportVolume ℚ z) (u : ¬(p:ℤ) ∣ a)
    (v : threshold (m+1) (supportVolume ℚ z - 1) < (p:ℤ)) : Agreement p z := by
  obtain ⟨i,j,k⟩ := h.good u
  rw [s] at i j k
  obtain ⟨b,c,d⟩ := (compare_classes dim g).1 v
  exact ⟨le_antisymm i b,le_antisymm j c,le_antisymm k d⟩

lemma eventually_agree (dim : 2 ≤ m+1) (g : Generator z) :
    ∃ b : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], b < p → Agreement p z := by
  obtain ⟨y,a,t,h,s⟩ := optimal_multiple g
  refine ⟨max a.natAbs (threshold (m+1) (supportVolume ℚ z - 1)).toNat,?_⟩
  intro p _ v
  refine good_prime dim g h s ?_ (by omega)
  intro w
  have d := Int.natAbs_le_of_dvd_ne_zero w t
  omega

end Degree

end CapVolume
