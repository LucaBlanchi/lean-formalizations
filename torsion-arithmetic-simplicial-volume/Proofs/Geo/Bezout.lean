module

public import Proofs.Geo.Tower

/-! Degree arithmetic for the products of cyclic covers. -/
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

/-- Retain the factors where p divides the fixed degree. -/
def retain (D : I → ℕ) (p : ℕ) : Finset I := univ.filter (fun i => p ∣ D i)

def omitDegree (D : I → ℕ) (p : ℕ) := ∏ i ∈ (retain D p)ᶜ, D i

def scale (d : I → ℕ) := ∏ i, (d i + 1)

def growth (D d : I → ℕ) (p : ℕ) := ∏ i ∈ retain D p, (d i + 1)

def Common (D : I → ℕ) := ∃ p : ℕ, p.Prime ∧ ∀ i, p ∣ D i

omit [Fact p.Prime] in
lemma avoid (D : I → ℕ) (h : p.Prime) : ¬p ∣ omitDegree D p := by
  intro t
  obtain ⟨i,u,v⟩ := (h.prime.dvd_finsetProd_iff D).mp t
  exact mem_compl.mp u (mem_filter.mpr ⟨mem_univ _,v⟩)

lemma bezout (D : I → ℕ) :
    ∃ (S : Finset Nat.Primes) (a : Nat.Primes → ℤ),
      ∑ p ∈ S, a p * (omitDegree D p : ℤ) = 1 := by
  let f (p : Nat.Primes) := (omitDegree D p:ℤ)
  let M := Submodule.span ℤ (Set.range f)
  let b := Submodule.IsPrincipal.generator M
  have g (p : Nat.Primes) : b ∣ f p :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp (Submodule.subset_span ⟨p,rfl⟩)
  have e : b.natAbs = 1 := by
    by_contra v
    obtain ⟨p,h,t⟩ := Nat.exists_prime_and_dvd v
    exact avoid D h (t.trans (by simpa [f] using Int.natAbs_dvd_natAbs.mpr (g ⟨p,h⟩)))
  have l : (1:ℤ) ∈ (Finsupp.linearCombination ℤ f).range := by
    rw [Finsupp.range_linearCombination]
    apply (Submodule.IsPrincipal.mem_iff_generator_dvd M).mpr
    change b ∣ 1
    rcases Int.natAbs_eq_iff.mp e with r|r <;> simp [r]
  obtain ⟨a,r⟩ := l
  exact ⟨a.support,a,r⟩

end Stable

end CapVolume
