module

public import Proofs.Geo.Torsion

/-! Cleansing relative representatives and passing to the class seminorm. -/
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

def orientationClass (A : X.Subcomplex) (z : Chains ℤ_[p] X m) (u : Oriented A z) :
    homology ℚ_[p] A m :=
  ⟨(relations ℚ_[p] A m).mkQ (change (embed p) z),
    Submodule.mem_map.mpr ⟨_,(mem_cycles A _).mpr (change_cycle (embed p) u.1),rfl⟩⟩

def clean (A : X.Subcomplex) (c : Chains R X m) := c.filter (fun x => x ∉ A.obj _)

lemma is_clean (A : X.Subcomplex) (c : Chains R X m) : Reduced A (clean A c) := by
  intro i hi
  rw [clean,Finsupp.support_filter] at hi
  exact (mem_filter.mp hi).2

lemma clean_rel (A : X.Subcomplex) (c : Chains R X m) : c - clean A c ∈ relations R A m := by
  apply Submodule.mem_sup_left
  nth_rw 1 [←Finsupp.sum_single (c-clean A c)]
  refine Submodule.sum_mem _ (fun x hx => ?_)
  have hx' : x ∈ A.obj _ := by
    by_contra ht
    exact Finsupp.mem_support_iff.mp hx (by simp [clean,ht])
  have hs : Finsupp.single x (1:R) ∈ subchains R A m :=
    Submodule.subset_span ⟨x,hx',rfl⟩
  simpa using Submodule.smul_mem (subchains R A m) ((c-clean A c) x) hs

lemma clean_mass [Norm R] (A : X.Subcomplex) (c : Chains R X m) :
    relMass A (clean A c) = relMass A c := by
  rw [relMass,relativeSupport,filter_true_of_mem (is_clean _ _)]
  rw [clean,Finsupp.support_filter,relMass,relativeSupport]
  apply sum_congr rfl
  intro x hx
  simp [(mem_filter.mp hx).2]

variable {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ} {z : Chains ℤ_[p] X m}

lemma orientation_lower (u : Oriented A z) {w : ℝ} (g : ∀ c : Chains ℚ_[p] X m,
    Represents A z c → Reduced A c → w ≤ relMass A c) :
    w ≤ classVolume A (orientationClass A z u) := by
  let α := orientationClass A z u
  refine le_csInf ⟨_,representative A α,(represents A α).1,(represents A α).2,rfl⟩ ?_
  rintro _ ⟨c,_,e,rfl⟩
  rw [←clean_mass]
  apply g _ _ (is_clean _ _)
  have f : c - change (embed p) z ∈ relations ℚ_[p] A m := (Submodule.Quotient.eq _).mp e
  simpa [Represents] using (relations ℚ_[p] A m).sub_mem f (clean_rel A c)

lemma deep_volume (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ)
    (g : ∀ i, 0 < exponents r t m ε i ∧
      freeCount B m ε + Fintype.card (Factors r m ε) ≤ p^(exponents r t m ε i)) :
    (freeCount B m ε:ℝ) + Fintype.card (Factors r m ε) ≤ classVolume A (orientationClass A z u) := by
  apply orientation_lower u
  intro c w e
  obtain ⟨a,h,q,d⟩ := cost_exists c
  exact deep p (by unfold multiplicity;split <;> decide) (torsion_bound u v ε w e q d) g

end Profile

end CapVolume
