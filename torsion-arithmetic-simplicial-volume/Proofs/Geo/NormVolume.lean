module

public import Proofs.Geo.SupportVolume
public import Proofs.Geo.FundMass

/-! Mass of merged chains and infima over fundamental classes. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

open Spectrum

variable {K : Type*} [NormedCommRing K] {z : Chains ℤ X m}

lemma empty_mass (c : Chains K X m) :
    relMass ⊥ c = ∑ j ∈ c.support, ‖c j‖ := by
  rw [relMass,relativeSupport,filter_true_of_mem]
  intro j _
  exact Set.notMem_empty j

lemma pack_mass (s : I → X _⦋m⦌) (x : I → K) :
    relMass ⊥ (pack s x) ≤ ∑ i, ‖x i‖ := by
  rw [empty_mass]
  let S := (pack s x).support
  calc
    _ ≤ ∑ j ∈ S, ∑ i, ‖Finsupp.single (s i) (x i) j‖ := by
      exact sum_le_sum fun j _ => by rw [pack,Finsupp.finsetSum_apply];exact norm_sum_le _ _
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      by_cases h : s i ∈ S
      · rw [sum_eq_single_of_mem _ h,Finsupp.single_eq_same]
        intro y _ e
        simp [Finsupp.single_eq_of_ne e]
      rw [sum_eq_zero]
      · exact norm_nonneg _
      intro y hy
      simp [Finsupp.single_eq_of_ne (show y ≠ s i from fun q => h (q ▸ hy))]

lemma upper {c : Chains K X m} (h : Represents z c) :
    basedMass ⊥ (castTo K z) ≤ relMass ⊥ c := by
  unfold basedMass
  refine csInf_le ?_ ⟨c,h.1,h.2,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨x,_,_,rfl⟩
  exact sum_nonneg fun _ _ => norm_nonneg _

lemma lower {b : ℝ} (u : RelativeCycle ⊥ z)
    (h : ∀ c : Chains K X m, Represents z c → b ≤ relMass ⊥ c) :
    b ≤ basedMass ⊥ (castTo K z) := by
  have v := represent_self (R:=K) u
  unfold basedMass
  refine le_csInf ⟨_,_,v.1,v.2,rfl⟩ ?_
  rintro _ ⟨c,t,g,rfl⟩
  exact h c ⟨t,g⟩

variable {z : Chains ℤ X (m+1)} {b : ℝ} {S : Type} [NormedCommRing S]

lemma Test.lower (w : Test z) (u : RelativeCycle ⊥ z) (g : Generates (castTo S z))
    (h : BoundaryMinors.Lower (incidence X m) w.weight S b) :
    b ≤ basedMass ⊥ (castTo S z) := by
  apply Degree.lower u
  intro c t
  obtain ⟨s,x,e,f⟩ := enumerate c rfl
  have q := h s x ((w.criterion g s x).mpr (e.symm ▸ t))
  rw [empty_mass]
  exact q.trans_eq (f norm)

lemma Test.optimum (w : Test z) (u : RelativeCycle ⊥ z) (g : Generates (castTo S z))
    (h : BoundaryMinors.Optimum (incidence X m) w.weight S b) :
    basedMass ⊥ (castTo S z) = b ∧
      ∃ c : Chains S X (m+1), Represents z c ∧ relMass ⊥ c = b := by
  obtain ⟨l,I,_,s,x,f,h⟩ := h
  have t := (w.criterion g s x).mp f
  have r := w.lower u g l
  have e := (pack_mass s x).trans_eq h
  exact ⟨le_antisymm ((upper t).trans e) r,_,t,le_antisymm e (r.trans (upper t))⟩

end Degree

end CapVolume
