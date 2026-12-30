module
public import Proofs.Raj.Fibers

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {K : Set Torus} {L : AddSubgroup Torus} {q r n m : ℕ}

def arc (K : Set Torus) (q : ℕ) := ⋃ k, (freq q) '' chart K k

lemma arc_mble (hc : IsClosed K) (q : ℕ) : MeasurableSet (arc K q) := by
  refine MeasurableSet.iUnion fun n => measurable_sigmaCompact (IsSigmaCompact.image (freq_cont _) ?_)
  simpa using sc_chart (n:=n) hc isClosed_univ

lemma descend (hc : IsClosed K) (hi : IndependentMod L (fun x : K => x.val))
    (hq : 0 < q) (a : Word) :
    ∃ g : Torus → ℂ, Measurable g ∧ ∀ n (z : Y n), z ∈ chart K n → g (freq q z) = amplify a z := by
  have H (t : Torus) : ∃ c : ℂ, (t ∉ arc K q → c = 0) ∧
      ∀ n (z : Y n), z ∈ chart K n → freq q z = t → c = amplify a z := by
    by_cases h : t ∈ arc K q
    · obtain ⟨k,x,hx,rfl⟩ := Set.mem_iUnion.mp h
      refine ⟨amplify a x,fun hh => (hh (Set.mem_iUnion.mpr ⟨k,x,hx,rfl⟩)).elim,?_⟩
      intro n y hy he
      obtain ⟨σ,hσ⟩ := permutes hi hq hq hx hy (by rw [he,sub_self]; exact L.zero_mem)
      apply Fintype.prod_equiv σ
      intro i
      rw [(hσ i).1]
    exact ⟨0,fun _ => rfl,fun n z hz he => (h (Set.mem_iUnion.mpr ⟨n,z,hz,he⟩)).elim⟩
  choose g hg hg' using H
  refine ⟨g,?_,fun n z hz => hg' _ n z hz rfl⟩
  apply measurable_of_isClosed
  intro F hF
  have eq : g ⁻¹' F = ((arc K q)ᶜ ∩ {t | (0:ℂ) ∈ F}) ∪
      ⋃ k, freq q '' (chart K k ∩ amplify a ⁻¹' F) := by
    ext t
    constructor
    · intro h
      by_cases ht : t ∈ arc K q
      · obtain ⟨k,x,hx,rfl⟩ := Set.mem_iUnion.mp ht
        exact Or.inr (Set.mem_iUnion.mpr ⟨k,x,⟨hx,by change amplify a x ∈ F; rw [← hg' _ k x hx rfl]; exact h⟩,rfl⟩)
      exact Or.inl ⟨ht,(hg t ht) ▸ (show g t ∈ F from h)⟩
    · rintro (⟨h,h'⟩ | he)
      · exact Set.mem_preimage.mpr ((hg t h).symm ▸ (show (0:ℂ) ∈ F from h'))
      obtain ⟨k,x,⟨hx,hx'⟩,rfl⟩ := Set.mem_iUnion.mp he
      exact Set.mem_preimage.mpr ((hg' _ k x hx rfl).symm ▸ (show amplify a x ∈ F from hx'))
  rw [eq]
  refine MeasurableSet.union ((arc_mble hc q).compl.inter (by by_cases h : (0:ℂ) ∈ F <;> simp [h])) ?_
  exact MeasurableSet.iUnion fun k => measurable_sigmaCompact
    ((sc_chart hc (hF.preimage (amp_cont a))).image (freq_cont q))

end SpectralMultiplicity.Raj
