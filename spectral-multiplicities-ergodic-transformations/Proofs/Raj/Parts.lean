module
public import Proofs.Raj.System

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
variable {K K₁ K₂ : Set Torus} {L : AddSubgroup Torus} {q r n : ℕ}

lemma separated (hi : IndependentMod L (fun x : K => x.val))
    (h₁ : K₁ ⊆ K) (h₂ : K₂ ⊆ K) (hq : 0 < q) (hr : 0 < r)
    {s t : Torus} (hs : s ∈ off K₁ q) (ht : t ∈ off K₂ r) (he : s - t ∈ L) :
    q = r ∧ s = t ∧ (K₁ ∩ K₂).Nonempty := by
  obtain ⟨⟨k,x,hx,rfl⟩,hne⟩ := And.intro (Set.mem_iUnion.mp hs.1) hs.2
  obtain ⟨m,y,hy,rfl⟩ := Set.mem_iUnion.mp ht.1
  obtain ⟨σ,hσ⟩ := permutes hi hq hr (x:=x) (y:=y)
    ⟨fun i => h₁ (hx.1 i),hx.2⟩ ⟨fun i => h₂ (hy.1 i),hy.2⟩ he
  cases k with
  | zero => exact (hne (by simp [freq])).elim
  | succ k =>
    have eq := (hσ 0).2
    refine ⟨eq,?_,⟨(x 0).1,hx.1 0,?_⟩⟩
    · rw [freq,freq,eq]
      congr 1
      exact Fintype.sum_equiv σ _ _ fun i => by rw [(hσ i).1]
    rw [(hσ 0).1]; exact hy.1 _

lemma inherit_indep (hi : IndependentMod L (fun x : K => x.val)) (h : K₁ ⊆ K) :
    IndependentMod L (fun x : K₁ => x.val) := by
  intro c hc
  let e : K₁ ↪ K := Set.embeddingOfSubset _ _ h
  have H : evaluate (fun x : K => x.val) (c.embDomain e) =
      evaluate (fun x : K₁ => x.val) c := by
    simp [evaluate,Finsupp.liftAddHom_apply,Finsupp.sum_embDomain,e]
    rfl
  have H' := hi (c.embDomain e) (H ▸ hc)
  exact (Finsupp.embDomain_injective e) (by rw [H',Finsupp.embDomain_zero])

def normalize (ρ : Measure Torus) (K : Set Torus) := (ρ K)⁻¹ • ρ.restrict K
lemma normalized (hd : Fades ρ) (hc : IsClosed K) (h : 0 < ρ K) :
    IsProbabilityMeasure (normalize ρ K) ∧ (∀ᵐ x ∂normalize ρ K, x ∈ K) ∧
    Fades (normalize ρ K) := by
  refine ⟨⟨?_⟩,ae_smul_measure (ae_restrict_mem hc.measurableSet) _,?_⟩
  · rw [normalize,Measure.smul_apply,smul_eq_mul,restrict_apply_univ,ENNReal.inv_mul_cancel h.ne'
      (measure_ne_top ρ K)]
  · have H := (tendsto_zero_iff_norm_tendsto_zero.mpr (restrict hd hc.measurableSet)).const_smul
      ((ρ K)⁻¹).toReal
    rw [smul_zero] at H
    exact tendsto_zero_iff_norm_tendsto_zero.mp (H.congr fun n => (integral_smul_measure _ _).symm)

end SpectralMultiplicity.Raj
