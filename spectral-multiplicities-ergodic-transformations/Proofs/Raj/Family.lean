module
public import Proofs.Raj.Parts
public import Proofs.Raj.Partitions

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
variable {K : Set Torus} {L : AddSubgroup Torus} {q r n : ℕ}
    {u : Word → Lp ℂ 2 (chaos ρ q)}
lemma one_model [NullSingletonClass ρ] (hK : ∀ᵐ x ∂ρ, x ∈ K) (hc : IsClosed K)
    (hi : IndependentMod L (fun x : K => x.val)) (h : Law ρ μ)
    (hq : 0 < q) : SimpleAt μ (invariant h) q (chaos ρ q) (off K q) := by
  obtain ⟨u,hu⟩ := series hK hc hi hq
  obtain ⟨U,hU,H⟩ := conjugacy hu h
  have hc' : U (ContinuousMap.toLp 2 μ ℂ 1) =ᵐ[chaos ρ q] atom := by
    have eq : wave ρ μ one = ContinuousMap.toLp 2 μ ℂ 1 := by simp [wave,vec,poly,value]
    rw [← eq,hU]
    exact constant_image hu hK hi hq
  refine ⟨inferInstance,mass_zero hK hi hq,?_,off_meas hc q,fun h => h.2 rfl,
    haar_null hc hi hq,?_,U,expectation hK hi hq U hc',?_⟩
  · by_contra! hne
    have he : ∀ᵐ t ∂chaos ρ q, t = 0 := ae_iff.mpr (nonpos_iff_eq_zero.mp hne)
    obtain ⟨z,hz,hz'⟩ := ((pull he 1).and (typical hK 1)).exists
    exact nz (n:=0) hi hq hz' hz
  · have H' := concentrated hK hc q
    rw [residual,ae_restrict_iff' (measurableSet_singleton _).compl] at H'
    exact ae_iff.mp (show ∀ᵐ t ∂chaos ρ q, t ∈ insert 0 (off K q) by
      filter_upwards [H'] with t ht using or_iff_not_imp_left.mpr ht)
  · intro n f
    change ∀ᵐ t ∂chaos ρ q, U (Lp.compMeasurePreserving _ (invariant h (n*q)) f) t = _
    rw [H]
    exact mul_ae n (U f)

lemma family (L : AddSubgroup Torus) [Countable L] :
    ∃ μ τ B, IsFamily L μ τ B ∧ ∀ i, HasLayout (μ i) := by
  obtain ⟨K,ρ,hc,hρ,hk,hi,hd⟩ := independent L
  have : NullSingletonClass ρ := diffuse hd
  obtain ⟨P,hP,hsep⟩ := pieces hc.isClosed hk
  let σ := fun i => normalize ρ (P i)
  have he (i : ℕ) := normalized hd (hP i).1.isClosed (hP i).2.2
  have hσ (i : ℕ) : IsProbabilityMeasure (σ i) := (he i).1
  choose μ hμ law using fun i => has_law (σ i)
  refine ⟨μ,fun i => chaos (σ i),fun i => off (P i),⟨?_,?_⟩,?_⟩
  · intro i
    have : NullSingletonClass (σ i) := diffuse (he i).2.2
    have hj := inherit_indep hi (hP i).2.1
    have hm := mixing (he i).2.1 (hP i).1.isClosed hj (he i).2.2 (law i)
    exact ⟨hμ i,law_diffuse (law i) hm,invariant (law i),hm,fun q hq =>
      one_model (he i).2.1 (hP i).1.isClosed hj (law i) hq⟩
  · intro i j q r hq hr s hs t ht he
    obtain ⟨eq,eq',x,hx,hx'⟩ := separated hi (hP i).2.1 (hP j).2.1 hq hr hs ht he
    exact ⟨Classical.byContradiction fun hn => Set.disjoint_left.mp (hsep hn) hx hx',eq,eq'⟩
  intro i
  have : NullSingletonClass (σ i) := diffuse (he i).2.2
  exact partition (law i) (he i).2.2 (mixing (he i).2.1 (hP i).1.isClosed
    (inherit_indep hi (hP i).2.1) (he i).2.2 (law i))

end SpectralMultiplicity.Raj
