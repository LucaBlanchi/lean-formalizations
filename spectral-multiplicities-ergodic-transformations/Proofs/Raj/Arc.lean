module
public import Proofs.Raj.Diagonal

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

def off (K : Set Torus) (q : ℕ) := arc K q \ {0}

lemma off_meas (hc : IsClosed K) (q : ℕ) : MeasurableSet (off K q) :=
  (arc_mble hc q).diff (measurableSet_singleton _)

lemma separates (hi : IndependentMod L (fun x : K => x.val))
    (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r) : Disjoint (off K q) (off K r) := by
  apply Set.disjoint_left.mpr
  rintro t ⟨ht,ht'⟩ ⟨ht2,_⟩
  obtain ⟨n,x,hx,rfl⟩ := Set.mem_iUnion.mp ht
  obtain ⟨m,y,hy,he⟩ := Set.mem_iUnion.mp ht2
  obtain ⟨σ,hσ⟩ := permutes hi hq hr hx hy (by rw [he,sub_self]; exact L.zero_mem)
  cases n with
  | zero => exact ht' (by simp [freq])
  | succ n => exact hne (hσ 0).2

lemma nz (hi : IndependentMod L (fun x : K => x.val))
    (hq : 0 < q) {x : Y (n+1)} (hx : x ∈ chart K (n+1)) :
    freq q x ≠ 0 := by
  intro he
  let y : Y 0 := Fin.elim0
  have hy : y ∈ chart K 0 := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨σ,_⟩ := permutes hi hq hq hx hy (by simp [he,show freq q y = 0 by simp [freq]])
  exact Fin.elim0 (σ 0)

lemma haar_null (hc : IsClosed K) (hi : IndependentMod L (fun x : K => x.val))
    (hq : 0 < q) : haar (off K q) = 0 := by
  let A (i : ℕ) := off K ((i+1)*q)
  have pd : Pairwise (Disjoint on A) := by
    intro i j hij
    exact separates hi (by positivity) (by positivity)
      (fun he => hij (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hq he)))
  have le (i : ℕ) : haar (off K q) ≤ haar (A i) := by
    have mp := measurePreserving_zsmul haar (show ((i+1:ℕ):ℤ) ≠ 0 by positivity)
    rw [← mp.measure_preimage (off_meas hc ((i+1)*q)).nullMeasurableSet]
    apply measure_mono
    rintro t ⟨ht,ht'⟩
    obtain ⟨n,x,hx,rfl⟩ := Set.mem_iUnion.mp ht
    have eq : ((i+1:ℕ):ℤ) • freq q x = freq ((i+1)*q) x := by rw [natCast_zsmul,freq,freq,mul_smul]
    change _ • freq q x ∈ off K ((i+1)*q)
    rw [eq]
    refine ⟨Set.mem_iUnion.mpr ⟨n,x,hx,rfl⟩,?_⟩
    cases n with
    | zero => exact (ht' (by simp [freq])).elim
    | succ n => exact nz hi (by positivity) hx
  by_contra hn
  have he : ∞ ≤ haar (⋃ i, A i) := by
    rw [measure_iUnion pd (fun _ => off_meas hc _),← ENNReal.tsum_const_eq_top_of_ne_zero (α:=ℕ) hn]
    exact ENNReal.tsum_le_tsum le
  exact (measure_ne_top haar _) (top_unique he)

end SpectralMultiplicity.Raj
