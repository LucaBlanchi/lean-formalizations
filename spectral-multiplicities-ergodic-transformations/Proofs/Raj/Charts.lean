module
public import Proofs.Raj.Sym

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
variable {K : Set Torus} {q n m : ℕ}
abbrev Y (k : ℕ) := Fin k → Z
def base (ρ : Measure Torus) (k : ℕ) := Measure.pi (fun _ : Fin k => sym ρ)
instance base_prob (k : ℕ) : IsProbabilityMeasure (base ρ k) := by unfold base; infer_instance

def chart (K : Set Torus) (n : ℕ) : Set (Y n) :=
  {z | (∀ i, (z i).1 ∈ K) ∧ Injective (fun i => (z i).1)}

def freq (q : ℕ) (z : Y n) : Torus := q • ∑ i, angle (z i)
def amplify (a : Word) (z : Y n) : ℂ := ∏ i, a.poly (angle (z i))

@[fun_prop] lemma freq_cont (q : ℕ) : Continuous (freq q : Y n → Torus) := by unfold freq; fun_prop
@[fun_prop] lemma amp_cont (a : Word) : Continuous (amplify a : Y n → ℂ) := by unfold amplify; fun_prop

lemma typical [NullSingletonClass ρ] (h : ∀ᵐ x ∂ρ, x ∈ K) (n : ℕ) :
    ∀ᵐ z ∂base ρ n, z ∈ chart K n := by
  let X (i : Fin n) (z : Y n) := z i
  have mp (i : Fin n) : MeasurePreserving (X i) (base ρ n) (sym ρ) :=
    measurePreserving_eval _ i
  have ind : ProbabilityTheory.iIndepFun X (base ρ n) :=
    ProbabilityTheory.iIndepFun_pi (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have both : ∀ᵐ z ∂(sym ρ).prod (sym ρ), z.1.1 ≠ z.2.1 :=
    (ae_prod_iff_ae_ae (isOpen_ne_fun (by fun_prop) (by fun_prop)).measurableSet).mpr
      (ae_of_all _ fun x => sym_ae ((ρ.ae_ne x.1).mono fun _ h => Ne.symm h))
  have aux (i j : Fin n) : ∀ᵐ z ∂base ρ n, (z i).1 = (z j).1 → i = j := by
    by_cases hij : i = j
    · simp [hij]
    have w : MeasurePreserving (fun z => (X i z,X j z)) (base ρ n) ((sym ρ).prod (sym ρ)) :=
      ⟨(mp i).measurable.prodMk (mp j).measurable,by
        rw [(ind.indepFun hij).map_prod_eq_prod_map_map (mp i).measurable.aemeasurable
          (mp j).measurable.aemeasurable,(mp i).map_eq,(mp j).map_eq]⟩
    exact (w.quasiMeasurePreserving.ae both).mono (fun _ he e => (he e).elim)
  exact (ae_all_iff.mpr (fun i => (mp i).quasiMeasurePreserving.ae (sym_ae h))).and
    ((ae_all_iff.mpr (fun i => ae_all_iff.mpr (aux i))).mono fun _ hi => @hi)

end SpectralMultiplicity.Raj
