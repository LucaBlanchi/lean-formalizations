module

public import AiMath.QuantumGSWCore
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open BackgroundGSW
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def finiteSigning (b : ι → Bool) : ι → ℝ := fun i => if b i then 1 else -1

 theorem finiteSigning_injective : Function.Injective (finiteSigning (ι := ι)) := by
  intro a b hab
  funext i
  have hi := congrFun hab i
  cases ha : a i <;> cases hb : b i <;> simp_all [finiteSigning] <;> norm_num at *

 theorem rademacher_mem_range {x : ι → ℝ} (hx : IsRademacherVec x) :
    ∃ b : ι → Bool, finiteSigning b=x := by
  classical
  refine ⟨fun i => decide (x i=1),?_⟩
  funext i
  rcases hx i with h | h <;> norm_num [finiteSigning,h]

/-- An arbitrary supported sign law is a genuinely finite distribution. -/
 theorem signPMF_sum (p : PMF (ι → ℝ))
    (hp : ∀ x ∈ p.support,IsRademacherVec x) :
    ∑ b : ι → Bool,p (finiteSigning b)=1 := by
  classical
  have hs : ∑' x,p x=∑ x ∈ Finset.univ.image (finiteSigning (ι := ι)),p x := by
    apply tsum_eq_sum
    intro x hx
    by_contra hn
    obtain ⟨b,hb⟩ := rademacher_mem_range (hp x hn)
    exact hx (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,hb⟩)
  rw [Finset.sum_image (fun _ _ _ _ h => finiteSigning_injective h)] at hs
  rw [p.tsum_coe] at hs
  exact hs.symm

 theorem signPMF_real_sum (p : PMF (ι → ℝ))
    (hp : ∀ x ∈ p.support,IsRademacherVec x) :
    ∑ b : ι → Bool,(p (finiteSigning b)).toReal=1 := by
  have h := congrArg ENNReal.toReal (signPMF_sum p hp)
  rw [ENNReal.toReal_sum (fun b _ => p.apply_ne_top _)] at h
  simpa using h

/-- Bochner integrals reduce to a finite weighted sum, with no numerical approximation. -/
 theorem signPMF_integral (p : PMF (ι → ℝ))
    (hp : ∀ x ∈ p.support,IsRademacherVec x)
    (f : (ι → ℝ) → ℝ) (hf : Integrable f p.toMeasure) :
    ∫ x,f x ∂p.toMeasure=∑ b : ι → Bool,(p (finiteSigning b)).toReal*f (finiteSigning b) := by
  classical
  rw [PMF.integral_eq_tsum p f hf]
  have hs : ∑' x,(p x).toReal • f x=
      ∑ x ∈ Finset.univ.image (finiteSigning (ι := ι)),(p x).toReal • f x := by
    apply tsum_eq_sum
    intro x hx
    have hz : p x=0 := by
      by_contra hn
      obtain ⟨b,hb⟩ := rademacher_mem_range (hp x hn)
      exact hx (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,hb⟩)
    simp [hz]
  rw [hs,Finset.sum_image (fun _ _ _ _ h => finiteSigning_injective h)]
  rfl

/-- Continuous polynomial tests are integrable under every supported sign law.
The compact-support argument is adapted from the upstream GSW core. -/
 theorem signPMF_integrable (p : PMF (ι → ℝ))
    (hp : ∀ x ∈ p.support,IsRademacherVec x)
    (f : (ι → ℝ) → ℝ) (hf : Continuous f) : Integrable f p.toMeasure := by
  let K : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι => Set.Icc (-1:ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hz : p.toMeasure Kᶜ=0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff _ hK.isClosed.measurableSet.compl,
      Set.disjoint_compl_right_iff_subset]
    exact fun x hx i _ => by rcases hp x hx i with h | h <;> simp [h]
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact (MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_iff.mpr hz).mono fun x hx => hC x hx) : MemLp f 1 p.toMeasure).integrable le_rfl

#print axioms signPMF_integral
end AiMath.Quantum
