module

public import Proofs.PowerMmse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

omit [DecidableEq ι] in
theorem compact_iid {R : ℝ≥0} (hm : ∀ᵐ x ∂μ, x ≤ R)
    {G : (ι → ℝ≥0) → ℝ} (hc : Continuous G) :
    Integrable G (Measure.pi (fun _ : ι => μ)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ι → ℝ≥0)) (b:=fun _ => R)).exists_bound_of_continuousOn
    hc.continuousOn
  have hh : ∀ᵐ x ∂Measure.pi (fun _ : ι => μ), ∀ i, x i ≤ R :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hm
  exact Integrable.of_bound hc.aestronglyMeasurable C (hh.mono fun x hx => hC x ⟨fun i => (x i).2,hx⟩)

def twoPower (a c : ℝ≥0) (v : Bits ι) : ι → ℝ≥0 := fun j => if v j then c else a

theorem tensor_mean {a c : ℝ≥0} (hp : Density p)
    {G : (ι → ℝ≥0) → ℝ} (hc : Continuous G)
    (hfix : ∀ s w, Integrable (fun x => G (resample s x w)) (Measure.pi (fun _ : ι => μ)))
    (hu : ∀ i w, 0 ≤ ∫ x, G (update w i x) -
      (p*G (update w i c)+(1-p)*G (update w i a)) ∂μ) :
    E p (fun v => G (twoPower a c v)) ≤ ∫ x, G x ∂Measure.pi (fun _ : ι => μ) := by
  let ν := Measure.pi (fun _ : ι => μ)
  let H (s : Finset ι) (v : Bits ι) (x : ι → ℝ≥0) := G (resample s x (twoPower a c v))
  let J (s : Finset ι) (v : Bits ι) := ∫ x, H s v x ∂ν
  have hC (s : Finset ι) (v) : Continuous (H s v) := by
    apply hc.comp
    refine continuous_pi fun i => ?_
    by_cases hi : i∈s
    · simp [resample,hi];exact continuous_const
    simp [resample,hi];exact continuous_apply i
  have hi (s) (v) : Integrable (H s v) ν := hfix _ _
  have he (s : Finset ι) : E p (J s) ≤ E p (J ∅) := by
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | @insert i s hni ih =>
      apply le_trans _ ih
      rw [←E_smooth p i (J (insert i s))]
      refine E_mono hp fun v => ?_
      let f := H (insert i s) (update v i true)
      let g := H (insert i s) (update v i false)
      let T (x) := H s v x - (p*f x+(1-p)*g x)
      have ht : Continuous T :=
        (hC _ _).sub ((continuous_const.mul (hC _ _)).add (continuous_const.mul (hC _ _)))
      have ht' : 0 ≤ ∫ x, T x ∂ν := by
        apply integral_update_pos i _ ht ((hi _ _).sub (((hi _ _).const_mul p).add ((hi _ _).const_mul (1-p))))
        intro w
        let z := resample s w (twoPower a c v)
        have h1 (x) : resample s (update w i x) (twoPower a c v) = update z i x := by
          ext j;by_cases hj : j=i
          · subst j;simp [resample,hni]
          simp [z,resample,hj]
        have h2 (x) (d : Bool) : resample (insert i s) (update w i x) (twoPower a c (update v i d)) =
            update z i (if d then c else a) := by
          ext j;by_cases hj : j=i
          · subst j;simp [resample,twoPower]
          simp [z,resample,twoPower,hj]
        simpa only [T,H,f,g,h1,h2,ite_true,Bool.false_eq_true,ite_false] using hu i z
      have hf : Integrable f ν := hi _ _
      have hg : Integrable g ν := hi _ _
      unfold T at ht'
      rw [integral_sub (g:=fun x => p*f x+(1-p)*g x) (hi s v) (Integrable.add (hf.const_mul p) (hg.const_mul (1-p))),
        integral_add (hf.const_mul p) (hg.const_mul (1-p)),integral_const_mul,integral_const_mul] at ht'
      exact sub_nonneg.mp ht'
  have hu' (x : ι → ℝ≥0) (v) : resample univ x (twoPower a c v)=twoPower a c v := by
    ext;simp [resample]
  have hz (x : ι → ℝ≥0) (v) : resample ∅ x (twoPower a c v)=x := by ext;simp [resample]
  simpa [J,H,hu',hz,E_const,ν] using he univ

theorem tensor_bound {R a c : ℝ≥0} (hm : ∀ᵐ x ∂μ, x ≤ R) (hp : Density p)
    {G : (ι → ℝ≥0) → ℝ} (hc : Continuous G)
    (hu : ∀ i w, 0 ≤ ∫ x, G (update w i x) -
      (p*G (update w i c)+(1-p)*G (update w i a)) ∂μ) :
    E p (fun v => G (twoPower a c v)) ≤ ∫ x, G x ∂Measure.pi (fun _ : ι => μ) := by
  apply tensor_mean hp hc _ hu
  intro s w
  apply compact_iid hm
  apply hc.comp
  refine continuous_pi fun i => ?_
  by_cases hi : i∈s
  · simp [resample,hi];exact continuous_const
  simp [resample,hi];exact continuous_apply i

end ManovaMoments
