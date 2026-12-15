module

public import Matrices.FibreIntegralTransport
public import Matrices.FinitePiSplit
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace Matrices
open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

theorem fibre_integral_fin {n : ℕ} {X Y : Fin n → Type*}
    [∀ i,MeasurableSpace (X i)] [∀ i,MeasurableSpace (Y i)]
    (μ : ∀ i,Measure (X i)) (ν : ∀ i,Measure (Y i))
    [∀ i,SigmaFinite (μ i)] [∀ i,SigmaFinite (ν i)]
    {S R : ∀ i,Set (X i)} {a : ∀ i,X i → Y i → X i} {D A : Fin n → ℝ≥0∞}
    (h : ∀ i,FibreIntegralBound (μ i) (ν i) (S i) (R i) (a i) (D i) (A i))
    (ha : ∀ i x,Measurable (a i x)) :
    FibreIntegralBound (Measure.pi μ) (Measure.pi ν) (pi univ S) (pi univ R)
      (fun x y i => a i (x i) (y i)) (∏ i,D i) (∏ i,A i) := by
  induction n with
  | zero =>
    intro f C hf hs hc
    let x : ∀ i : Fin 0,X i := fun i => Fin.elim0 i
    have hb := hc x (by intro i;exact Fin.elim0 i)
    have he : f = fun _ => f x := funext fun _ => congrArg f (Subsingleton.elim _ _)
    rw [he] at hb ⊢
    simpa only [Fin.prod_univ_zero,lintegral_const,Measure.pi_empty_univ,mul_one,one_mul] using hb
  | succ n ih =>
    have ht := ih (fun i : Fin n => μ i.succ) (fun i : Fin n => ν i.succ) (fun i : Fin n => h i.succ) (fun i : Fin n => ha i.succ)
    have hp := FibreIntegralBound.prod (μ 0) (Measure.pi (fun i : Fin n => μ i.succ))
      (ν 0) (Measure.pi (fun i : Fin n => ν i.succ)) (h 0) ht (ha 0)
      (fun x => Measurable.of_eval (fun i : Fin n => (ha i.succ (x i)).comp (measurable_pi_apply i)))
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    apply FibreIntegralBound.transport (Measure.pi μ) _ (Measure.pi ν) _
      (finitePiSplit X) (finitePiSplit Y)
      (finitePiSplit_preserving X μ) (finitePiSplit_preserving Y ν) hp
    · intro x
      rw [Set.mem_univ_pi,Set.mem_prod,Set.mem_univ_pi]
      change (∀ i,x i∈S i) ↔ x 0∈S 0 ∧ ∀ i : Fin n,x i.succ∈S i.succ
      exact Fin.forall_fin_succ
    · intro x
      rw [Set.mem_univ_pi,Set.mem_prod,Set.mem_univ_pi]
      change (∀ i,x i∈R i) ↔ x 0∈R 0 ∧ ∀ i : Fin n,x i.succ∈R i.succ
      exact Fin.forall_fin_succ
    · intro x
      exact (ha 0 x.1 |>.comp measurable_fst).prodMk
        (Measurable.of_eval (fun i : Fin n => (ha i.succ (x.2 i)).comp ((measurable_pi_apply i).comp measurable_snd)))
    · intro x y
      rfl
end
end Matrices
