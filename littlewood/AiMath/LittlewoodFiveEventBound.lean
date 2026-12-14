module

public import OdlyzkoPoonen.Probability.UniformAverage

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen
open scoped Classical

/-- Bonferroni with one exact cancellation. The special intersection A∩B
has the same probability as C; all nine other pairs remain in the error. -/
theorem five_event_cancellation_bound {α : Type*} [Fintype α]
    (A B C D E : α → Prop)
    (hc : uniformProbability C=uniformProbability (fun w => A w ∧ B w)) :
    |uniformProbability (fun w => A w ∨ B w ∨ C w ∨ D w ∨ E w)-
      (uniformProbability A+uniformProbability B+uniformProbability D+uniformProbability E)|≤
      uniformProbability (fun w => A w ∧ C w)+uniformProbability (fun w => A w ∧ D w)+
      uniformProbability (fun w => A w ∧ E w)+uniformProbability (fun w => B w ∧ C w)+
      uniformProbability (fun w => B w ∧ D w)+uniformProbability (fun w => B w ∧ E w)+
      uniformProbability (fun w => C w ∧ D w)+uniformProbability (fun w => C w ∧ E w)+
      uniformProbability (fun w => D w ∧ E w) := by
  let I := fun (F : α → Prop) (w : α) => if F w then (1:ℝ) else 0
  let U := fun w => A w ∨ B w ∨ C w ∨ D w ∨ E w
  let P := fun w => I A w+I B w+I D w+I E w
  let R := fun w => I (fun w => A w ∧ C w) w+I (fun w => A w ∧ D w) w+
    I (fun w => A w ∧ E w) w+I (fun w => B w ∧ C w) w+
    I (fun w => B w ∧ D w) w+I (fun w => B w ∧ E w) w+
    I (fun w => C w ∧ D w) w+I (fun w => C w ∧ E w) w+I (fun w => D w ∧ E w) w
  have hu : ∀ w,I U w-P w≤I C w-I (fun w => A w ∧ B w) w := by
    intro w
    by_cases ha : A w <;> by_cases hb : B w <;> by_cases hc : C w <;>
      by_cases hd : D w <;> by_cases he : E w <;> norm_num [I,U,P,ha,hb,hc,hd,he]
  have hl : ∀ w,-R w+(I C w-I (fun w => A w ∧ B w) w)≤I U w-P w := by
    intro w
    by_cases ha : A w <;> by_cases hb : B w <;> by_cases hc : C w <;>
      by_cases hd : D w <;> by_cases he : E w <;> norm_num [I,U,P,R,ha,hb,hc,hd,he]
  have havgadd (f g : α → ℝ) : uniformAverage (fun w => f w+g w)=uniformAverage f+uniformAverage g := by
    unfold uniformAverage
    rw [Finset.sum_add_distrib,add_div]
  have havgsub (f g : α → ℝ) : uniformAverage (fun w => f w-g w)=uniformAverage f-uniformAverage g := by
    unfold uniformAverage
    rw [Finset.sum_sub_distrib,sub_div]
  have havgneg (f : α → ℝ) : uniformAverage (fun w => -f w)= -uniformAverage f := by
    unfold uniformAverage
    rw [Finset.sum_neg_distrib,neg_div]
  have hupper := uniformAverage_mono hu
  have hlower := uniformAverage_mono hl
  simp only [P,R,havgadd,havgsub,havgneg] at hupper hlower
  simp_rw [uniformProbability_eq_average_indicator] at hc
  change uniformAverage (I C)=uniformAverage (I (fun w => A w ∧ B w)) at hc
  simp_rw [uniformProbability_eq_average_indicator]
  change |uniformAverage (I U)-(_+_+_+_)|≤_
  apply abs_le.mpr
  constructor <;> linarith

#print axioms five_event_cancellation_bound
end AiMath.Littlewood
