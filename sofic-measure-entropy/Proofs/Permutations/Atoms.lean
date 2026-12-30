module
public import Proofs.Permutations.Windows

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names
open MeasureTheory Topology
variable {G A : Type} {B : ℕ → Type} {π : ∀ p : ℕ, A → B p}
  [TopologicalSpace A]

variable [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace (G → A)]

lemma approximation
    (hc : ∀ p, IsClopen {z : A × A | π p z.1 = π p z.2})
    (F : Finset G) (p : ℕ) {I : Type} [Fintype I] (z : I → G → A)
    (hz : ∀ x, ∃! i, agrees π F p x (z i))
    (f : C(G → A,ℝ)) {ε : ℝ} (hf : ∀ x y, agrees π F p x y → ‖f x - f y‖ ≤ ε)
    (μ : Measure (G → A)) [IsProbabilityMeasure μ] :
    dist (∫ x, f x ∂μ) (∑ i, μ.real {x | agrees π F p x (z i)} * f (z i)) ≤ ε := by
  let C (i) := {x | agrees π F p x (z i)}
  have hm (i) : MeasurableSet (C i) := (class_clopen hc F p (z i)).isOpen.measurableSet
  let g (i) := (C i).indicator (fun _ => f (z i))
  have hi (i) (_ : i ∈ (univ : Finset I)) : Integrable (g i) μ :=
    (integrable_const _).indicator (hm i)
  have he : (∫ x, ∑ i, g i x ∂μ) = ∑ i, μ.real (C i) * f (z i) := by
    rw [integral_finsetSum univ hi]
    exact sum_congr rfl fun i _ => integral_indicator_const _ (hm i)
  have hb (x) : ‖f x - ∑ i, g i x‖ ≤ ε := by
    obtain ⟨i,hx,hu⟩ := hz x
    rw [sum_eq_single i]
    · rw [show g i x = f (z i) from Set.indicator_of_mem (show x ∈ C i from hx) _]
      exact hf _ _ hx
    · exact fun j _ hji => Set.indicator_of_notMem (show x ∉ C j from fun hj => hji (hu j hj)) _
    · simp
  rw [← he,dist_eq_norm,← integral_sub
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_finsetSum _ hi)]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x - ∑ i, g i x)
    (Filter.Eventually.of_forall hb)

end Names

end SoficEntropy.Permutations
