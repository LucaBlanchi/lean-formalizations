module
public import Proofs.Permutations.Atoms

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names
open MeasureTheory Topology
variable {G A : Type} {B : ℕ → Type} {π : ∀ p : ℕ, A → B p}
  [TopologicalSpace A]

variable [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace (G → A)]
variable [∀ p, Fintype (B p)]
theorem law_test {I : Type*} (l : Filter I)
    (μ : Measure (G → A)) [IsProbabilityMeasure μ]
    (ν : I → Measure (G → A)) [∀ i, IsProbabilityMeasure (ν i)]
    (hn : ∀ p q, p ≤ q → ∀ x y, π q x = π q y → π p x = π p y)
    (hs : ∀ x y, (∀ p, π p x = π p y) → x = y)
    (hc : ∀ p, IsClopen {z : A × A | π p z.1 = π p z.2}) :
    (∀ f : C(G → A,ℝ), Tendsto (fun i => ∫ x, f x ∂ν i) l (𝓝 (∫ x, f x ∂μ))) ↔
    ∀ (F : Finset G) (p : ℕ) (y : G → A),
      Tendsto (fun i => (ν i).real {x | agrees π F p x y}) l (𝓝 (μ.real {x | agrees π F p x y})) := by
  constructor
  · intro h F p y
    have cl := class_clopen hc F p y
    let C := {x | agrees π F p x y}
    have hd := h ⟨C.indicator (fun _ => 1), cl.continuous_indicator continuous_const⟩
    change Tendsto (fun i => ∫ x, C.indicator (fun _ => (1:ℝ)) x ∂ν i) l
        (𝓝 (∫ x, C.indicator (fun _ => (1:ℝ)) x ∂μ)) at hd
    have he (m : Measure (G → A)) : (∫ x, C.indicator (fun _ => (1:ℝ)) x ∂m) = m.real C := by
      rw [integral_indicator_const 1 (show MeasurableSet C from cl.isOpen.measurableSet),smul_eq_mul,mul_one]
    simp only [he] at hd
    exact hd
  intro h f
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨F,p,hf⟩ := oscillation (G := G) hn hs hc f (show 0 < ε/3 by positivity)
  let code := fun x : G → A => fun g : F => π p (x g)
  let J := Set.range code
  let z : J → G → A := fun j => j.property.choose
  have eq (x : G → A) (j : J) : agrees π F p x (z j) ↔ code x = j.val := by
    have hj : code (z j) = j.val := j.property.choose_spec
    rw [← hj]
    exact ⟨fun g => funext (fun t => g _ t.property),fun e t ht => congrFun e ⟨t,ht⟩⟩
  have hz (x : G → A) : ∃! j, agrees π F p x (z j) :=
    ⟨⟨code x,x,rfl⟩,(eq _ _).mpr rfl,fun j hj => Subtype.ext ((eq _ _).mp hj).symm⟩
  let L (m : Measure (G → A)) := ∑ j : J, m.real {x | agrees π F p x (z j)} * f (z j)
  have hl : Tendsto (fun i => L (ν i)) l (𝓝 (L μ)) :=
    tendsto_finsetSum _ fun j _ => (h F p (z j)).mul_const _
  filter_upwards [Metric.tendsto_nhds.mp hl (ε/3) (by positivity)] with i hi
  refine lt_of_le_of_lt (dist_triangle4 _ (L (ν i)) (L μ) _) ?_
  have h₁ := approximation hc F p z hz f hf (ν i)
  have h₂ := approximation hc F p z hz f hf μ
  rw [dist_comm] at h₂
  unfold L at *
  linarith

end Names

end SoficEntropy.Permutations
