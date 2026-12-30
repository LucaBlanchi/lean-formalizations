module
public import Proofs.Permutations.Empirical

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
theorem good_limit {I : Type*} (l : Filter I)
    (μ : Measure (G → A)) [IsProbabilityMeasure μ]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (φ : ∀ i, W i → G → A)
    (hn : ∀ p q, p ≤ q → ∀ x y, π q x = π q y → π p x = π p y)
    (hs : ∀ x y, (∀ p, π p x = π p y) → x = y)
    (hc : ∀ p, IsClopen {z : A × A | π p z.1 = π p z.2}) :
    (∀ f : C(G → A,ℝ), Tendsto (fun i => ∫ x, f x ∂empirical (φ i)) l (𝓝 (∫ x, f x ∂μ))) ↔
      ∀ t : Test G, ∀ᶠ i in l, Good π μ.real t (φ i) := by
  constructor
  · intro h t
    let code (x : G → A) := fun j : t.win => π t.depth (x j)
    let S := Set.range (fun D : Set (t.win → B t.depth) => code ⁻¹' D)
    have hS : S.Finite := Set.finite_range _
    have hh : ∀ᶠ i in l, ∀ C ∈ S, |freq (φ i) C - μ.real C| ≤ t.tol := by
      refine (eventually_all_finite hS).mpr ?_
      rintro C ⟨D,rfl⟩
      have cl : IsClopen (code ⁻¹' D) := by
        refine saturated (F := t.win) (p := t.depth) hc ?_
        intro x y he
        have eq : code x = code y := funext fun j => he _ j.property
        simp only [Set.mem_preimage,eq]
      let E := code ⁻¹' D
      have hd := h ⟨E.indicator (fun _ => 1), cl.continuous_indicator continuous_const⟩
      have he (m : Measure (G → A)) : (∫ x, E.indicator (fun _ => (1:ℝ)) x ∂m) = m.real E := by
        rw [integral_indicator_const 1 (show MeasurableSet E from cl.isOpen.measurableSet),smul_eq_mul,mul_one]
      change Tendsto (fun i => ∫ x, E.indicator (fun _ => (1:ℝ)) x ∂empirical (φ i)) l
          (𝓝 (∫ x, E.indicator (fun _ => (1:ℝ)) x ∂μ)) at hd
      simp only [he,empirical_value _ (show MeasurableSet E from cl.isOpen.measurableSet)] at hd
      filter_upwards [Metric.tendsto_nhds.mp hd _ t.pos] with i hi
      exact (Real.dist_eq _ _ ▸ hi.le : |freq (φ i) E - μ.real E| ≤ t.tol)
    filter_upwards [hh] with i hi
    intro C hC
    apply hi
    refine ⟨code '' C,?_⟩
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact (hC y x (fun j hj => congrFun he ⟨j,hj⟩)).mp hy
    · exact fun hx => ⟨x,hx,rfl⟩
  intro h
  apply (law_test l μ (fun i => empirical (φ i)) hn hs hc).mpr
  intro F p y
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h ⟨F,p,ε/2,by positivity⟩] with i hi
  rw [Real.dist_eq,empirical_value _ (class_clopen hc F p y).isOpen.measurableSet]
  apply lt_of_le_of_lt (hi _ ?_) (show ε/2 < ε by linarith)
  intro x z hx
  exact ⟨fun hxy j hj => (hx j hj).symm.trans (hxy j hj),
    fun hzy j hj => (hx j hj).trans (hzy j hj)⟩

end Names

end SoficEntropy.Permutations
