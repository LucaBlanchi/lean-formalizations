module
public import Proofs.Permutations.Weak
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names
open MeasureTheory Topology
variable {G A : Type} {B : ℕ → Type} {π : ∀ p : ℕ, A → B p}
  [TopologicalSpace A]

variable [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace (G → A)]

variable {V : Type} [Fintype V] [Nonempty V]

def empirical (φ : V → G → A) : Measure (G → A) :=
  (Fintype.card V : ENNReal)⁻¹ • Measure.sum (fun v => Measure.dirac (φ v))

instance empirical_probability (φ : V → G → A) : IsProbabilityMeasure (empirical φ) where
  measure_univ := by
    simp [empirical,ENNReal.inv_mul_cancel,
      Fintype.card_ne_zero]

omit [TopologicalSpace A] [CompactSpace A] [OpensMeasurableSpace (G → A)] [Nonempty V] in
lemma empirical_value (φ : V → G → A) {C : Set (G → A)} (h : MeasurableSet C) :
    (empirical φ).real C = freq φ C := by
  have he : (∑ v, Measure.dirac (φ v) C) = ((univ.filter fun v => φ v ∈ C).card : ENNReal) := by
    simp only [Measure.dirac_apply' _ h,Set.indicator,Pi.one_apply]
    exact sum_boole _ _
  rw [Measure.real,empirical,Measure.smul_apply,Measure.sum_apply _ h,tsum_fintype,he]
  simp [freq,div_eq_mul_inv,mul_comm]

omit [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace (G → A)] in
lemma saturated (hc : ∀ p, IsClopen {z : A × A | π p z.1 = π p z.2})
    {F : Finset G} {p : ℕ} {C : Set (G → A)}
    (h : ∀ x y, agrees π F p x y → (x ∈ C ↔ y ∈ C)) : IsClopen C := by
  have op (D : Set (G → A)) (hd : ∀ x y, agrees π F p x y → (x ∈ D ↔ y ∈ D)) :
      IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    refine mem_of_superset ((class_clopen hc F p x).isOpen.mem_nhds
      (show agrees π F p x x from fun _ _ => rfl)) ?_
    exact fun y hy => (hd y x hy).mpr hx
  exact ⟨isOpen_compl_iff.mp (op Cᶜ fun x y h' => not_congr (h x y h')),op C h⟩

end Names

end SoficEntropy.Permutations
