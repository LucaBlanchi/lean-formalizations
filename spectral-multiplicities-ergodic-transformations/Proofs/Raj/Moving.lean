module
public import Proofs.Raj.LawLimit
public import Proofs.Raj.Boxes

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
variable {p : ℕ → ℕ} {i j : ℤ} {k : ℕ} {a : Shift → Fin k}

variable {b : ℝ} {ν' : ProbabilityMeasure PairSpace} {n : ℕ → ℤ}

lemma pair_box (μ : Measure Shift) [IsProbabilityMeasure μ]
    (ha : ∀ i, MeasurableSet {x | a x = i}) (d : ℕ) (l : ℤ)
    (A B : Set Circle) (hs : MeasurableSet A) (ht : MeasurableSet B) :
    (pairLaw μ ha d l : Measure PairSpace).real (A ×ˢ B) =
      μ.real ((pick a d ⁻¹' A) ∩ rotate l ⁻¹' (pick a d ⁻¹' B)) := by
  change (μ.map (values a d l)).real _ = _
  rw [Measure.real,Measure.map_apply (values_meas ha d l) (hs.prod ht)]; rfl

lemma moving (mp : ∀ l, MeasurePreserving (rotate l) μ μ)
    (ha : ∀ i, MeasurableSet {x | a x = i})
    (hb : b ∈ Set.Icc (0:ℝ) 1) (he : (ν':Measure PairSpace) = law2 b)
    (ht : Tendsto (fun m => pairLaw μ ha (p m) (n m)) atTop (𝓝 ν'))
    (c : Cuts uniform k) (v : ∀ m, Cuts (μ.map (pick a (p m))) k)
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    Tendsto (fun m => μ.real ((pick a (p m) ⁻¹' below ((v m).t i)) ∩
      rotate (n m) ⁻¹' (pick a (p m) ⁻¹' below ((v m).t j)))) atTop
      (𝓝 (b * uniform.real (below (c.t i) ∩ below (c.t j)) +
        (1-b) * (uniform.real (below (c.t i)) * uniform.real (below (c.t j))))) := by
  let A (m : ℕ) (x : ℝ) := pick a (p m) ⁻¹' below x
  have hm (m : ℕ) (x : ℝ) : MeasurableSet (A m x) := pick_meas ha _ (below_meas _)
  have heq (m : ℕ) (x : ℝ) :
      μ.real (rotate (n m) ⁻¹' A m x) = μ.real (A m x) := by
    rw [Measure.real,(mp _).measure_preimage (hm _ _).nullMeasurableSet]; rfl
  have meas (m : ℕ) : IsProbabilityMeasure (μ.map (pick a (p m))) :=
    (Measure.isProbabilityMeasure_map_iff (pick_meas ha _).aemeasurable).mpr inferInstance
  have main (x y : ℝ) :
      Tendsto (fun m => μ.real (A m x ∩ rotate (n m) ⁻¹' A m y)) atTop
      (𝓝 (b * uniform.real (below x ∩ below y) +
        (1-b) * (uniform.real (below x) * uniform.real (below y)))) :=
    (rect ht hb he x y).congr fun m => pair_box μ ha _ _ _ _ (below_meas _) (below_meas _)
  have lim (x : ℝ) : Tendsto (fun m => μ.real (A m x)) atTop (𝓝 (uniform.real (below x))) := by
    have H := main x 2
    have E (m : ℕ) : A m 2 = Set.univ := by simp [A,below_high]
    simp only [E,Set.preimage_univ,Set.inter_univ,below_high,probReal_univ] at H
    convert H using 2; ring
  have sides (l : ℕ) (hl : l ≤ k) :
      Tendsto (fun m => |μ.real (A m ((v m).t l)) - μ.real (A m (c.t l))|) atTop (𝓝 0) := by
    have mass (m : ℕ) : μ.real (A m ((v m).t l)) = uniform.real (below (c.t l)) := by
      rw [c.mass _ hl, ← (v m).mass _ hl, Measure.real, Measure.real,
        Measure.map_apply (pick_meas ha _) (below_meas _)]
    simp_rw [mass]
    simpa using ((lim (c.t l)).const_sub (uniform.real (below (c.t l)))).abs
  have cmp (m : ℕ) (x y : ℝ) : A m x ⊆ A m y ∨ A m y ⊆ A m x :=
    (le_total x y).imp (fun h => Set.preimage_mono (below_mono h))
      (fun h => Set.preimage_mono (below_mono h))
  apply (main (c.t i) (c.t j)).congr_dist
  have lt := (sides i hi).add (sides j hj)
  rw [add_zero] at lt
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) lt
  rw [dist_comm,Real.dist_eq]
  have Q (m : ℕ) (x : ℝ) := (mp (n m)).measurable (hm m x)
  have u := box_change μ (hm m ((v m).t i)) (Q m ((v m).t j)) (hm m (c.t i))
    (Q m (c.t j)) (cmp _ _ _) ((cmp m ((v m).t j) (c.t j)).imp
      (fun h => Set.preimage_mono h) (fun h => Set.preimage_mono h))
  rw [heq,heq] at u
  exact u

end SpectralMultiplicity.Raj
