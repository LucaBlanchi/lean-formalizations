module
public import Proofs.Raj.Moments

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

lemma pick_null (h : Law ρ μ) (hd : Fades ρ)
    (ha : ∀ i, MeasurableSet {x | a x = i}) {d : ℕ} (hd' : 0 < d) :
    NullSingletonClass (μ.map (pick a d)) := by
  constructor; intro z
  let S := pick a d ⁻¹' {z}
  have hs : MeasurableSet S := (pick_meas ha d) (measurableSet_singleton _)
  rw [Measure.map_apply (pick_meas ha d) (measurableSet_singleton _)]
  apply measure_mono_null (show S ⊆ ⋃ i, S ∩ {x | a x = i} from
    fun x hx => Set.mem_iUnion.mpr ⟨a x,hx,rfl⟩)
  apply measure_iUnion_null
  intro l
  let A := S ∩ {x | a x = l}
  let p := fun m : ℕ => d*m
  have hp : Tendsto p atTop atTop := tendsto_atTop_mono
    (fun m => Nat.le_mul_of_pos_left m hd') tendsto_id
  have H := bit_decay h hd (i:=1) (j:=0) (Or.inl one_ne_zero) hp
    (fun _ => -(l.val:ℤ)) (fun _ => 0) (fun _ => 0) (hs.inter (ha l)) MeasurableSet.univ
  have e (m : ℕ) : (∫ x, bit A x * (bit Set.univ (rotate 0 x) *
      beat 1 0 (-l.val) 0 (p m) x) ∂μ) = μ.real A • (z:ℂ)^m := by
    rw [← setIntegral_const,← integral_indicator (hs.inter (ha l))]
    apply integral_congr_ae;apply ae_of_all;intro x
    dsimp only
    rw [beat_eq ρ]
    by_cases hx : x ∈ A
    · have eq : ((x (-l.val):Circle):ℂ)^d = (z:ℂ) := by
        have hh : pick a d x = z := hx.1
        rw [← hh,pick,hx.2,Circle.coe_pow]
      rw [Set.indicator_of_mem hx]
      simp [bit,hx,p,pow_mul,eq]
    · rw [Set.indicator_of_notMem hx]
      simp [bit,hx]
  have H' : Tendsto (fun m : ℕ => μ.real A) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero.mp H).congr
    intro m
    rw [e,norm_smul,Real.norm_of_nonneg measureReal_nonneg]; simp
  exact (ENNReal.toReal_eq_zero_iff _).mp (tendsto_nhds_unique tendsto_const_nhds H')
    |>.resolve_right (measure_ne_top μ _)

end SpectralMultiplicity.Raj
