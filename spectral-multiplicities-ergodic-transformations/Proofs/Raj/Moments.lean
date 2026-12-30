module
public import Proofs.Raj.Anchored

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

def char (i j : ℤ) (z : Circle × Circle) := (z.1:ℂ)^i * (z.2:ℂ)^j

@[fun_prop] lemma char_cont (i j : ℤ) : Continuous (char i j) := by
  unfold char; fun_prop (disch:=simp)

def values (a : Shift → Fin k) (p : ℕ) (n : ℤ) (x : Shift) :=
   (pick a p x, pick a p (rotate n x))

lemma values_meas (ha : ∀ i, MeasurableSet {x | a x = i}) (p : ℕ) (n : ℤ) :
    Measurable (values a p n) :=
  (pick_meas ha p).prodMk ((pick_meas ha p).comp (cont_rotate n).measurable)

lemma moments (h : Law ρ μ) (hd : Fades ρ) (hij : i ≠ 0 ∨ j ≠ 0)
    (hp : Tendsto p atTop atTop) (n : ℕ → ℤ)
    (ha : ∀ i, MeasurableSet {x | a x = i}) :
    Tendsto (fun m => (∫ x, char i j (values a (p m) (n m) x) ∂μ) -
      if i+j = 0 then (μ.real (hit a (n m)) : ℂ) else 0) atTop (𝓝 0) := by
  let f (m : ℕ) (r s : Fin k) (x : Shift) := bit {z | a z = r} x *
    (bit {z | a z = s} (rotate (n m) x) *
      beat i j (-r.val) (n m - s.val) (p m) x)
  have tf (r s : Fin k) : Tendsto (fun m => ∫ x, f m r s x ∂μ) atTop (𝓝 0) :=
    bit_decay h hd hij hp (fun _ => -r.val) (fun m => n m - s.val) n (ha r) (ha s)
  have t := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun r _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun s _ => tf r s
  simp only [sum_const_zero] at t
  apply t.congr
  intro m
  have int (r s : Fin k) : Integrable (f m r s) μ := by
    refine Integrable.of_bound (((bit_meas (ha r)).mul (((bit_meas (ha s)).comp
      (cont_rotate _).measurable).mul (ContinuousMap.measurable _))).aestronglyMeasurable) 1 ?_
    apply ae_of_all; intro x
    simp only [f,norm_mul]
    apply (mul_le_of_le_one_left (by positivity) (bit_le _ _)).trans
    exact (mul_le_of_le_one_left (norm_nonneg _) (bit_le _ _)).trans (beat_le _ _ _ _ _ _)
  simp_rw [← integral_finsetSum _ (fun s _ => int _ s)]
  rw [← integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s _ => int r s)]
  let d := if i+j = 0 then (1:ℂ) else 0
  have eq : (if i+j = 0 then (μ.real (hit a (n m)) : ℂ) else 0) =
      ∫ x, (hit a (n m)).indicator (fun _ => d) x ∂μ := by
    rw [integral_indicator (mHit ha _),setIntegral_const]
    unfold d
    split <;> simp
  rw [eq,← integral_sub]
  · apply integral_congr_ae; apply ae_of_all; intro x
    dsimp only
    rw [sum_eq_single (a x)]
    · rw [sum_eq_single (a (rotate (n m) x))]
      · simp only [f,beat_eq ρ]
        simp [bit,Set.indicator,char,values,pick,rotate,hit,sub_eq_add_neg,d,ite_and]
      · intro s _ hs; simp [f,bit,Ne.symm hs]
      · simp
    · intro r _ hr; simp [f,bit,Ne.symm hr]
    · simp
  · refine Integrable.of_bound ((char_cont _ _).measurable.comp
      (values_meas ha _ _)).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun x => by simp [char,norm_zpow]
  · exact (integrable_const d).indicator (mHit ha _)

end SpectralMultiplicity.Raj
