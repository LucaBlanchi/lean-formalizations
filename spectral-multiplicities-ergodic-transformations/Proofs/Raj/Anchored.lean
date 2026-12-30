module
public import Proofs.Raj.Beat
public import Proofs.Raj.TestLimits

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

def bit (S : Set Shift) : Shift → ℂ := S.indicator (fun _ => 1)

lemma bit_le (S : Set Shift) (x : Shift) : ‖bit S x‖ ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [bit,hx]

lemma bit_meas {S : Set Shift} (h : MeasurableSet S) : Measurable (bit S) :=
  measurable_const.indicator h

lemma bit_decay (h : Law ρ μ) (hd : Fades ρ) (hij : i ≠ 0 ∨ j ≠ 0)
    (hp : Tendsto p atTop atTop) (r s n : ℕ → ℤ)
    {A B : Set Shift} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Tendsto (fun m => ∫ x, bit A x * (bit B (rotate (n m) x) *
      beat i j (r m) (s m) (p m) x) ∂μ) atTop (𝓝 0) := by
  apply test_limit (fun _ => MeasurePreserving.id μ)
    (fun m x => bit B (rotate (n m) x) * beat i j (r m) (s m) (p m) x)
    (fun m => ((bit_meas hb).comp (cont_rotate _).measurable).mul
      (ContinuousMap.measurable _)) (fun m x => by
        rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (bit_le _ _)).trans (beat_le _ _ _ _ _ _)) _ ha
  intro u
  have H := test_limit (fun m => invariant h (n m))
    (fun m x => u.value x * beat i j (r m) (s m) (p m) x)
    (fun m => u.value.measurable.mul (ContinuousMap.measurable _)) (fun m x => by
      rw [norm_mul,Word.unit,one_mul]; exact beat_le _ _ _ _ _ _) (fun v =>
      (beat_decay h hd hij hp r s n u v).congr fun m => integral_congr_ae
        (ae_of_all _ fun x => by ring)) hb
  exact H.congr fun m => integral_congr_ae (ae_of_all _ fun x => by
    change bit B _ * (_*_) = _; simp only [id_eq,← mul_assoc,mul_comm (bit B _)])

def pick (a : Shift → Fin k) (p : ℕ) (x : Shift) := x (-(a x).val : ℤ) ^ p

def hit (a : Shift → Fin k) (n : ℤ) := {x | (-(a x).val : ℤ) = n - (a (rotate n x)).val}

lemma mHit (ha : ∀ i, MeasurableSet {x | a x = i}) (n : ℤ) : MeasurableSet (hit a n) := by
  have e : hit a n = ⋃ i, ⋃ j, ⋃ (_ : (-(i:Fin k).val : ℤ) = n - (j:Fin k).val),
      {x | a x = i} ∩ rotate n ⁻¹' {x | a x = j} := by
    ext x; simp [hit]
  rw [e]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => (ha i).inter ((cont_rotate n).measurable (ha j))

lemma pick_meas (ha : ∀ i, MeasurableSet {x | a x = i}) (p : ℕ) : Measurable (pick a p) := by
  intro S hs
  have e : pick a p ⁻¹' S = ⋃ i : Fin k, {x | a x = i} ∩
      (fun x : Shift => x (-(i.val) : ℤ) ^ p) ⁻¹' S := by
    ext x; simp [pick]
  rw [e]
  exact MeasurableSet.iUnion fun i => (ha i).inter
    (((measurable_pi_apply _).pow_const _ ) hs)

end SpectralMultiplicity.Raj
