module
public import Proofs.Raj.Slots
public import Proofs.Layout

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

open scoped Fin.NatCast
variable [NeZero k] {ε : ℝ}

lemma band (hm : ∀ l, MeasurePreserving (rotate l) μ μ)
    (ha : ∀ i, MeasurableSet {x | a x = i})
    (hb : μ.real (errAt a 1) ≤ ε) (t : Finset (Fin k)) :
    μ.real (⋃ i ∈ t, slot a i) ≤ t.card * (1/(k:ℝ) + k*ε) := by
  apply (measureReal_biUnion_finset_le _ _).trans
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=t) (fun i _ => slot_bounds hm ha hb i)

lemma hit_bound_nat (hm : ∀ l, MeasurePreserving (rotate l) μ μ)
    (ha : ∀ i, MeasurableSet {x | a x = i})
    (hb : μ.real (errAt a 1) ≤ ε) (n : ℕ) :
    |μ.real (hit a n) - diagonalWeight 1 k n| ≤ ((k:ℝ)^2 + k) * ε := by
  have he : 0 ≤ ε := measureReal_nonneg.trans hb
  have hk : 0 < k := NeZero.pos _
  have kp : (0:ℝ) < k := by positivity
  simp only [diagonalWeight,Nat.cast_one,one_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  by_cases hn : n = 0
  · subst n
    have e : hit a 0 = Set.univ := by ext; simp [hit]
    simp [e];positivity
  by_cases h : k ≤ n
  · have e : hit a n = ∅ := by
      ext x
      simp only [hit,Set.mem_ofPred,Set.mem_empty_iff_false,iff_false]
      omega
    rw [e,max_eq_right (sub_nonpos.mpr ((one_le_div kp).mpr (by exact_mod_cast h)))]
    simp;positivity
  let t : Fin k := ⟨k-n,by omega⟩
  have hlo : hit a n ⊆ ⋃ i ∈ Iio t, slot a i := by
    intro x hx
    change (-(a x).val : ℤ) = n - (a (rotate n x)).val at hx
    exact Set.mem_iUnion.mpr ⟨a x, Set.mem_iUnion.mpr
      ⟨mem_Iio.mpr (show (a x).val < k-n by omega),rfl⟩⟩
  have hhi : (hit a n)ᶜ ⊆ (⋃ i ∈ Ici t, slot a i) ∪ errAt a n := by
    intro x hx
    by_cases h1 : t ≤ a x
    · exact .inl (Set.mem_iUnion.mpr ⟨a x,Set.mem_iUnion.mpr ⟨mem_Ici.mpr h1,rfl⟩⟩)
    right
    change a (rotate n x) ≠ a x + (n:Fin k)
    intro eq
    have hn' : (n:Fin k).val = n := by rw [Fin.coe_natCast_eq_mod,Nat.mod_eq_of_lt (by omega)]
    have hi : (a x).val < k-n := lt_of_not_ge h1
    have E := congrArg Fin.val eq
    rw [Fin.val_add_eq_of_add_lt (by omega),hn'] at E
    apply hx
    change (-(a x).val : ℤ) = n - (a (rotate n x)).val
    omega
  have L := (measureReal_mono (μ:=μ) hlo (measure_ne_top μ _)).trans (band hm ha hb _)
  have U := (measureReal_mono (μ:=μ) hhi (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (band hm ha hb _) (err_bound hm ha hb _)))
  rw [measureReal_compl (mHit ha _),probReal_univ,Fin.card_Ici,show k-t.val = n by
    dsimp [t];omega] at U
  rw [Fin.card_Iio,show t.val = k-n from rfl,Nat.cast_sub (by omega)] at L
  rw [max_eq_left (sub_nonneg.mpr ((div_le_one kp).mpr (by exact_mod_cast le_of_not_ge h)))]
  have he' : (n:ℝ)*ε ≤ k*ε := mul_le_mul_of_nonneg_right
    (by exact_mod_cast le_of_not_ge h) he
  have e : (k:ℝ)*(1/k) = 1 := by field_simp
  rw [abs_le]
  constructor
  · have q := mul_le_mul_of_nonneg_left he' kp.le
    rw [show (n:ℝ)*(1/k+k*ε) = n/k + k*(n*ε) by ring] at U
    linarith
  · rw [show ((k:ℝ)-n)*(1/k+k*ε) = k*(1/k) - n/k + k^2*ε - k*(n*ε) by ring] at L
    linarith [show (0:ℝ) ≤ k*(n*ε) by positivity,show (0:ℝ) ≤ k*ε by positivity]

lemma hit_bound (hm : ∀ l, MeasurePreserving (rotate l) μ μ)
    (ha : ∀ i, MeasurableSet {x | a x = i})
    (hb : μ.real (errAt a 1) ≤ ε) (l : ℤ) :
    |μ.real (hit a l) - diagonalWeight 1 k l| ≤ ((k:ℝ)^2 + k) * ε := by
  by_cases hl : 0 ≤ l
  · simpa [Int.toNat_of_nonneg hl] using hit_bound_nat hm ha hb l.toNat
  have E : hit a l = rotate l ⁻¹' hit a (-l) := by
    ext x; simp [hit];omega
  rw [E,Measure.real,(hm _).measure_preimage (mHit ha _).nullMeasurableSet]
  have hh := hit_bound_nat hm ha hb (-l).toNat
  rw [Int.toNat_of_nonneg (by omega)] at hh
  simpa only [diagonalWeight,Int.cast_neg,abs_neg,Measure.real] using hh

end SpectralMultiplicity.Raj
