module
public import Proofs.Raj.Marker
public import Mathlib.Order.Interval.Finset.Fin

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
variable [NeZero k] {ε : ℝ} {mp : ∀ l, MeasurePreserving (rotate l) μ μ}

def errAt (a : Shift → Fin k) (t : ℕ) := {x | a (rotate t x) ≠ a x + t}

lemma err_meas (ha : ∀ i, MeasurableSet {x | a x = i}) (t : ℕ) :
    MeasurableSet (errAt a t) := by
  have E : errAt a t = (⋃ i : Fin k, {x | a x = i} ∩ rotate t ⁻¹' {x | a x = i+t})ᶜ := by
    ext x; simp [errAt]
  rw [E]
  exact (MeasurableSet.iUnion fun i => (ha i).inter ((cont_rotate _).measurable (ha _))).compl

lemma err_bound (hm : ∀ l, MeasurePreserving (rotate l) μ μ)
    (ha : ∀ i, MeasurableSet {x | a x = i})
    (hb : μ.real (errAt a 1) ≤ ε) (t : ℕ) : μ.real (errAt a t) ≤ t*ε := by
  induction t with
  | zero => simp [errAt]
  | succ t ih =>
    have sub : errAt a (t+1) ⊆ errAt a t ∪ rotate t ⁻¹' errAt a 1 := by
      intro x hx
      by_contra e
      simp only [errAt,Set.mem_union,Set.mem_preimage,Set.mem_ofPred,not_or,not_not,
        rot_add,Nat.cast_add,Nat.cast_one] at e hx
      exact hx (by rw [e.2,e.1,add_assoc])
    have eq : μ.real (rotate t ⁻¹' errAt a 1) = μ.real (errAt a 1) := by
      rw [Measure.real,(hm _).measure_preimage (err_meas ha _).nullMeasurableSet]; rfl
    apply (measureReal_mono sub).trans
    apply (measureReal_union_le _ _).trans
    rw [eq,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ih hb

def slot (a : Shift → Fin k) (i : Fin k) := {x | a x = i}

omit [NeZero k] in
lemma slots (ha : ∀ i, MeasurableSet {x | a x = i}) :
    ∑ i, μ.real (slot a i) = 1 := by
  have h : Pairwise (Disjoint on slot a) :=
    fun i j he => Set.disjoint_left.mpr fun x hi hj => he (hi.symm.trans hj)
  rw [← measureReal_iUnion_fintype h ha, show ⋃ i, slot a i = Set.univ from by ext;simp [slot],
    probReal_univ]

lemma slot_bounds (hm : ∀ l, MeasurePreserving (rotate l) μ μ)
    (ha : ∀ i, MeasurableSet {x | a x = i})
    (hb : μ.real (errAt a 1) ≤ ε) (i : Fin k) :
    μ.real (slot a i) ≤ 1/(k:ℝ) + k*ε := by
  have he : 0 ≤ ε := measureReal_nonneg.trans hb
  have le (j : Fin k) : μ.real (slot a i) ≤ μ.real (slot a j) + k*ε := by
    let t := (j-i).val
    have e : (t:Fin k) = j-i := by
      apply Fin.ext; rw [Fin.coe_natCast_eq_mod,Nat.mod_eq_of_lt (j-i).isLt]
    have sub : slot a i ⊆ rotate t ⁻¹' slot a j ∪ errAt a t := by
      intro x hx
      by_cases hy : x ∈ errAt a t
      · exact .inr hy
      have hh : a (rotate t x) = a x + (t:Fin k) := not_ne_iff.mp hy
      exact .inl (show a (rotate t x) = j by rw [hh,e,show a x = i from hx];abel)
    apply (measureReal_mono sub).trans
    apply (measureReal_union_le _ _).trans
    have eq : μ.real (rotate t ⁻¹' slot a j) = μ.real (slot a j) := by
      rw [Measure.real,(hm _).measure_preimage (show MeasurableSet (slot a j) from ha _).nullMeasurableSet];rfl
    rw [eq]
    exact add_le_add le_rfl ((err_bound hm ha hb t).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (j-i).isLt.le : (t:ℝ) ≤ k) he))
  have L := sum_le_sum (s:=univ) fun j _ => le j
  rw [sum_add_distrib,slots ha,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at L
  have hk : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  rw [← sub_le_iff_le_add,le_div_iff₀ hk]
  linarith

end SpectralMultiplicity.Raj
