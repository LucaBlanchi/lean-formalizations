module

public import Matrices.FlagSieveNumeric
public import Matrices.FlagMultiplicity

@[expose] public section

namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section

variable {r : ℕ} (m : Fin r → ℕ)

open scoped Classical in
def badFlagTermFin (L : ℝ) (B : FlagDiagonal m ℤ)
    (A : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) ℝ) : ℝ≥0∞ :=
  if flagCoprime B ∧ ¬ FullJointGalois m (fun i => (B i).charpoly) then conjugateCount (flagEntries m B) L
    (A.submatrix (orderedBlockIndex m) (orderedBlockIndex m))
  else 0

def badFlagCountFin (L : ℝ) (A : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) ℝ) :=
  ∑' B : FlagDiagonal m ℤ, badFlagTermFin m L B A

theorem measurable_badFlagCountFin (L : ℝ) : Measurable (badFlagCountFin m L) := by
  let _ : ∀ i, Countable (Matrix (Fin (m i)) (Fin (m i)) ℤ) := fun i =>
    inferInstanceAs (Countable (Fin (m i) → Fin (m i) → ℤ))
  let _ : ∀ a, Countable (UpperEntries m ℤ a) := fun a =>
    inferInstanceAs (Countable (Fin (m a.val.1) → Fin (m a.val.2) → ℤ))
  apply Measurable.tsum
  intro B
  unfold badFlagTermFin
  split_ifs
  · exact (measurable_conjugateCount _ _).comp (.of_eval_matrix _ fun _ _ => Matrix.measurable_apply)
  · exact measurable_const

theorem badFlagCountFin_left_orthogonal (L : ℝ)
    {U : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) ℝ) :
    badFlagCountFin m L (U * A) = badFlagCountFin m L A := by
  let e := orderedBlockIndex m
  have he : (U.submatrix e e)ᵀ * U.submatrix e e = 1 := by
    change Uᵀ.submatrix e e * U.submatrix e e = 1
    rw [submatrix_mul_equiv,hU,submatrix_one_equiv]
  apply tsum_congr
  intro B
  unfold badFlagTermFin
  split_ifs
  · rw [← submatrix_mul_equiv _ _ _ e]
    exact conjugateCount_left_orthogonal _ _ _ he
  · rfl

theorem badFlagCountFin_chart (L : ℝ) (t : ∀ i, Fin (m i) → ℝ)
    (u : FlagInternal m) (x : FlagShears m) :
    let R := flagNumericR (m := m) t u
    badFlagCountFin m L (flagQRChart m (t,u,x)) = badFlagSlice R (fun i => (R i)⁻¹) L x := by
  intro R
  apply tsum_congr
  intro B
  by_cases hb : FullJointGalois m (fun i => (B i).charpoly)
  · simp [badFlagTermFin,badFlagTerm,hb]
  by_cases hc : flagCoprime B
  · simp only [badFlagTermFin,ite_eq_left (And.intro hc hb),badFlagTerm,ite_eq_right hb,flagSliceTerm,ite_eq_left hc]
    apply tsum_congr
    intro z
    exact congrArg (frobIndicator L) (flagQRChart_transport t u x z (fun i => (B i).map Int.cast))
  · simp [badFlagTermFin,badFlagTerm,hb,hc,flagSliceTerm]

theorem badFlagCountFin_qr (L : ℝ) {S : Set (Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) ℝ)}
    (hs : MeasurableSet S) :
    (∫⁻ A in qrUpper ⁻¹' S, badFlagCountFin m L A ∂matrixVolume _ _) =
      qrSphereMass (∑ i, m i) * ∫⁻ t, qrFlatDensity (flagLogsJoin m t) *
        ∫⁻ u, ∫⁻ X, S.indicator (badFlagCountFin m L) (flagQRChart m (t,u,X)) := by
  have hM := (measurable_badFlagCountFin m L).indicator (hs.preimage measurable_qrUpper)
  rw [← lintegral_indicator (hs.preimage measurable_qrUpper), matrix_qr_integral hM]
  · congr 1
    rw [← lintegral_flagLogsJoin m]
    apply lintegral_congr
    intro t
    congr 1
    have hu := hM.comp (measurable_rect_mul
      (measurable_const (a := diagonal (exp ∘ flagLogsJoin m t))) measurable_unitUpper)
    refine (lintegral_flag_upper_shear m hu).trans ?_
    apply lintegral_congr
    intro u
    apply lintegral_congr
    intro X
    let A := flagQRChart m (t,u,X)
    have h : A ∈ qrUpper ⁻¹' S ↔ A ∈ S := by
      change qrUpper A ∈ S ↔ A ∈ S
      exact iff_of_eq (congrArg (· ∈ S) (qrUpper_triangular _ _))
    change (qrUpper ⁻¹' S).indicator (badFlagCountFin m L) A = S.indicator (badFlagCountFin m L) A
    by_cases ha : A ∈ S
    · rw [Set.indicator_of_mem (h.mpr ha), Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem (mt h.mp ha), Set.indicator_of_notMem ha]
  · intro U hU A
    have hu := (mem_orthogonalGroup_iff' _ ℝ).mp hU
    have h : U * A ∈ qrUpper ⁻¹' S ↔ A ∈ qrUpper ⁻¹' S := by
      change qrUpper (U * A) ∈ S ↔ qrUpper A ∈ S
      rw [qrUpper_left_orthogonal A hu]
    by_cases ha : A ∈ qrUpper ⁻¹' S
    · rw [Set.indicator_of_mem (h.mpr ha), Set.indicator_of_mem ha,
        badFlagCountFin_left_orthogonal m L hu]
    · rw [Set.indicator_of_notMem (mt h.mp ha), Set.indicator_of_notMem ha]

theorem badFlagCountFin_card_le {I : Type*} [Fintype I] (h : OrderedSquare m ℝ)
    (M : I → OrderedSquare m ℤ) {L : ℝ} (hi : Function.Injective M)
    (hf : ∀ i, frob (h * (M i).map Int.cast * h⁻¹) ≤ L)
    (hv : ∀ i, validFlagData m (M i))
    (hb : ∀ i, ¬FullJointGalois m (fun j => ((flagBlockData m (M i)).1 j).charpoly)) : (Fintype.card I : ℝ≥0∞) ≤ badFlagCountFin m L h := by
  classical
  let e := orderedBlockIndex m
  let H := h.submatrix e e
  let encode := fun i => flagBlockData m (M i)
  have he : Function.Injective encode := by
    intro i j hij
    have eq := congrArg (fun p => flagEntries m p.1 p.2) hij
    rw [show encode i = flagBlockData m (M i) from rfl, show encode j = flagBlockData m (M j) from rfl,
      flagBlockData_recover m (hv i), flagBlockData_recover m (hv j)] at eq
    apply hi
    ext a b
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact Int.cast_injective (α := ℝ) (Matrix.ext_iff.mpr eq a b)
  let weight := fun p : FlagDiagonal m ℤ × (∀ a, UpperEntries m ℤ a) =>
    if flagCoprime p.1 ∧ ¬FullJointGalois m (fun j => (p.1 j).charpoly) then frobIndicator L (H * flagEntries m p.1 p.2 * H⁻¹) else 0
  have hw (i : I) : 1 ≤ weight (encode i) := by
    simp only [weight,encode,ite_eq_left (And.intro (hv i).2 (hb i)),flagBlockData_recover m (hv i)]
    apply le_of_eq
    symm
    apply Set.indicator_of_mem
    change frob (h.submatrix e e * ((M i).map Int.cast).submatrix e e * (h.submatrix e e)⁻¹) ≤ L
    rw [inv_submatrix_equiv, submatrix_mul_equiv, submatrix_mul_equiv, frob_submatrix_equiv]
    exact hf i
  calc
    _ = ∑' _i : I, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑' i, weight (encode i) := ENNReal.tsum_le_tsum hw
    _ ≤ ∑' p, weight p := ENNReal.tsum_comp_le_tsum_of_injective he weight
    _ = badFlagCountFin m L h := by
      rw [ENNReal.tsum_prod', badFlagCountFin]
      apply tsum_congr
      intro B
      by_cases hp : flagCoprime B ∧ ¬FullJointGalois m (fun i => (B i).charpoly)
      · simp only [weight, badFlagTermFin, hp]
        rfl
      · simp only [weight, badFlagTermFin, hp, ite_false, tsum_zero]

end
end Matrices
