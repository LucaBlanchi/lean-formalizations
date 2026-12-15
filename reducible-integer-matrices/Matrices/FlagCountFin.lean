module

public import Matrices.FlagQRBlocks
public import Matrices.FlagDensitySplit
public import Matrices.QRDomain

@[expose] public section


namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section

variable {r : ℕ} (m : Fin r → ℕ)

def flagEntries (B : FlagDiagonal m ℤ) (z : ∀ a, UpperEntries m ℤ a) :=
  flattenBlock (blockEntries (m := m) (fun i => (B i).map Int.cast) (fun p => (0,z p)))

open scoped Classical in
def flagTermFin (L : ℝ) (B : FlagDiagonal m ℤ)
    (A : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) ℝ) : ℝ≥0∞ :=
  if flagCoprime B then conjugateCount (flagEntries m B) L
    (A.submatrix (orderedBlockIndex m) (orderedBlockIndex m))
  else 0

def flagCountFin (L : ℝ) (A : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) ℝ) :=
  ∑' B : FlagDiagonal m ℤ, flagTermFin m L B A

theorem measurable_flagCountFin (L : ℝ) : Measurable (flagCountFin m L) := by
  let _ : ∀ i, Countable (Matrix (Fin (m i)) (Fin (m i)) ℤ) := fun i =>
    inferInstanceAs (Countable (Fin (m i) → Fin (m i) → ℤ))
  let _ : ∀ a, Countable (UpperEntries m ℤ a) := fun a =>
    inferInstanceAs (Countable (Fin (m a.val.1) → Fin (m a.val.2) → ℤ))
  apply Measurable.tsum
  intro B
  unfold flagTermFin
  split_ifs
  · exact (measurable_conjugateCount _ _).comp (.of_eval_matrix _ fun _ _ => Matrix.measurable_apply)
  · exact measurable_const

theorem flagCountFin_left_orthogonal (L : ℝ)
    {U : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) ℝ) :
    flagCountFin m L (U * A) = flagCountFin m L A := by
  let e := orderedBlockIndex m
  have he : (U.submatrix e e)ᵀ * U.submatrix e e = 1 := by
    change Uᵀ.submatrix e e * U.submatrix e e = 1
    rw [submatrix_mul_equiv,hU,submatrix_one_equiv]
  apply tsum_congr
  intro B
  unfold flagTermFin
  split_ifs
  · rw [← submatrix_mul_equiv _ _ _ e]
    exact conjugateCount_left_orthogonal _ _ _ he
  · rfl

theorem flagCountFin_chart (L : ℝ) (t : ∀ i, Fin (m i) → ℝ)
    (u : FlagInternal m) (x : FlagShears m) :
    let R := flagNumericR (m := m) t u
    flagCountFin m L (flagQRChart m (t,u,x)) = flagSliceCount R (fun i => (R i)⁻¹) L x := by
  intro R
  apply tsum_congr
  intro B
  unfold flagTermFin flagSliceTerm
  split_ifs
  · apply tsum_congr
    intro z
    exact congrArg (frobIndicator L) (flagQRChart_transport t u x z (fun i => (B i).map Int.cast))
  · rfl

theorem flagCountFin_qr (L : ℝ) {S : Set (Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) ℝ)}
    (hs : MeasurableSet S) :
    (∫⁻ A in qrUpper ⁻¹' S, flagCountFin m L A ∂matrixVolume _ _) =
      qrSphereMass (∑ i, m i) * ∫⁻ t, qrFlatDensity (flagLogsJoin m t) *
        ∫⁻ u, ∫⁻ X, S.indicator (flagCountFin m L) (flagQRChart m (t,u,X)) := by
  have hM := (measurable_flagCountFin m L).indicator (hs.preimage measurable_qrUpper)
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
    change (qrUpper ⁻¹' S).indicator (flagCountFin m L) A = S.indicator (flagCountFin m L) A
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
        flagCountFin_left_orthogonal m L hu]
    · rw [Set.indicator_of_notMem (mt h.mp ha), Set.indicator_of_notMem ha]
theorem flagCountFin_integral (d : Fin r → ℕ) (T B D c : ℝ) :
    (∫⁻ A in qrUpper ⁻¹' flagReductionDomain d T B D, flagCountFin (flagSizes d) (c*T) A
      ∂matrixVolume _ _) = flagCoordinateIntegral d B D c T := by
  let m := flagSizes d
  let S := flagReductionDomain d T B D
  rw [flagCountFin_qr _ _ (flagReductionDomain_measurable ..), flagCoordinateIntegral]
  congr 1
  rw [← lintegral_indicator (flagLogRegion_measurable ..)]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ flagLogRegion d T B D
  · rw [Set.indicator_of_mem ht, ← lintegral_indicator (measurable_flagUnitCube m),
      ← lintegral_const_mul' _ _ (show qrFlatDensity (flagLogsJoin m t) ≠ ⊤ from
        ENNReal.ofReal_ne_top)]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ flagUnitCube m
    · rw [Set.indicator_of_mem hu]
      have he (X : FlagShears m) :
          S.indicator (flagCountFin m (c*T)) (flagQRChart m (t,u,X)) =
          (flagCube m).indicator (fun Y => flagCountFin m (c*T) (flagQRChart m (t,u,Y))) X := by
        have h : flagQRChart m (t,u,X) ∈ S ↔ X ∈ flagCube m := by
          exact (flagReductionDomain_iff d T B D (t,u,X)).trans
            ⟨fun h => h.2.2, fun hx => ⟨ht,hu,hx⟩⟩
        by_cases hx : X ∈ flagCube m
        · rw [Set.indicator_of_mem (h.mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (mt h.mp hx), Set.indicator_of_notMem hx]
      rw [lintegral_congr he, lintegral_indicator (flagCube_measurable m),
        flag_density_split m _ u]
      simp_rw [flagCountFin_chart]
      unfold flagCoordinateSlice
      simp only [mul_assoc, mul_comm]
      rfl
    · have hz (X : FlagShears m) :
          S.indicator (flagCountFin m (c*T)) (flagQRChart m (t,u,X)) = 0 :=
        Set.indicator_of_notMem (fun h => hu ((flagReductionDomain_iff d T B D (t,u,X)).mp h).2.1) _
      rw [Set.indicator_of_notMem hu,lintegral_congr hz,lintegral_zero,mul_zero]
  · have hz (u : FlagInternal m) (X : FlagShears m) :
        S.indicator (flagCountFin m (c*T)) (flagQRChart m (t,u,X)) = 0 :=
      Set.indicator_of_notMem (fun h => ht ((flagReductionDomain_iff d T B D (t,u,X)).mp h).1) _
    rw [Set.indicator_of_notMem ht]
    rw [lintegral_congr (fun u => (lintegral_congr (hz u)).trans lintegral_zero), lintegral_zero, mul_zero]

theorem flag_integral_upper (d : Fin (r+1) → ℕ) {c B D : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T →
    (∫⁻ A in qrUpper ⁻¹' flagReductionDomain d T B D, flagCountFin (flagSizes d) (c*T) A
      ∂matrixVolume _ _) ≤ ENNReal.ofReal
        (C * T ^ ((∑ i, flagSizes d i)^2-crossDegree (flagSizes d)) * (log T)^r) := by
  obtain ⟨C,hC,h⟩ := flag_coordinate_upper d hc hB hD
  exact ⟨C,hC,fun {T} ht => (flagCountFin_integral d T B D c).le.trans (h ht)⟩

end
end Matrices
