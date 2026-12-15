module

public import Matrices.UnitShearMeasure

@[expose] public section


/-! Splitting triangular coordinates at a block boundary. -/
namespace Matrices
open MeasureTheory Matrix Set
open scoped ENNReal
noncomputable section

variable {k l : ℕ}

def upperSplitIndex : UpperPair k ⊕ UpperPair l ⊕ (Fin k × Fin l) ≃ UpperPair (k+l) :=
  Equiv.ofBijective
    (Sum.elim (fun p => ⟨(p.val.1.castAdd l,p.val.2.castAdd l), p.property⟩)
      (Sum.elim (fun p => ⟨(Fin.natAdd k p.val.1,Fin.natAdd k p.val.2), by
        exact Nat.add_lt_add_left p.property k⟩)
        (fun p => ⟨(p.1.castAdd l,Fin.natAdd k p.2), by
          exact Nat.lt_of_lt_of_le p.1.isLt (Nat.le_add_right k _)⟩))) (by
      constructor
      · rintro (⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩|⟨i,j⟩) (⟨⟨a,b⟩,g⟩|⟨⟨a,b⟩,g⟩|⟨a,b⟩) he <;>
          simp [Fin.ext_iff] at he ⊢ <;> omega
      · rintro ⟨⟨i,j⟩,h⟩
        change i < j at h
        cases i using Fin.addCases <;> cases j using Fin.addCases
        · exact ⟨.inl ⟨(_,_),h⟩,rfl⟩
        · exact ⟨.inr (.inr (_,_)),rfl⟩
        · simp [Fin.lt_def] at h; omega
        · rename_i i j
          exact ⟨.inr (.inl ⟨(i,j),Nat.lt_of_add_lt_add_left h⟩),rfl⟩)

def uncurryMatrix (X : Matrix (Fin k) (Fin l) ℝ) (p : Fin k × Fin l) := X p.1 p.2

theorem uncurryMatrix_preserving (k l : ℕ) :
    MeasurePreserving uncurryMatrix (matrixVolume (Fin k) (Fin l)) volume := by
  have hm : Measurable (uncurryMatrix (k := k) (l := l)) :=
    Measurable.of_eval fun _ => Matrix.measurable_apply
  refine ⟨hm, Eq.symm ?_⟩
  rw [volume_pi]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : uncurryMatrix ⁻¹' (univ.pi s) =
      {X : Matrix (Fin k) (Fin l) ℝ | ∀ i j, X i j ∈ s (i,j)} := by
    ext X
    simp [Set.mem_pi, uncurryMatrix]
  rw [he, matrixVolume_box (Fin k) (Fin l) (fun i j => s (i,j)), Fintype.prod_prod_type]

def joinUpper (z : (UpperPair k → ℝ) × (UpperPair l → ℝ) × Matrix (Fin k) (Fin l) ℝ) :
    UpperPair (k+l) → ℝ :=
  fun p => Sum.elim z.1 (Sum.elim z.2.1 (uncurryMatrix z.2.2)) (upperSplitIndex.symm p)

theorem joinUpper_apply (x : UpperPair k → ℝ) (y : UpperPair l → ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) (p : UpperPair k ⊕ UpperPair l ⊕ (Fin k × Fin l)) :
    joinUpper (x,y,X) (upperSplitIndex p) = Sum.elim x (Sum.elim y (uncurryMatrix X)) p := by
  simp [joinUpper]

theorem joinUpper_preserving (k l : ℕ) :
    MeasurePreserving joinUpper
      ((volume : Measure (UpperPair k → ℝ)).prod
        ((volume : Measure (UpperPair l → ℝ)).prod (matrixVolume (Fin k) (Fin l)))) volume := by
  let _ : SigmaFinite (matrixVolume (Fin k) (Fin l)) :=
    inferInstanceAs (SigmaFinite (volume : Measure (Fin k → Fin l → ℝ)))
  have hu := (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : UpperPair l ⊕ (Fin k × Fin l) => ℝ)).comp
      ((MeasurePreserving.id volume).prod (uncurryMatrix_preserving k l))
  have hv := (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : UpperPair k ⊕ UpperPair l ⊕ (Fin k × Fin l) => ℝ)).comp
      ((MeasurePreserving.id volume).prod hu)
  exact (volume_preserving_arrowCongr' upperSplitIndex (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)).comp hv

theorem unitUpper_joinUpper (x : UpperPair k → ℝ) (y : UpperPair l → ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) :
    (unitUpper (joinUpper (x,y,X))).submatrix
      (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv =
      Matrix.fromBlocks (unitUpper x) X 0 (unitUpper y) := by
  ext (i|i) (j|j)
  · by_cases h : i < j
    · have h' : i.castAdd l < j.castAdd l := h
      change qrEntry (fun _ => 1) (joinUpper (x,y,X)) (i.castAdd l) (j.castAdd l) = qrEntry (fun _ => 1) x i j
      simp only [qrEntry, h, h', dite_true]
      exact joinUpper_apply x y X (.inl ⟨(i,j),h⟩)
    · simp [unitUpper, qrEntry, h, Fin.lt_def, Fin.ext_iff] at *
  · have h : i.castAdd l < Fin.natAdd k j := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k _)
    change qrEntry (fun _ => 1) (joinUpper (x,y,X)) (i.castAdd l) (Fin.natAdd k j) = X i j
    simp only [qrEntry, h, dite_true]
    exact joinUpper_apply x y X (.inr (.inr (i,j)))
  · have h : j.castAdd l < Fin.natAdd k i := Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right k _)
    change qrEntry (fun _ => 1) (joinUpper (x,y,X)) (Fin.natAdd k i) (j.castAdd l) = 0
    simp [qrEntry,not_lt.mpr h.le,h.ne']
  · by_cases h : i < j
    · have h' : Fin.natAdd k i < Fin.natAdd k j := Nat.add_lt_add_left h k
      change qrEntry (fun _ => 1) (joinUpper (x,y,X)) (Fin.natAdd k i) (Fin.natAdd k j) = qrEntry (fun _ => 1) y i j
      simp only [qrEntry, h, h', dite_true]
      exact joinUpper_apply x y X (.inr (.inl ⟨(i,j),h⟩))
    · have h' : ¬Fin.natAdd k i < Fin.natAdd k j := fun ht => h (Nat.lt_of_add_lt_add_left ht)
      change qrEntry (fun _ => 1) (joinUpper (x,y,X)) (Fin.natAdd k i) (Fin.natAdd k j) = qrEntry (fun _ => 1) y i j
      simp [qrEntry,h',h,Fin.ext_iff]

theorem lintegral_joinUpper {F : (UpperPair (k+l) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F u) = ∫⁻ x, ∫⁻ y, ∫⁻ X, F (joinUpper (x,y,X)) ∂matrixVolume (Fin k) (Fin l) := by
  let _ : SigmaFinite (matrixVolume (Fin k) (Fin l)) :=
    inferInstanceAs (SigmaFinite (volume : Measure (Fin k → Fin l → ℝ)))
  have hp := joinUpper_preserving k l
  have hm := hF.comp hp.measurable
  rw [← hp.lintegral_comp hF, lintegral_prod (fun z => F (joinUpper z)) hm.aemeasurable]
  apply lintegral_congr
  intro x
  exact lintegral_prod _ (hm.comp measurable_prodMk_left).aemeasurable

theorem lintegral_upper_shear {F : (UpperPair (k+l) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F u) = ∫⁻ x, ∫⁻ y, ∫⁻ X, F (joinUpper (x,y,unitUpper x * X))
      ∂matrixVolume (Fin k) (Fin l) := by
  rw [lintegral_joinUpper hF]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  exact (lintegral_unitUpper_mul x (fun X => F (joinUpper (x,y,X)))).symm

end
end Matrices
