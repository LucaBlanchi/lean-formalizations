module

public import Matrices.SylvesterMass
public import Matrices.TwoBlockCountFin

@[expose] public section


namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section
variable {k l : ℕ}

def lowOrderBlock (D : ℝ) (u : ShiftTriple k l) :=
  sylvesterCop (sylvesterPair u) ∧ sylvesterOrder D u

def tripleMatrix (u : ShiftTriple k l) : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℝ :=
  fromBlocks (u.1.map Int.cast) (u.2.2.map Int.cast) 0 (u.2.1.map Int.cast)

def lowOrderCount (D L : ℝ) (h : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℝ) :=
  conjugateCount (fun u : {u : ShiftTriple k l // lowOrderBlock D u} => tripleMatrix u.val) L h

theorem measurable_lowOrderCount (D L : ℝ) :
    Measurable (lowOrderCount (k := k) (l := l) D L) := by
  let _ : Countable (ShiftTriple k l) := inferInstanceAs
    (Countable ((Fin k → Fin k → ℤ) × (Fin l → Fin l → ℤ) × (Fin k → Fin l → ℤ)))
  exact measurable_conjugateCount _ _

theorem lowOrderCount_le (D L : ℝ) (h : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℝ) :
    lowOrderCount D L h ≤ twoBlockCount L h := by
  classical
  let f := fun u : ShiftTriple k l => frobIndicator L (h * tripleMatrix u * h⁻¹)
  change (∑' u : {u : ShiftTriple k l // lowOrderBlock D u}, f u.val) ≤ _
  erw [tsum_subtype {u | lowOrderBlock D u} f, ENNReal.tsum_prod', twoBlockCount]
  apply ENNReal.tsum_le_tsum
  intro B
  rw [ENNReal.tsum_prod']
  apply ENNReal.tsum_le_tsum
  intro C
  unfold twoBlockTerm
  split_ifs with hp
  · apply ENNReal.tsum_le_tsum
    intro Z
    exact Set.indicator_le_self _ _ _
  · apply le_of_eq
    apply ENNReal.tsum_eq_zero.mpr
    intro Z
    exact Set.indicator_of_notMem (fun hh => hp hh.1) _

theorem lowOrderCount_box (D L : ℝ) (N : ℕ) {R : Matrix (Fin k) (Fin k) ℝ}
    {S : Matrix (Fin l) (Fin l) ℝ} (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (hB : ∀ B : Matrix (Fin k) (Fin k) ℤ, frob (R * B.map Int.cast * R⁻¹) ≤ L →
      ∀ i j, (B i j).natAbs ≤ N)
    (hC : ∀ C : Matrix (Fin l) (Fin l) ℤ, frob (S * C.map Int.cast * S⁻¹) ≤ L →
      ∀ i j, (C i j).natAbs ≤ N)
    (X : Matrix (Fin k) (Fin l) ℝ) :
    lowOrderCount D L (fromBlocks R (R * X) 0 S) ≤
      ∑' u : {u : ShiftTriple k l // sylvesterBounded N D u}, sylvesterWeight R S⁻¹ L u.val X := by
  classical
  let h := fromBlocks R (R * X) 0 S
  let f := fun u : ShiftTriple k l => frobIndicator L (h * tripleMatrix u * h⁻¹)
  let g := fun u : ShiftTriple k l => sylvesterWeight R S⁻¹ L u X
  change (∑' u : {u : ShiftTriple k l // lowOrderBlock D u}, f u.val) ≤
    ∑' u : {u : ShiftTriple k l // sylvesterBounded N D u}, g u.val
  erw [tsum_subtype {u | lowOrderBlock D u} f,tsum_subtype {u | sylvesterBounded N D u} g]
  apply ENNReal.tsum_le_tsum
  intro u
  by_cases hu : lowOrderBlock D u
  · rw [Set.indicator_of_mem (show u ∈ {u | lowOrderBlock D u} from hu)]
    dsimp only [f,h,tripleMatrix,frobIndicator]
    rw [Matrix.inv_eq_right_inv (flag_right_inverse (R.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hR))
      (S.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hS)) X),flag_conjugation,add_sub_assoc]
    let Y : Matrix (Fin k) (Fin l) ℝ := R * (u.2.2.map (Int.cast : ℤ → ℝ) +
      (X * u.2.1.map (Int.cast : ℤ → ℝ) - u.1.map (Int.cast : ℤ → ℝ) * X)) * S⁻¹
    by_cases hz : frob (fromBlocks (R * u.1.map Int.cast * R⁻¹)
        Y
        0 (S * u.2.1.map Int.cast * S⁻¹)) ≤ L
    · have hp : sylvesterBounded N D u :=
        ⟨⟨hB _ ((frob_le_fromBlocks₁₁ _ _ _ _).trans hz),
          hC _ ((frob_le_fromBlocks₂₂ _ _ _ _).trans hz)⟩,hu⟩
      rw [Set.indicator_of_mem (show u ∈ {u | sylvesterBounded N D u} from hp)]
      have hY := (frob_le_fromBlocks₁₂ _ _ _ _).trans hz
      unfold Y at hz; simp only [Set.indicator,Set.mem_ofPred_eq,hz,ite_true]
      exact le_of_eq (Set.indicator_of_mem (show _ ∈ {Y | frob Y ≤ L} from hY)
        (fun _ => (1 : ℝ≥0∞))).symm
    · unfold Y at hz; simp [Set.indicator,hz]
  · rw [Set.indicator_of_notMem (show u ∉ {u | lowOrderBlock D u} from hu)]; exact zero_le

end
end Matrices
