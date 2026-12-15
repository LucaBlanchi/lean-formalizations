module

public import Matrices.FlagOrdinaryCount
public import Matrices.TwoBlockSummedAverage

@[expose] public section


namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section

/-- Each finite family lies in the product of its coordinate projections. -/
theorem tsum_pi_prod_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    (f : ∀ i, α i → ℝ≥0∞) :
    (∑' x : ∀ i, α i, ∏ i, f i (x i)) ≤ ∏ i, ∑' a, f i a := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let t (i : ι) := s.image (fun x => x i)
  have hs : s ⊆ Fintype.piFinset t := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx
  refine (Finset.sum_le_sum_of_subset hs).trans ?_
  rw [← Finset.prod_univ_sum]
  exact Finset.prod_le_prod fun i _ => ENNReal.sum_le_tsum (t i)

variable {r : ℕ} {m : Fin r → ℕ}

abbrev FlagDiagonal (m : Fin r → ℕ) (K : Type*) :=
  ∀ i, Matrix (Fin (m i)) (Fin (m i)) K

def flagCoprime (B : FlagDiagonal m ℤ) : Prop :=
  ∀ i j, i < j → IsCoprime ((B i).map (Int.castRingHom ℚ)).charpoly
    ((B j).map (Int.castRingHom ℚ)).charpoly

def flagCrossDensity (R S : FlagDiagonal m ℝ) :=
  ∏ a : UpperPair r, ENNReal.ofReal (|(R a.val.1).det| ^ m a.val.2 *
    |(S a.val.2).det| ^ m a.val.1)

def flagCrossMass (m : Fin r → ℕ) (L : ℝ) :=
  ENNReal.ofReal L ^ (∑ a : UpperPair r, m a.val.1 * m a.val.2) *
    ∏ a : UpperPair r, matrixVolume (Fin (m a.val.1)) (Fin (m a.val.2)) {X | frob X ≤ 1}

open scoped Classical in
def flagSliceTerm (R S : FlagDiagonal m ℝ) (L : ℝ) (B : FlagDiagonal m ℤ)
    (x : ∀ a, UpperEntries m ℝ a) : ℝ≥0∞ :=
  if flagCoprime B then ∑' z : ∀ a, UpperEntries m ℤ a,
    frobIndicator L (flattenBlock (flagTransport (fun i => (B i).map Int.cast) R S
      (fun a => (x a, z a))))
  else 0

def flagSliceCount (R S : FlagDiagonal m ℝ) (L : ℝ) (x : ∀ a, UpperEntries m ℝ a) :=
  ∑' B : FlagDiagonal m ℤ, flagSliceTerm R S L B x

theorem measurable_flagSliceTerm (R S : FlagDiagonal m ℝ) (L : ℝ) (B : FlagDiagonal m ℤ) :
    Measurable (flagSliceTerm R S L B) := by
  let _ : ∀ a, Countable (UpperEntries m ℤ a) := fun a =>
    inferInstanceAs (Countable (Fin (m a.val.1) → Fin (m a.val.2) → ℤ))
  unfold flagSliceTerm
  split_ifs
  · apply Measurable.tsum
    intro z
    exact (measurable_flag_full_ball (fun i => (B i).map Int.cast) R S L).comp
      (.of_eval fun a => (measurable_pi_apply a).prodMk measurable_const)
  · exact measurable_const

theorem flag_slice_term_integral {R S : FlagDiagonal m ℝ} {L : ℝ}
    (hR : ∀ i, (R i).det ≠ 0) (hS : ∀ i, (S i).det ≠ 0) (hL : 0 < L)
    (B : FlagDiagonal m ℤ) :
    (∫⁻ x in flagCube m, flagSliceTerm R S L B x) * flagCrossDensity R S ≤
      (∏ i, frobIndicator L (R i * (B i).map Int.cast * S i)) * flagCrossMass m L := by
  by_cases hp : flagCoprime B
  · by_cases hd : ∀ i, frob (R i * (B i).map Int.cast * S i) ≤ L
    · have h1 (i) : frobIndicator L (R i * (B i).map Int.cast * S i) = 1 :=
        by simp [frobIndicator, Set.indicator, hd i]
      simp only [flagSliceTerm, ite_eq_left hp, h1, Finset.prod_const_one, one_mul]
      refine flag_count_integral_volume (fun i => (B i).map Int.cast) R S L
        (fun i j k => ⟨B i j k,rfl⟩) ?_ hR hS hL
      intro i j hij
      have hh := rational_blocks_coprime (hp i j hij)
      have he (i) : ((B i).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) =
          (B i).map (Int.cast : ℤ → ℝ) := by ext; simp
      rwa [he,he] at hh
    · push Not at hd
      obtain ⟨i,hi⟩ := hd
      have hz (x : ∀ a, UpperEntries m ℝ a) : flagSliceTerm R S L B x = 0 := by
        rw [flagSliceTerm, ite_eq_left hp]
        refine (tsum_congr (g := fun _ => (0 : ℝ≥0∞)) ?_).trans (by simp)
        intro z
        apply Set.indicator_of_notMem
        intro he
        have h := (frob_block_le (flagTransport (fun j => (B j).map Int.cast) R S
          (fun a => (x a,z a))) i i).trans he
        simp only [flagTransport,flagConjugate_diag] at h
        exact hi.not_ge h
      simp only [hz,lintegral_zero,zero_mul,zero_le]
  · simp only [flagSliceTerm,ite_eq_right hp,lintegral_zero,zero_mul,zero_le]

theorem flag_summed_average {R S : FlagDiagonal m ℝ} {L : ℝ}
    (hR : ∀ i, (R i).det ≠ 0) (hS : ∀ i, (S i).det ≠ 0) (hL : 0 < L) :
    (∫⁻ x in flagCube m, flagSliceCount R S L x) * flagCrossDensity R S ≤
      (∏ i, ∑' B : Matrix (Fin (m i)) (Fin (m i)) ℤ,
        frobIndicator L (R i * B.map Int.cast * S i)) * flagCrossMass m L := by
  let _ : ∀ i, Countable (Matrix (Fin (m i)) (Fin (m i)) ℤ) := fun i =>
    inferInstanceAs (Countable (Fin (m i) → Fin (m i) → ℤ))
  unfold flagSliceCount
  rw [lintegral_tsum (f := flagSliceTerm R S L)
      (fun B => (measurable_flagSliceTerm R S L B).aemeasurable),
    ← ENNReal.tsum_mul_right]
  refine (ENNReal.tsum_le_tsum (flag_slice_term_integral hR hS hL)).trans ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (tsum_pi_prod_le (fun i (B : Matrix (Fin (m i)) (Fin (m i)) ℤ) =>
    frobIndicator L (R i * B.map Int.cast * S i))) _

end
end Matrices
