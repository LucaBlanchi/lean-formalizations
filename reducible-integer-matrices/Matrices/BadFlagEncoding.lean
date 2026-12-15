module

public import Matrices.BadFlagCountFin
public import Matrices.FlagDiagonalExact
public import Matrices.FlagRepresentative
public import Matrices.ConjugateEncoding
public import Matrices.FlagPrefixHeight
public import Matrices.ConjugateFrobBound
public import Matrices.RepresentativeConjugation
public import Matrices.IntegerIncidenceAverage
public import Matrices.PatternUpper

@[expose] public section


namespace Matrices
open Matrix Module Real MeasureTheory Polynomial Filter
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section
variable {r : ℕ}

def badPatternCount (n : ℕ) (k : Fin r → ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => HasBadPattern k A.charpoly)).card

theorem bad_flag_encoding (d : Fin r → ℕ) :
    let m := flagSizes d
    let n := ∑ i, m i
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ {T : ℝ} {G : OrderedSquare m ℝ},
      2 ≤ T → IsUnit G → ‖G‖ < 2 → ‖G⁻¹‖ < 2 →
      ∀ A : OrderedSquare m ℤ, (∀ i j, |(A i j : ℝ)| ≤ T) →
        HasBadPattern m (A.map (Int.castRingHom ℚ)).charpoly →
        ∃ γ : GL (Fin n) ℤ,
          let H := G * (integralGLMap _ γ).val
          let M := (γ⁻¹).val * A * γ.val
          qrUpper H ∈ flagReductionDomain d T B D ∧
          frob (H * M.map Int.cast * H⁻¹) ≤ 4 * (n : ℝ)^3 * T ∧ validFlagData m M ∧
          ¬ FullJointGalois m (fun i => ((flagBlockData m M).1 i).charpoly) := by
  intro m n
  obtain ⟨B,D,hB,hD,hr⟩ := adapted_flag_representative d (one_le_flagHeightConstant n) (n^2)
  refine ⟨B,D,hB,hD,?_⟩
  rintro T G hT hu h hi A hA ⟨f,hf,hc,he,hbad⟩
  have ht : 1 ≤ T := by linarith
  let W := flagKernel (A.map (Int.castRingHom ℚ)).toLin' f
  have hp := flag_prefix_height (zero_le_one.trans ht) hA (fun j => (hf j).1) hc he
  have hd (j : ℕ) : finrank ℚ (W j) = ∑ i with i.val < j, m i := by
    simpa only [fun i => (hf i).2] using (hp j).1
  have hh (i : Fin r) : rationalHeight (W i.val) ≤ flagHeightConstant n * T^(n^2) := by
    let s := ∑ j : Fin r with j.val < i.val, (f j).natDegree
    have hs : s ≤ n := by
      rw [show s = finrank ℚ (W i.val) from (hp i.val).1.symm]
      simpa using (W i.val).finrank_le
    exact (hp i.val).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht (show s * (n-s) ≤ n^2 by
        rw [sq]; exact Nat.mul_le_mul hs (Nat.sub_le _ _)))
      (zero_le_one.trans (one_le_flagHeightConstant n)))
  obtain ⟨γ,hq,hs⟩ := hr W (flagKernel_mono _ _) hd hT hh hu h hi
  refine ⟨γ,hq,?_,flag_coprime_conjugate m A γ f hs hc,fun hgood =>
    hbad ⟨_,flag_diagonal_exact m (fun i => Nat.succ_pos _) A γ f hf hc he hs,hgood⟩⟩
  have eq := integer_representative_conjugation hu.unit γ A
  exact (congrArg frob eq).le.trans (averaging_conjugate_norm G (A.map (Int.castRingHom ℝ))
    (zero_le_one.trans ht) h hi hA)

theorem bad_flag_pointwise {d : Fin r → ℕ} (b : Body) {T L B D : ℝ}
    (G : OrderedSquare (flagSizes d) ℝ)
    (henc : ∀ A : OrderedSquare (flagSizes d) ℤ, (∀ i j, |(A i j : ℝ)| ≤ T) →
      HasBadPattern (flagSizes d) (A.map (Int.castRingHom ℚ)).charpoly →
      ∃ γ : GL (Fin (∑ i, flagSizes d i)) ℤ,
        let H := G * (integralGLMap _ γ).val
        let M := (γ⁻¹).val * A * γ.val
        qrUpper H ∈ flagReductionDomain d T B D ∧
        frob (H * M.map Int.cast * H⁻¹) ≤ L ∧ validFlagData (flagSizes d) M ∧
        ¬ FullJointGalois (flagSizes d) (fun i => ((flagBlockData (flagSizes d) M).1 i).charpoly)) :
    (badPatternCount (∑ i, flagSizes d i) (flagSizes d) b T : ℝ≥0∞) ≤
      ∑' γ : GL (Fin (∑ i, flagSizes d i)) ℤ, (qrUpper ⁻¹' flagReductionDomain d T B D).indicator
        (badFlagCountFin (flagSizes d) L) (G * (integralGLMap _ γ).val) := by
  classical
  let m := flagSizes d
  let n := ∑ i, m i
  let s := family b T (fun A : Mat n => HasBadPattern m A.charpoly)
  have hl (i : s) : ∃ Z : OrderedSquare m ℤ, Z.map (Int.castRingHom ℚ) = i.val ∧
      ∀ j k, |(Z j k : ℝ)| ≤ T := by
    choose z hz hb using (mem_family.mp i.property).1.1
    exact ⟨Matrix.of z,Matrix.ext fun j k => (hz j k).symm,hb⟩
  choose A ha hb using hl
  have hi : Function.Injective A := by
    intro i j h
    apply Subtype.ext
    rw [← ha i, ← ha j, h]
  have hs (i : s) : HasBadPattern m ((A i).map (Int.castRingHom ℚ)).charpoly := by
    rw [ha i]
    exact (mem_family.mp i.property).2
  choose γ hd hv using fun i : s => henc (A i) (hb i) (hs i)
  have he := conjugate_encoding_injective A hi γ
  change (s.card : ℝ≥0∞) ≤ _
  rw [← Fintype.card_coe]
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.univ.image γ))
  have hsum := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ.image γ)
    (fun _ hi => Finset.mem_image_of_mem γ hi) (fun _ => (1 : ℝ≥0∞))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] at hsum
  rw [← hsum]
  apply Finset.sum_le_sum
  intro g hg
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
  rw [Set.indicator_of_mem (show G * (integralGLMap _ (γ i)).val ∈
    qrUpper ⁻¹' flagReductionDomain d T B D from hd i)]
  let F := Finset.univ.filter fun j => γ j = γ i
  let M := fun j : F => ((γ j.val)⁻¹).val * A j.val * (γ j.val).val
  have hg (j : F) : γ j.val = γ i := (Finset.mem_filter.mp j.property).2
  have hm : Function.Injective M := by
    intro j j' heq
    exact Subtype.ext (he (Prod.ext ((hg j).trans (hg j').symm) heq))
  change (F.card : ℝ≥0∞) ≤ _
  rw [← Fintype.card_coe]
  refine badFlagCountFin_card_le m _ M hm ?_ (fun j => (hv j.val).2.1) (fun j => (hv j.val).2.2)
  intro j
  rw [← hg j]
  exact (hv j.val).1

end
end Matrices
