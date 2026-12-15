module

public import Matrices.ConjugateEncoding
public import Matrices.TwoBlockCountMultiplicity
public import Matrices.AdaptedQRRepresentative
public import Matrices.SplitCount
public import Matrices.CoprimeFlagHeight
public import Matrices.UnimodularCoprimeBlocks
public import Matrices.ConjugateFrobBound
public import Matrices.RepresentativeConjugation
public import Matrices.TwoBlockIntegralUpper

@[expose] public section


namespace Matrices
open Matrix Module Real MeasureTheory Polynomial
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section

private theorem card_le_tsum_fibers {I Γ : Type*} [Fintype I] [DecidableEq Γ]
    (γ : I → Γ) (f : Γ → ℝ≥0∞)
    (h : ∀ g ∈ Finset.univ.image γ,
      ((Finset.univ.filter fun i => γ i = g).card : ℝ≥0∞) ≤ f g) :
    (Fintype.card I : ℝ≥0∞) ≤ ∑' g, f g := by
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.univ.image γ))
  refine le_trans ?_ (Finset.sum_le_sum h)
  have he := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ.image γ)
    (fun _ hi => Finset.mem_image_of_mem γ hi) (fun _ => (1 : ℝ≥0∞))
  simpa using he.symm.le

private theorem region_int {n : ℕ} {T : ℝ} {b : Body} {A : Mat n} (ha : InRegion b T A) :
    ∃ Z : Matrix (Fin n) (Fin n) ℤ, Z.map (Int.castRingHom ℚ) = A ∧
      ∀ i j, |(Z i j : ℝ)| ≤ T := by
  choose z hz hb using ha.1
  exact ⟨Matrix.of z, Matrix.ext fun i j => (hz i j).symm, hb⟩

def validSplit (k l : ℕ) (H : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (L : ℝ) (M : Matrix (Fin (k+l)) (Fin (k+l)) ℤ) : Prop :=
  let N := M.submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
  frob (H * M.map Int.cast * H⁻¹) ≤ L ∧ N.toBlocks₂₁ = 0 ∧
    IsCoprime (N.toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly
      (N.toBlocks₂₂.map (Int.castRingHom ℚ)).charpoly

private theorem split_encoding (k l : ℕ) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ {T : ℝ}
      {G : Matrix (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1))) ℝ},
      2 ≤ T → IsUnit G → ‖G‖ < 2 → ‖G⁻¹‖ < 2 →
      ∀ A : Matrix (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1))) ℤ,
        (∀ i j, |(A i j : ℝ)| ≤ T) →
        HasSplit (k+1) (l+1) (A.map (Int.castRingHom ℚ)).charpoly →
        ∃ γ : GL (Fin ((k+1)+(l+1))) ℤ,
          qrUpper (G * (integralGLMap _ γ).val) ∈
            twoBlockReductionDomain (k+1) (l+1) (B*log T) D ∧
          validSplit (k+1) (l+1) (G * (integralGLMap _ γ).val)
            (4*(((k+1)+(l+1) : ℕ) : ℝ)^3*T) ((γ⁻¹).val * A * γ.val) := by
  obtain ⟨B,D,hB,hD,hr⟩ := adapted_qr_representative k l
    (one_le_flagHeightConstant ((k+1)+(l+1)))
  refine ⟨B,D,hB,hD,?_⟩
  rintro T G hT hu h hi A hA ⟨f,g,hf,hg,hc,hk,hl,he⟩
  have ht : 0 ≤ T := by linarith
  obtain ⟨_,hd,hh⟩ := coprime_flag_height ht hA hg hc he.symm
  rw [hk,hl] at hh
  obtain ⟨γ,hq,hs⟩ := hr _ (hd.trans hk) hT hh hu h hi
  obtain ⟨hz,hf',hg'⟩ := unimodular_coprime_blocks A γ hc he.symm hf hs
  refine ⟨γ,hq,?_,hz,?_⟩
  · have eq := integer_representative_conjugation hu.unit γ A
    exact (congrArg frob eq).le.trans (averaging_conjugate_norm G (A.map (Int.castRingHom ℝ))
      ht h hi hA)
  · rw [hf',hg']
    exact hc
private theorem split_pointwise {k l : ℕ} (b : Body) {T L R D : ℝ}
    (G : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (henc : ∀ A : Matrix (Fin (k+l)) (Fin (k+l)) ℤ, (∀ i j, |(A i j : ℝ)| ≤ T) →
      HasSplit k l (A.map (Int.castRingHom ℚ)).charpoly →
      ∃ γ : GL (Fin (k+l)) ℤ,
        qrUpper (G * (integralGLMap _ γ).val) ∈ twoBlockReductionDomain k l R D ∧
        validSplit k l (G * (integralGLMap _ γ).val) L ((γ⁻¹).val * A * γ.val)) :
    (splitDegreeCount (k+l) k l b T : ℝ≥0∞) ≤
      ∑' γ : GL (Fin (k+l)) ℤ, (qrUpper ⁻¹' twoBlockReductionDomain k l R D).indicator
        (twoBlockCountFin k l L) (G * (integralGLMap _ γ).val) := by
  classical
  let s := family b T (fun A : Mat (k+l) => HasSplit k l A.charpoly)
  choose A ha hb using fun i : s => region_int (mem_family.mp i.property).1
  have hi : Function.Injective A := by
    intro i j h
    apply Subtype.ext
    rw [← ha i, ← ha j, h]
  have hs (i : s) : HasSplit k l ((A i).map (Int.castRingHom ℚ)).charpoly := by
    rw [ha i]
    exact (mem_family.mp i.property).2
  choose γ hd hv using fun i : s => henc (A i) (hb i) (hs i)
  have he := conjugate_encoding_injective A hi γ
  change (s.card : ℝ≥0∞) ≤ _
  rw [← Fintype.card_coe]
  apply card_le_tsum_fibers γ
  intro g hg
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
  rw [Set.indicator_of_mem (show G * (integralGLMap _ (γ i)).val ∈
    qrUpper ⁻¹' twoBlockReductionDomain k l R D from hd i)]
  let F := Finset.univ.filter fun j => γ j = γ i
  let M := fun j : F => ((γ j.val)⁻¹).val * A j.val * (γ j.val).val
  have hg (j : F) : γ j.val = γ i := (Finset.mem_filter.mp j.property).2
  have hm : Function.Injective M := by
    intro j j' heq
    exact Subtype.ext (he (Prod.ext ((hg j).trans (hg j').symm) heq))
  have hv' (j : F) : validSplit k l (G * (integralGLMap _ (γ i)).val) L (M j) := by
    rw [← hg j]
    exact hv j.val
  change (F.card : ℝ≥0∞) ≤ _
  rw [← Fintype.card_coe]
  exact twoBlockCountFin_card_le _ M hm (fun j => (hv' j).1) (fun j => (hv' j).2.1)
    (fun j => (hv' j).2.2)

/-- The coprime two-factor upper bound, for both the box and Frobenius ball. -/
theorem splitDegreeCount_upper (k l : ℕ) (b : Body) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
    (splitDegreeCount ((k+1)+(l+1)) (k+1) (l+1) b T : ℝ) ≤
      C * T^(((k+1)+(l+1))^2-(k+1)*(l+1)) * log T := by
  let n := (k+1)+(l+1)
  let c := 4 * (n : ℝ)^3
  have hc : 0 < c := by unfold c n; positivity
  obtain ⟨B,D,hB,hD,henc⟩ := split_encoding k l
  obtain ⟨C,hC,hupper⟩ := two_block_integral_upper k l hc hB hD
  obtain ⟨Ω,_,_,hp,hf,hΩ,hav⟩ := integer_incidence_average n
  let m := matrixVolume (Fin n) (Fin n) Ω
  have hm : 0 < m.toReal := ENNReal.toReal_pos hp.ne' hf
  refine ⟨C / m.toReal, div_pos hC hm, ?_⟩
  intro T hT
  let S := qrUpper ⁻¹' twoBlockReductionDomain (k+1) (l+1) (B*log T) D
  have hs : MeasurableSet S := (twoBlockReductionDomain_measurable _ _ _ _).preimage measurable_qrUpper
  have ht : 1 ≤ T := by linarith
  have h := hav (c := (splitDegreeCount n (k+1) (l+1) b T : ℝ≥0∞)) hs
    (measurable_twoBlockCountFin (k+1) (l+1) (c*T)) (fun G hG =>
      split_pointwise b G (henc hT (hΩ G hG).1 (hΩ G hG).2.1 (hΩ G hG).2.2))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans (hupper ht))
  have ht' := log_nonneg ht
  have ht0 := zero_le_one.trans ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hr
  have he : ((k+1)+(l+1))^2-(k+1)*(l+1) = (k+1)^2+(l+1)^2+(k+1)*(l+1) := by
    rw [Nat.sub_eq_of_eq_add (by ring :
      ((k+1)+(l+1))^2 = (k+1)^2+(l+1)^2+(k+1)*(l+1)+(k+1)*(l+1))]
  rw [he, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact (le_div_iff₀ hm).mpr hr

end
end Matrices
