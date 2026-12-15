module

public import Matrices.ConjugateEncoding
public import Matrices.PrimaryCountMultiplicity
public import Matrices.AdaptedQRRepresentative
public import Matrices.RemainderError
public import Matrices.CyclicFlagHeight
public import Matrices.UnimodularPrimaryBlocks
public import Matrices.ConjugateFrobBound
public import Matrices.RepresentativeConjugation
public import Matrices.Exponent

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

def validCyclic (m k l : ℕ) (H : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (L : ℝ) (M : Matrix (Fin (k+l)) (Fin (k+l)) ℤ) : Prop :=
  let N := M.submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
  frob (H * M.map Int.cast * H⁻¹) ≤ L ∧ N.toBlocks₂₁ = 0 ∧
    validPrimaryBlocks m N

private theorem cyclic_encoding (m k l : ℕ) (hl : l+1 = (m+1)*(k+1)) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ {T : ℝ}
      {G : Matrix (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1))) ℝ},
      2 ≤ T → IsUnit G → ‖G‖ < 2 → ‖G⁻¹‖ < 2 →
      ∀ A : Matrix (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1))) ℤ,
        (∀ i j, |(A i j : ℝ)| ≤ T) →
        CyclicPower (n := k+1+l) (m+2) (A.map (Int.castRingHom ℚ)) →
        ∃ γ : GL (Fin ((k+1)+(l+1))) ℤ,
          qrUpper (G * (integralGLMap _ γ).val) ∈
            twoBlockReductionDomain (k+1) (l+1) (B*log T) D ∧
          validCyclic m (k+1) (l+1) (G * (integralGLMap _ γ).val)
            (4*(((k+1)+(l+1) : ℕ) : ℝ)^3*T) ((γ⁻¹).val * A * γ.val) := by
  obtain ⟨B,D,hB,hD,hr⟩ := adapted_qr_representative k l
    (one_le_flagHeightConstant ((k+1)+(l+1)))
  refine ⟨B,D,hB,hD,?_⟩
  rintro T G hT hu h hi A hA ⟨f,hf,hfi,_,hchar,hmin⟩
  have ht : 0 ≤ T := by linarith
  have hk : f.natDegree = k+1 := by
    have hh := congrArg natDegree hchar
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_pow] at hh
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m+2)
    rw [← hh]
    nlinarith
  obtain ⟨hd,hh⟩ := cyclic_flag_height ht hA hf hfi hchar hmin
  rw [hk, ← hl] at hh
  obtain ⟨γ,hq,hs⟩ := hr _ (hd.trans hk) hT hh hu h hi
  obtain ⟨hz,hf',hg',hp⟩ :=
    unimodular_primary_blocks A γ hfi hchar hf hk.symm (by omega) hmin hs
  refine ⟨γ,hq,?_,hz,?_⟩
  · have eq := integer_representative_conjugation hu.unit γ A
    exact (congrArg frob eq).le.trans (averaging_conjugate_norm G (A.map (Int.castRingHom ℝ))
      ht h hi hA)
  · let σ : Fin (k+1) ⊕ Fin (l+1) ≃ Fin ((k+1)+(l+1)) := finSumFinEquiv
    let N := ((γ⁻¹).val * A * γ.val).submatrix σ σ
    have he := congrArg (fun M => Matrix.map M (Int.castRingHom ℚ)) (fromBlocks_toBlocks N)
    simp only [show N.toBlocks₂₁ = 0 from hz, Matrix.fromBlocks_map,
      Matrix.map_zero _ (map_zero (Int.castRingHom ℚ))] at he
    change validPrimaryBlocks m N
    unfold validPrimaryBlocks primaryUpper
    simp only [Set.mem_ofPred_eq, he, show (N.toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly = f from hf']
    exact ⟨⟨hfi,hg'⟩,hp⟩

private theorem cyclic_pointwise (m k l : ℕ) (b : Body) {T L R D : ℝ}
    (G : Matrix (Fin (k+(l+1))) (Fin (k+(l+1))) ℝ)
    (henc : ∀ A : Matrix (Fin (k+(l+1))) (Fin (k+(l+1))) ℤ, (∀ i j, |(A i j : ℝ)| ≤ T) →
      CyclicPower (n := k+l) (m+2) (A.map (Int.castRingHom ℚ)) →
      ∃ γ : GL (Fin (k+(l+1))) ℤ,
        qrUpper (G * (integralGLMap _ γ).val) ∈ twoBlockReductionDomain k (l+1) R D ∧
        validCyclic m k (l+1) (G * (integralGLMap _ γ).val) L ((γ⁻¹).val * A * γ.val)) :
    (cyclicCount (k+l) (m+2) b T : ℝ≥0∞) ≤
      ∑' γ : GL (Fin (k+(l+1))) ℤ, (qrUpper ⁻¹' twoBlockReductionDomain k (l+1) R D).indicator
        (primaryBlockCountFin m k (l+1) L) (G * (integralGLMap _ γ).val) := by
  classical
  let s := family b T (fun A : Mat (k+(l+1)) => CyclicPower (n := k+l) (m+2) A)
  choose A ha hb using fun i : s => region_int (mem_family.mp i.property).1
  have hi : Function.Injective A := by
    intro i j h
    apply Subtype.ext
    rw [← ha i, ← ha j, h]
  have hs (i : s) : CyclicPower (n := k+l) (m+2) ((A i).map (Int.castRingHom ℚ)) := by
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
    qrUpper ⁻¹' twoBlockReductionDomain k (l+1) R D from hd i)]
  let F := Finset.univ.filter fun j => γ j = γ i
  let M := fun j : F => ((γ j.val)⁻¹).val * A j.val * (γ j.val).val
  have hg (j : F) : γ j.val = γ i := (Finset.mem_filter.mp j.property).2
  have hm : Function.Injective M := by
    intro j j' heq
    exact Subtype.ext (he (Prod.ext ((hg j).trans (hg j').symm) heq))
  have hv' (j : F) : validCyclic m k (l+1) (G * (integralGLMap _ (γ i)).val) L (M j) := by
    rw [← hg j]
    exact hv j.val
  change (F.card : ℝ≥0∞) ≤ _
  rw [← Fintype.card_coe]
  exact primaryBlockCountFin_card_le m _ M hm (fun j => (hv' j).1) (fun j => (hv' j).2.1)
    (fun j => (hv' j).2.2)

/-- The cyclic primary count before weakening the exponent. -/
theorem cyclic_count_fixed (m k l : ℕ) (hl : l+1 = (m+1)*(k+1)) (b : Body) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
    (cyclicCount (k+1+l) (m+2) b T : ℝ) ≤
      C * T^((k+1)^2+((l+1)^2-(l+1))+((k+1)*(l+1)+(k+1)*((k+1)-1)/2)) * log T := by
  let n := (k+1)+(l+1)
  let c := 4 * (n : ℝ)^3
  have hc : 1 ≤ c := by
    have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by unfold n; omega)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hn)
  obtain ⟨B,D,hB,hD,henc⟩ := cyclic_encoding m k l hl
  obtain ⟨C,hC,hupper⟩ := primary_integral_upper m k l hc hB hD
  obtain ⟨Ω,_,_,hp,hf,hΩ,hav⟩ := integer_incidence_average n
  let μ := matrixVolume (Fin n) (Fin n) Ω
  have hμ : 0 < μ.toReal := ENNReal.toReal_pos hp.ne' hf
  refine ⟨C / μ.toReal, div_pos hC hμ, ?_⟩
  intro T hT
  let S := qrUpper ⁻¹' twoBlockReductionDomain (k+1) (l+1) (B*log T) D
  have hs : MeasurableSet S := (twoBlockReductionDomain_measurable _ _ _ _).preimage measurable_qrUpper
  have ht : 1 ≤ T := by linarith
  have h := hav (c := (cyclicCount (k+1+l) (m+2) b T : ℝ≥0∞)) hs
    (measurable_primaryBlockCountFin m (k+1) (l+1) (c*T)) (fun G hG =>
      cyclic_pointwise m (k+1) l b G (henc hT (hΩ G hG).1 (hΩ G hG).2.1 (hΩ G hG).2.2))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans (hupper ht))
  have ht' := log_nonneg ht
  have ht0 := zero_le_one.trans ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact (le_div_iff₀ hμ).mpr hr

theorem cyclic_count_upper (n m : ℕ) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T →
    (cyclicCount n (m+2) b T : ℝ) ≤ C * T^((n+1)^2+3-2*(n+1)) * log T := by
  by_cases h : ∃ k : ℕ, 2 ≤ k ∧ n+1 = (m+2)*k
  · obtain ⟨k,hk,hn⟩ := h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hpos : 0 < (m+1)*(k+1) := by positivity
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    change 2 ≤ k+1 at hk
    change (m+1)*(k+1) = l+1 at hl
    change n+1 = (m+2)*(k+1) at hn
    have hkl : k+1 ≤ l+1 := by rw [← hl]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hn' : n = k+1+l := by rw [Nat.succ_mul (m+1), hl] at hn; omega
    subst n
    obtain ⟨C,hC,hc⟩ := cyclic_count_fixed m k l hl.symm b
    refine ⟨C,hC.le,?_⟩
    intro T hT
    have ht : 1 ≤ T := by linarith
    have he := cyclic_exponent_le (n := k+1+l+1) hk hkl (by omega)
    have heq : (k+1+l+1)^2 = (k+1)^2 + (l+1)^2 + (k+1)*(l+1) + (k+1)*(l+1) := by ring
    have hsq : l+1 ≤ (l+1)^2 := by nlinarith
    exact (hc hT).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hC.le) (log_nonneg ht))
  · refine ⟨0, le_rfl, ?_⟩
    intro T _
    have hz : family b T (fun A : Mat (n+1) => CyclicPower (m+2) A) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro A ha
      obtain ⟨f,_,_,hk,hc,_⟩ := (mem_family.mp ha).2
      have hd := congrArg natDegree hc
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_pow] at hd
      exact h ⟨_,hk,hd⟩
    simp [cyclicCount,hz]

open Filter in
theorem cyclic_upper (n : ℕ) (b : Body) : CyclicUpper n b := by
  choose C hC hc using fun m => cyclic_count_upper n m b
  let I := Finset.Icc 2 ((n+1)/2)
  refine ⟨∑ m ∈ I, C (m-2), Finset.sum_nonneg (fun _ _ => hC _), ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT m hm
  have hh := hc (m-2) hT
  rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1] at hh
  have ht : 1 ≤ T := by linarith
  have ht0 := zero_le_one.trans ht
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun m => C (m-2)) (fun _ _ => hC _) hm) (by positivity))
      (log_nonneg ht))

end
end Matrices
