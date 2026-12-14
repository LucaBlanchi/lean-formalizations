module

public import AiMath.QuantumTranslate
public import AiMath.QuantumUniversalUpper

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators MatrixOrder ComplexOrder
open Matrix Filter Topology OdlyzkoPoonen

theorem translated_mass {ι : Type} [Fintype ι] {n q : ℕ}
    (ψ : Cube n → ι → ℂ) (hψ : ∀ x, ∑ i, Complex.normSq (ψ x i) = 1)
    (w : ι → RetainedFourier n q → ℂ)
    (hw : ∀ i x, ∑ S, w i S * (walsh S.val x:ℂ) = ψ x i)
    (c : ℝ) (hc : ∑ _a : Cube n, c^2 = 1) :
    (∑ S, ∑ j, Complex.normSq (translatedColumns w c j S)) = 1 := by
  let V := translatedColumns w c
  let b : RetainedFourier n q → ℂ := fun _ => 1
  have hb : V *ᵥ b = fun j => (c:ℂ)*ψ (cubeTranslate j.2 (fun _ => false)) j.1 := by
    simpa [walsh,bitSign,b,V] using translated_state ψ w hw c (fun _ => false)
  have hm : (∑ j,Complex.normSq ((V *ᵥ b) j)) = 1 := by
    rw [hb,Fintype.sum_prod_type,Finset.sum_comm,← hc]
    apply Finset.sum_congr rfl
    intro a _
    simp only [map_mul,Complex.normSq_ofReal,← Finset.mul_sum,hψ,mul_one,pow_two]
  have hg : ((∑ j,Complex.normSq ((V *ᵥ b) j) : ℝ) : ℂ) =
      star b ⬝ᵥ ((Vᴴ*V) *ᵥ b) := by
    calc
      _ = star (V *ᵥ b) ⬝ᵥ (V *ᵥ b) := by
        simp [dotProduct,Complex.normSq_eq_conj_mul_self]
      _ = _ := by rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
  rw [hm,orthogonal_columns_gram V (translated_orthogonal w c)] at hg
  apply Complex.ofReal_injective
  simpa [dotProduct,Matrix.mulVec_diagonal,b,columnMass,V] using hg.symm

theorem universal_dominates_parallel {n q : ℕ} {e : ℝ}
    (he : e ∈ universalFeasibleErrors n q) (f : Cube n → Bool) : parallelError n q f ≤ e := by
  obtain ⟨he,m,r,_,hr,ψ,hψ,h⟩ := he
  choose w hw using fun i => retained_expansion _ (fourierSpace_mono hr (hψ.lowDegree i))
  let c := (Real.sqrt (Fintype.card (Cube n)))⁻¹
  have hc : ∑ _a : Cube n, c^2 = 1 := by
    have hn : (Fintype.card (Cube n):ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    dsimp [c]
    rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ hn]
  let V := translatedColumns w c
  choose H hH using fun a : Cube n => h (fun z => f (cubeTranslate a z))
  let G := control H
  let E0 := G.zeroᴴ*G.zero
  have hEc : (1-E0).PosSemidef := by
    have heq : 1-E0=G.oneᴴ*G.one := by
      exact sub_eq_of_eq_add' G.complete.symm
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  obtain ⟨u,E,_,hu,hE,hEc',hp⟩ := canonical_real_measurement V (translated_orthogonal w c)
    (translated_mass ψ hψ.normalized w hw c hc) E0 (Matrix.posSemidef_conjTranspose_mul_self _) hEc
  apply parallelError_le_canonical n q f u hu E hE hEc' e he
  intro x
  have hp0 : canonicalParallelAcceptance q E u x =
      ∑ a, c^2 * acceptance (H a).zero ψ (cubeTranslate a x) := by
    have hx := hp (fun S => walsh S.val x)
    have hb := congrArg Complex.re (normSq_sum_gram G.zero
      (V *ᵥ fun S => (walsh S.val x:ℂ)))
    simp only [Complex.ofReal_re] at hb
    refine hx.symm.trans (hb.symm.trans ?_)
    dsimp only [V]
    rw [translated_state ψ w hw c x]
    exact translated_probability (fun a => (H a).zero) ψ c x
  rw [hp0]
  have hh (a : Cube n) : c^2*(if f x then acceptance (H a).zero ψ (cubeTranslate a x)
      else 1-acceptance (H a).zero ψ (cubeTranslate a x)) ≤ c^2*e := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have ht : cubeTranslate a (cubeTranslate a x) = x := by
      funext i
      simp only [cubeTranslate]
      cases a i <;> cases x i <;> rfl
    have ha := hH a (cubeTranslate a x)
    rw [ht] at ha
    split <;> rename_i hf <;> simp [hf] at ha
    · exact ha
    · linarith [hψ.output_probabilities (H a) (cubeTranslate a x)]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => hh a)
  rw [← Finset.sum_mul,hc,one_mul] at hs
  split <;> rename_i hf
  · simpa only [hf,ite_true] using hs
  · simpa only [ite_eq_right hf,mul_sub,mul_one,Finset.sum_sub_distrib,hc] using hs

theorem universalError_ratio_tendsto (q : ℕ → ℕ)
    (hq : ∀ᶠ n in atTop, q n < n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => universalError n (q n)/(missingFraction n (q n)/2)) atTop (𝓝 1) := by
  have hu : Tendsto (fun n => 1/(1-missingFraction n (q n))) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub hg) (by norm_num : (1:ℝ)-0≠0)
    change Tendsto (fun n => (1:ℝ)/(1-missingFraction n (q n))) atTop (𝓝 ((1:ℝ)/(1-0))) at hh
    simpa only [sub_zero,div_one] using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (worstParallelError_ratio_tendsto q hq hg) hu
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (div_nonneg (missingFraction_nonneg _ _) (by norm_num))
    apply le_csInf (show (universalFeasibleErrors n (q n)).Nonempty from ⟨_,universal_upper _ _⟩)
    intro e he
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨f,rfl⟩
    exact universal_dominates_parallel he f
  · filter_upwards [hq] with n hn
    have hp : 0 < missingFraction n (q n) := by
      rw [missingFraction_eq_binomialTail]
      exact binomialTail_pos hn
    have hα := sub_pos.mpr (missingFraction_lt_one n (q n))
    have hh := csInf_le (show BddBelow (universalFeasibleErrors n (q n)) from
      ⟨0,fun _ h => h.1⟩) (universal_upper n (q n))
    rw [retainedFraction_one_sub_missing] at hh
    apply (div_le_iff₀ (by positivity : 0 < missingFraction n (q n)/2)).mpr
    apply hh.trans
    exact le_of_eq (by field_simp [hα.ne']; ring)

#print axioms universalError_ratio_tendsto
end AiMath.Quantum
