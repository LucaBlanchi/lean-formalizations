module

public import AiMath.QuantumTailThresholdNormalization
public import AiMath.QuantumTheorem3

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

noncomputable def sosErrorProfile (n q : ℕ) : ℝ :=
  worstSOSError (LinearMap.range (cutoffMatrix n q).mulVecLin)

theorem quantum_isSOS_mono {n q r : ℕ} (hqr : q≤r) {p : Cube n → ℝ}
    (hp : isSOS (LinearMap.range (cutoffMatrix n q).mulVecLin) p) :
    isSOS (LinearMap.range (cutoffMatrix n r).mulVecLin) p := by
  obtain ⟨m,v,hv,he⟩ := (fourier_complexSOS_iff n q p).mpr hp
  exact (fourier_complexSOS_iff n r p).mp ⟨m,v,fun j => fourierSpace_mono hqr (hv j),he⟩

theorem sosErrorProfile_antitone (n : ℕ) : Antitone (sosErrorProfile n) := by
  intro q r hqr
  have hfeas (f : Cube n → Bool) :
      sosFeasibleErrors (LinearMap.range (cutoffMatrix n q).mulVecLin) f ⊆
      sosFeasibleErrors (LinearMap.range (cutoffMatrix n r).mulVecLin) f := by
    rintro e ⟨p,hp,hpc,he⟩
    exact ⟨p,quantum_isSOS_mono hqr hp,quantum_isSOS_mono hqr hpc,he⟩
  have herror (f : Cube n → Bool) :
      sosError (LinearMap.range (cutoffMatrix n r).mulVecLin) f ≤
      sosError (LinearMap.range (cutoffMatrix n q).mulVecLin) f := by
    apply le_csInf ⟨1,quantum_sos_one_feasible n q f⟩
    intro e he
    exact csInf_le (sosFeasibleErrors_bddBelow _ f) (hfeas f he)
  have hb : BddAbove (Set.range (sosError (LinearMap.range (cutoffMatrix n q).mulVecLin))) := by
    refine ⟨1,?_⟩
    rintro e ⟨f,rfl⟩
    exact csInf_le (sosFeasibleErrors_bddBelow _ f) (quantum_sos_one_feasible n q f)
  unfold sosErrorProfile worstSOSError
  apply csSup_le (Set.range_nonempty _)
  rintro e ⟨f,rfl⟩
  exact (herror f).trans (le_csSup hb ⟨f,rfl⟩)

/-- The actual SOS optimum has global quadratic-tail envelopes. -/
theorem sosErrorProfile_bounds (n q : ℕ) :
    (1/32:ℝ)*(binomialTail n q)^2 ≤ sosErrorProfile n q ∧
    sosErrorProfile n q ≤ 2*(binomialTail n q)^2 := by
  obtain ⟨l,hl,heq,hmax,hlo,hhi⟩ := quantum_theorem_three n q
  rw [missingFraction_eq_binomialTail] at hlo hhi
  refine ⟨by simpa [sosErrorProfile,div_eq_mul_inv,mul_comm] using hlo,?_⟩
  apply (hhi.trans (min_le_right _ _)).trans
  have hd : (1/2:ℝ) ≤ (binomialTail n q)^2+(1-binomialTail n q)^2 := by
    nlinarith [sq_nonneg (binomialTail n q-1/2)]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hd)).mpr
  have hm := mul_le_mul_of_nonneg_left hd (sq_nonneg (binomialTail n q))
  nlinarith

theorem sosErrorProfile_full (n : ℕ) : sosErrorProfile n n≤0 := by
  have h := (sosErrorProfile_bounds n n).2
  have hz : binomialTail n n=0 := by
    have he (w : Fin n → Bool) : ¬ n<OdlyzkoPoonen.trueBitCount w := by
      have hc : OdlyzkoPoonen.trueBitCount w≤n := by
        unfold OdlyzkoPoonen.trueBitCount
        exact (Finset.card_filter_le _ _).trans (by simp)
      omega
    simp [binomialTail,OdlyzkoPoonen.uniformProbability,he]
  simpa [hz] using h

/-- The moderate-error SOS threshold has the coefficient 1/2 in §4,
for the literal low-degree sums-of-squares optimum. -/
theorem sosThreshold_moderate_limit (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop)
    (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (normalizedProfileThreshold sosErrorProfile L) atTop (𝓝 (1/2)) := by
  apply normalizedProfileThreshold_tendsto_of_brackets sosErrorProfile L (by norm_num) hL
  · intro t ht htd
    have he : ∀ᶠ n in atTop, (1/32:ℝ)*(binomialTail n (moderateBudget t L n))^2≤
        sosErrorProfile n (moderateBudget t L n) :=
      Eventually.of_forall (fun n => (sosErrorProfile_bounds n _).1)
    apply errorProfileThreshold_moderate_lower sosErrorProfile L ht (by norm_num : (0:ℝ)<1/32) 2
      hL hL0 sosErrorProfile_antitone sosErrorProfile_full he
    have hs := mul_self_lt_mul_self ht.le htd
    norm_num at ⊢
    nlinarith
  · intro t htd
    have ht : 0<t := lt_trans (by norm_num : (0:ℝ)<1/2) htd
    have he : ∀ᶠ n in atTop, sosErrorProfile n (moderateBudget t L n)≤
        (2:ℝ)*(binomialTail n (moderateBudget t L n))^2 :=
      Eventually.of_forall (fun n => (sosErrorProfile_bounds n _).2)
    apply errorProfileThreshold_moderate_upper sosErrorProfile L ht (by norm_num : (0:ℝ)<2) 2 hL hL0 he
    have hs := mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1/2) htd
    norm_num at ⊢
    nlinarith

#print axioms sosErrorProfile_antitone
#print axioms sosThreshold_moderate_limit
end AiMath.Quantum
