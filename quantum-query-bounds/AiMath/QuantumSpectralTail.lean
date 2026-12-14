module

public import AiMath.QuantumQueryTheorem2Bounds

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Filter Topology

/-- Squared counting norm of K applied to the missing-set indicator. -/
noncomputable def spectralTailMass {n : ℕ} (F : Cube n → ℝ) (q : ℕ) : ℝ :=
  ∑ S : Finset (Fin n), (∑ T : MissingFourier n q, (signFourierMatrix F S T.val)^2)^2

private theorem tail_blocks {n : ℕ} (F : Cube n → ℝ) (q : ℕ)
    (s ρ : ℝ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hm : spectralTailMass F q ≤ Fintype.card (MissingFourier n q) * ((1-ρ)*s^2)) :
    Matrix.trace (missingFourierMatrix F q * missingFourierMatrix F q) ≤
      Fintype.card (MissingFourier n q) * s ∧
    (∑ i, (∑ j, (crossFourierMatrix F q i j)^2)^2) ≤
      Fintype.card (MissingFourier n q) * ((1-ρ)*s^2) := by
  let v := fun S : Finset (Fin n) => ∑ T : MissingFourier n q, (signFourierMatrix F S T.val)^2
  let m : ℝ := Fintype.card (MissingFourier n q)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have split : (∑ i : RetainedFourier n q, (v i.val)^2) +
      (∑ i : MissingFourier n q, (v i.val)^2) ≤ m*((1-ρ)*s^2) := by
    rw [cutoff_fourier_sum_partition n q (fun S => (v S)^2)]
    exact hm
  refine ⟨?_, le_trans (le_add_of_nonneg_right (by positivity)) split⟩
  have ht : Matrix.trace (missingFourierMatrix F q * missingFourierMatrix F q) =
      ∑ i : MissingFourier n q, v i.val := by
    symm
    change (∑ i : MissingFourier n q, ∑ j : MissingFourier n q,
      (signFourierMatrix F i.val j.val)^2) =
      ∑ i : MissingFourier n q, ∑ j : MissingFourier n q,
        signFourierMatrix F i.val j.val * signFourierMatrix F j.val i.val
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have h := congrArg (fun M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ =>
      M i.val j.val) (signFourierMatrix_symmetric F)
    change signFourierMatrix F j.val i.val = signFourierMatrix F i.val j.val at h
    rw [h, pow_two]
  rw [ht]
  have hpart : (∑ i : MissingFourier n q, (v i.val)^2) ≤ m*s^2 :=
    calc
      _ ≤ m*((1-ρ)*s^2) := le_trans (le_add_of_nonneg_left (by positivity)) split
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hm0 hρ) (sq_nonneg s)]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (MissingFourier n q))
    (fun _ => (1:ℝ)) (fun i => v i.val)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at cs
  have hsq := cs.trans (mul_le_mul_of_nonneg_left hpart hm0)
  change _ ≤ m*s
  nlinarith [mul_nonneg hm0 hs]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem weight_gap
    (K : Matrix ι ι ℝ) (u : ι → ℝ) (c e γ ρ : ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hc0 : 0 ≤ c)
    (hu : ∑ i, (u i)^2 = 1) (hc : ∑ _ : ι, c^2 = 1)
    (hγ0 : 0 ≤ γ) (hρ : ρ < 1) (he : e ≤ γ)
    (hbias : (1-2*e)^2 ≤ ∑ i, ∑ j, u i * K i j * u j)
    (hgap : (∑ i, ∑ j, u i * K i j * u j) ≤
      (1-γ)*(∑ i, u i*c)^2 + ρ*(1-(1-γ)*(∑ i, u i*c)^2)) :
    (1-ρ)*(∑ i, (u i-c)^2) ≤ 8*γ := by
  let a := ∑ i, u i*c
  let Q := ∑ i, ∑ j, u i*K i j*u j
  have ha := constant_unit_overlap_bounds u c hu0 hc0 hu hc
  have ha0 : 0 ≤ a := ha.1
  have ha1 : a ≤ 1 := ha.2
  have ha2 : a^2 ≤ 1 := by nlinarith
  have hweak : Q ≤ a^2 + ρ*(1-a^2) := by
    have hg : Q ≤ (1-γ)*a^2 + ρ*(1-(1-γ)*a^2) := hgap
    have hn := mul_nonneg (mul_nonneg hγ0 (sq_nonneg a))
      (by linarith : 0 ≤ 1-ρ)
    nlinarith
  have hlower : 1-4*γ ≤ Q := by
    have hb : (1-2*e)^2 ≤ Q := hbias
    nlinarith [sq_nonneg e]
  rw [constant_unit_distance_square u c hu hc]
  change (1-ρ)*(2-2*a) ≤ 8*γ
  nlinarith [mul_nonneg (sub_nonneg.mpr hρ.le) (mul_nonneg ha0 (sub_nonneg.mpr ha1))]

private theorem matrix_tail_lower
    (J : Matrix ι ι ℝ) (H : Matrix κ κ ℝ) (X : Matrix ι κ ℝ)
    (G : Matrix ι ι ℝ) (u : ι → ℝ) (c γ ρ s : ℝ)
    (hJ : J.IsHermitian) (hH : H.IsHermitian)
    (hU : Matrix.fromBlocks J X X.transpose H *
      Matrix.fromBlocks J X X.transpose H = 1)
    (hG : G.PosSemidef) (hGc : (1-G).PosSemidef)
    (hu0 : ∀ i, 0 ≤ u i) (hc0 : 0 ≤ c)
    (hu : ∑ i, (u i)^2 = 1) (hc : ∑ _ : ι, c^2 = 1)
    (hγ0 : 0 ≤ γ) (hρ : ρ < 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hratio : γ ≤ c^2 * (Fintype.card κ : ℝ))
    (hdim : c^2 * (Fintype.card κ : ℝ) ≤ 2*γ)
    (hgap : (∑ i, ∑ j, u i * (J i j)^2 * u j) ≤
      (1-γ)*(∑ i, u i*c)^2 + ρ*(1-(1-γ)*(∑ i, u i*c)^2))
    (hF : Matrix.trace (H*H) ≤ (Fintype.card κ : ℝ)*s)
    (hX : (∑ i, (∑ j, (X i j)^2)^2) ≤ Fintype.card κ * ((1-ρ)*s^2)) :
    γ*(1-Real.sqrt s-8*s) ≤
      1-Matrix.trace ((G+G-1)*(Matrix.diagonal u * J * Matrix.diagonal u)) := by
  let m : ℝ := Fintype.card κ
  let bias := Matrix.trace ((G+G-1)*(Matrix.diagonal u * J * Matrix.diagonal u))
  let e := (1-bias)/2
  have htwo : 2*e = 1-bias := by dsimp [e]; ring
  by_cases he : e ≤ γ
  · let K : Matrix ι ι ℝ := Matrix.of fun i j => (J i j)^2
    have hQ : (1-2*e)^2 ≤ ∑ i, ∑ j, u i * K i j * u j := by
      have hb := binary_povm_weighted_bias_square_le J G u hJ hu0 hu hG hGc
      have hentry : (∑ i, ∑ j, u i*u j*(J i j)^2) =
          ∑ i, ∑ j, u i*K i j*u j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp [K]
        ring
      have heq : 1-2*e = bias := by rw [htwo]; ring
      rw [heq]
      exact hb.trans_eq hentry
    have hdist := weight_gap K u c e γ ρ
      hu0 hc0 hu hc hγ0 hρ he hQ hgap
    let b : ι → ℝ := fun i => (1-CFC.abs J) i i
    have hb0 : ∀ i, 0 ≤ b i := fun i =>
      (block_absolute_diagonal_defect_bound J H X hJ hU i).1
    have hbX : ∀ i, b i ≤ ∑ j, (X i j)^2 := fun i =>
      (block_absolute_diagonal_defect_bound J H X hJ hU i).2
    have hmass : (∑ i, (b i)^2) ≤ m*((1-ρ)*s^2) := by
      apply le_trans _ hX
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hb0 i) (hbX i) 2
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hloss : 2*c * Real.sqrt (∑ i, (b i)^2) * Real.sqrt (∑ i, (u i-c)^2) ≤ 8*γ*s := by
      have hsq : (2*c * Real.sqrt (∑ i, (b i)^2) * Real.sqrt (∑ i, (u i-c)^2))^2 ≤
          (8*γ*s)^2 := by
        simp only [mul_pow, Real.sq_sqrt (show 0 ≤ ∑ i, (b i)^2 by positivity),
          Real.sq_sqrt (show 0 ≤ ∑ i, (u i-c)^2 by positivity)]
        calc
          _ ≤ 2^2*c^2*(m*((1-ρ)*s^2))*(∑ i, (u i-c)^2) := by gcongr
          _ = 4*(c^2*m)*s^2*((1-ρ)*(∑ i, (u i-c)^2)) := by ring
          _ ≤ 4*(2*γ)*s^2*(8*γ) := by
            have hd : c^2*m ≤ 2*γ := hdim
            have hpos : 0 ≤ 1-ρ := by linarith
            gcongr
          _ = _ := by ring
      exact le_of_sq_le_sq hsq (by positivity)
    have hpert := nonnegative_diagonal_perturbation b u c hb0 hc0
    have herror : (∑ i, b i*(u i)^2) ≤ 1-bias := by
      simpa only [b, bias, mul_comm] using
        measurement_error_diagonal_defect_le J G u hJ hG hGc hu
    have htrace : (∑ i, b i) = m-Matrix.trace (CFC.abs H) :=
      block_involution_absolute_trace_defect J H X hJ hH hU
    have hHabs := hermitian_absolute_trace_le H hH s hs hF
    have hsumlower : m*(1-Real.sqrt s) ≤ ∑ i, b i := by
      rw [htrace]
      change Matrix.trace (CFC.abs H) ≤ m*Real.sqrt s at hHabs
      linarith
    have hroot : Real.sqrt s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs1
    have hmain := mul_le_mul_of_nonneg_left hsumlower (sq_nonneg c)
    have hlead := mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr hroot)
    change γ*(1-Real.sqrt s-8*s) ≤ 1-bias
    change γ*(1-Real.sqrt s) ≤ c^2*m*(1-Real.sqrt s) at hlead
    linarith
  · have hh : γ < e := lt_of_not_ge he
    change γ*(1-Real.sqrt s-8*s) ≤ 1-bias
    nlinarith [mul_nonneg hγ0 (Real.sqrt_nonneg s), mul_nonneg hγ0 hs]

/-- The parameter s bounds τ / √(1-ρ). The premise is squared to allow
direct use of the counting norm, without a division by the tail size. -/
theorem parallel_spectral_tail_lower {n : ℕ} (f : Cube n → Bool) (q : ℕ)
    (ρ s : ℝ) (hr : 0 ≤ ρ) (hr1 : ρ < 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hg : missingFraction n q ≤ 1/2)
    (hc : ∀ z : Cube n, z ≠ (fun _ => false) →
      realAutocorrelation (fun x => bitSign (f x)) z ≤ ρ)
    (hm : spectralTailMass (fun x => bitSign (f x)) q ≤
      Fintype.card (MissingFourier n q) * ((1-ρ)*s^2)) :
    missingFraction n q/2 * (1-Real.sqrt s-8*s) ≤ parallelAverageError n q f := by
  let F := fun x => bitSign (f x)
  have hF : ∀ x, F x*F x=1 := fun x => bitSign_sq (f x)
  have ratio := retained_missing_ratio_bounds n q hg
  obtain ⟨ht,hx⟩ := tail_blocks F q s ρ hs hr hm
  apply parallelAverageError_lower_of_canonical
  intro u G hu0 hu hG hGc
  rw [canonicalAverageError_eq_bias _ _ _ _ hu]
  have h := matrix_tail_lower
    (retainedFourierMatrix F q) (missingFourierMatrix F q) (crossFourierMatrix F q)
    G u (retainedUniformWeight n q) (missingFraction n q) ρ s
    (retainedFourierMatrix_isHermitian F q) (missingFourierMatrix_isHermitian F q)
    (cutoff_fourier_blocks_involution F q hF) hG hGc hu0
    (retainedUniformWeight_nonneg n q) hu (retainedUniformWeight_unit n q)
    (missingFraction_nonneg n q) hr1 hs hs1 ratio.1 ratio.2
    (retainedFourierMatrix_gap F q ρ hF hc u hu) ht hx
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- General spectral criterion for both optimized physical parallel errors. -/
theorem parallel_spectral_tail_limit (f : (n : ℕ) → Cube n → Bool) (q : ℕ → ℕ)
    (ρ s : ℕ → ℝ)
    (hq : ∀ᶠ n in atTop, q n < n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, 0 ≤ ρ n ∧ ρ n < 1 ∧ 0 ≤ s n ∧
      (∀ z : Cube n, z ≠ (fun _ => false) →
        realAutocorrelation (fun x => bitSign (f n x)) z ≤ ρ n) ∧
      spectralTailMass (fun x => bitSign (f n x)) (q n) ≤
        Fintype.card (MissingFourier n (q n)) * ((1-ρ n)*(s n)^2)) :
    Tendsto (fun n => parallelAverageError n (q n) (f n)/(missingFraction n (q n)/2))
      atTop (𝓝 1) ∧
    Tendsto (fun n => parallelError n (q n) (f n)/(missingFraction n (q n)/2))
      atTop (𝓝 1) := by
  have hl : Tendsto (fun n => 1-Real.sqrt (s n)-8*s n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hs.sqrt).sub (hs.const_mul 8)
  have hu : Tendsto (fun n => 1/(1-missingFraction n (q n))) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub hg) (by norm_num : (1:ℝ)-0≠0)
    change Tendsto (fun n => (1:ℝ)/(1-missingFraction n (q n))) atTop (𝓝 ((1:ℝ)/(1-0))) at hh
    simpa only [sub_zero,div_one] using hh
  have hb : ∀ᶠ n in atTop,
      1-Real.sqrt (s n)-8*s n ≤ parallelAverageError n (q n) (f n)/(missingFraction n (q n)/2) ∧
      parallelAverageError n (q n) (f n)/(missingFraction n (q n)/2) ≤
        parallelError n (q n) (f n)/(missingFraction n (q n)/2) ∧
      parallelError n (q n) (f n)/(missingFraction n (q n)/2) ≤ 1/(1-missingFraction n (q n)) := by
    filter_upwards [hq,ha,hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
      hg.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn h hsn hgn
    have hp : 0 < missingFraction n (q n) := by
      rw [missingFraction_eq_binomialTail]
      exact binomialTail_pos hn
    refine ⟨(le_div_iff₀ (by positivity)).mpr ?_,
      div_le_div_of_nonneg_right (parallelAverageError_le_parallelError _ _ _) (by positivity),
      parallelError_ratio_upper _ _ _ hp⟩
    rw [mul_comm]
    exact parallel_spectral_tail_lower _ _ _ _ h.1 h.2.1 h.2.2.1 hsn.le hgn.le
      h.2.2.2.1 h.2.2.2.2
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2.1.trans h.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hb.mono fun _ h => h.1.trans h.2.1)
    (hb.mono fun _ h => h.2.2)⟩

#print axioms parallel_spectral_tail_limit
end AiMath.Quantum
