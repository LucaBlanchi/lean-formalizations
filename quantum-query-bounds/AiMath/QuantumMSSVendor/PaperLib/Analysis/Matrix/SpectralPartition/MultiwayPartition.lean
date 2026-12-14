-- Modified for Quantum: relocated imports and exposed definitions used by the partition proof.
module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0; original attribution retained.
-/
/- Extracted actual MSS proof from pinned Formal Papers, Apache-2.0.
Zero-masked-block, operator-norm and unrelated corollaries omitted.
Original complete source remains under third-party/formal-papers/mss-src. -/
public import AiMath.QuantumMSSVendor.PaperLib.Analysis.Matrix.SpectralPartition.Basic
public import AiMath.QuantumMSSVendor.PaperLib.Analysis.Matrix.SpectralPartition.BarrierBound
public import AiMath.QuantumMSSVendor.PaperLib.Analysis.Matrix.SpectralPartition.ComplexMixedPoly

@[expose] public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder
namespace Matrix
section UnconditionalMultiway

/-- **Single-part (`r = 1`) isotropic bound** in Lean with standard Lean axioms: for any isotropic
family `sumVecMulVec u = 1` and `0 ≤ δ`, putting all indices in the single cell `T 0 = Finset.univ`
satisfies the multiway bound `((1 / √1 + √δ) ^ 2) • 1`. -/
theorem exists_isotropic_partition_of_eq_one {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq d] {r : ℕ} (hr : r = 1) (u : ι → d → 𝕜) {δ : ℝ} (hδ : 0 ≤ δ)
    (hiso : sumVecMulVec u = (1 : Matrix d d 𝕜)) :
    ∃ T : Fin r → Finset ι,
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)) ∧
      (∀ i : ι, ∃ j : Fin r, i ∈ T j) ∧
      ∀ j : Fin r,
        finsetSumVecMulVec (T j) u ≤
          ((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) := by
  subst hr
  refine ⟨fun _ ↦ Finset.univ, fun j₁ j₂ hne ↦ (hne (Subsingleton.elim j₁ j₂)).elim,
    fun i ↦ ⟨0, Finset.mem_univ i⟩, fun j ↦ ?_⟩
  rw [finsetSumVecMulVec_univ, hiso, Nat.cast_one, Real.sqrt_one, div_one]
  have hsqrt_δ : Real.sqrt 0 ≤ Real.sqrt δ := Real.sqrt_le_sqrt hδ
  rw [Real.sqrt_zero] at hsqrt_δ
  have hge1 : (1 : ℝ) ≤ (1 + Real.sqrt δ) ^ 2 := by
    nlinarith
  rw [Matrix.le_iff]
  have hsub : ((1 + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) - 1 =
      (((1 + Real.sqrt δ) ^ 2 - 1 : ℝ)) • (1 : Matrix d d 𝕜) := by
    rw [sub_smul, one_smul]
  rw [hsub]
  exact PosSemidef.one.smul (sub_nonneg.mpr hge1)

/-- **Large-norm (`1 ≤ δ`) multiway isotropic bound** in Lean with standard Lean axioms: whenever
`1 ≤ r` and `1 ≤ δ`, putting all vectors into `T ⟨0, _⟩ = Finset.univ` and setting all remaining
cells to `∅` satisfies `finsetSumVecMulVec (T j) u ≤ ((1 / √r + √δ) ^ 2) • 1` for every `j`. -/
theorem exists_isotropic_partition_of_one_le {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq d] {r : ℕ} (hr : 1 ≤ r) (u : ι → d → 𝕜) {δ : ℝ} (hδ : 1 ≤ δ)
    (hiso : sumVecMulVec u = (1 : Matrix d d 𝕜)) :
    ∃ T : Fin r → Finset ι,
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)) ∧
      (∀ i : ι, ∃ j : Fin r, i ∈ T j) ∧
      ∀ j : Fin r,
        finsetSumVecMulVec (T j) u ≤
          ((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) := by
  let j₀ : Fin r := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  let T : Fin r → Finset ι := fun j ↦ if j = j₀ then Finset.univ else ∅
  have hsqrt_δ : 1 ≤ Real.sqrt δ := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hδ
  have hdiv_nonneg : 0 ≤ 1 / Real.sqrt r := div_nonneg zero_le_one (Real.sqrt_nonneg r)
  set c : ℝ := (1 / Real.sqrt r + Real.sqrt δ) ^ 2
  have hc1 : 1 ≤ c := by
    dsimp only [c]
    nlinarith
  refine ⟨T, ?_, fun i ↦ ⟨j₀, by simp [T]⟩, fun j ↦ ?_⟩
  · intro j₁ j₂ hne
    dsimp only [T]
    by_cases h₁ : j₁ = j₀
    · have h₂ : j₂ ≠ j₀ := fun h₂ ↦ hne (h₁.trans h₂.symm)
      simp [h₁, h₂]
    · simp [h₁]
  · dsimp only [T]
    split_ifs with hj
    · rw [finsetSumVecMulVec_univ, hiso, Matrix.le_iff]
      have hsub : c • (1 : Matrix d d 𝕜) - 1 = (c - 1) • (1 : Matrix d d 𝕜) := by
        rw [sub_smul, one_smul]
      rw [hsub]
      exact PosSemidef.one.smul (sub_nonneg.mpr hc1)
    · rw [finsetSumVecMulVec_empty]
      exact (PosSemidef.one.smul (zero_le_one.trans hc1)).nonneg


end UnconditionalMultiway

section MultiwayPartitionTheorem

/-- Canonical star-ring embedding of any `RCLike` scalar field `𝕜` into `ℂ`. -/
private def rclikeToComplex (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun x := (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Complex.ofReal_add]; ring
  map_mul' x y := by
    have hre : RCLike.re (x * y) = RCLike.re x * RCLike.re y - RCLike.im x * RCLike.im y := by
      simp
    have him : RCLike.im (x * y) = RCLike.re x * RCLike.im y + RCLike.im x * RCLike.re y := by
      simp
    rw [hre, him, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]
    ring

private lemma rclikeToComplex_star {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    rclikeToComplex 𝕜 (star x) = star (rclikeToComplex 𝕜 x) := by
  change (RCLike.re (star x) : ℂ) + (RCLike.im (star x) : ℂ) * Complex.I =
    star ((RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I)
  simp only [RCLike.star_def, RCLike.conj_re, RCLike.conj_im, Complex.ofReal_neg, map_add,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma rclikeToComplex_re {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    (rclikeToComplex 𝕜 x).re = RCLike.re x := by
  simp [rclikeToComplex]

private lemma dotProduct_vecMulVec_mulVec_eq {K : Type*} [CommRing K] {α : Type*} [Fintype α]
    (a b c d' : α → K) :
    a ⬝ᵥ Matrix.vecMulVec b c *ᵥ d' = (a ⬝ᵥ b) * (c ⬝ᵥ d') := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- **MSS Theorem 5.1 (Barrier root bound for the complex mixed characteristic polynomial):**
for Hermitian PSD matrices `A : Fin m → Matrix d d ℂ` summing to `1` with
`∀ i, (A i).trace.re ≤ ε` (`0 < ε`), every real root of `complexMixedCharPoly A` is at most
`(1 + Real.sqrt ε) ^ 2`. -/
private lemma complexMixedCharPoly_root_le {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    {A : Fin m → Matrix d d ℂ} (hsum : ∑ i : Fin m, A i = 1)
    (hA : ∀ i : Fin m, (A i).PosSemidef) {ε : ℝ} (hε : 0 < ε)
    (htr : ∀ i : Fin m, (A i).trace.re ≤ ε) :
    ∀ r ∈ (complexMixedCharPoly A).roots, r ≤ (1 + Real.sqrt ε) ^ 2 := by
  have hAherm (i : Fin m) : (A i).IsHermitian := (hA i).isHermitian
  let Q : MvPolynomial (Fin m) ℝ := MvPolynomial.realPartMvPoly (linearPencilDetPoly A)
  have hQ_stab : (Q.map (algebraMap ℝ ℂ)).IsHalfPlaneStable :=
    isHalfPlaneStable_map_realPartMvPoly_linearPencilDetPoly hsum hA
  let t : ℝ := ε + Real.sqrt ε
  let δ : ℝ := 1 + Real.sqrt ε
  let φ : ℝ := Real.sqrt ε / (1 + Real.sqrt ε)
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have ht : 0 < t := add_pos hε hsqrt_pos
  have hδ : 0 < δ := by positivity
  have hcond : φ + 1 / δ = 1 := by
    dsimp only [φ, δ]
    field_simp [hδ.ne']
    ring
  have hε_div_t : ε / t = φ := by
    dsimp only [t, φ]
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    calc ε / (ε + Real.sqrt ε)
        = (Real.sqrt ε * Real.sqrt ε) / (Real.sqrt ε * Real.sqrt ε + Real.sqrt ε) := by
          rw [hsq]
      _ = Real.sqrt ε / (1 + Real.sqrt ε) := by
          field_simp [hsqrt_pos.ne', hδ.ne']
          ring
  have hQ_above : Q.IsRealAboveRoots (fun _ ↦ t) := by
    rw [MvPolynomial.isRealAboveRoots_iff]
    refine ⟨hQ_stab, ?_, fun y hy ↦ ?_⟩
    · simpa only [add_zero] using
        eval_add_nonneg_realPartMvPoly_linearPencilDetPoly_pos hsum hA ht (fun _ ↦ le_rfl)
    · have hy' : y = fun i ↦ t + (y i - t) := by ext i; ring
      rw [hy']
      exact eval_add_nonneg_realPartMvPoly_linearPencilDetPoly_ne_zero hsum hA ht
        fun i ↦ sub_nonneg.mpr (hy i)
  have hQ_bar : ∀ i : Fin m, MvPolynomial.barrierRatio Q i (fun _ ↦ t) ≤ φ := by
    intro i
    rw [MvPolynomial.barrierRatio_def,
      eval_pderiv_div_eval_realPartMvPoly_linearPencilDetPoly hsum hAherm ht i, ← hε_div_t]
    exact div_le_div_of_nonneg_right (htr i) ht.le
  have hind : ∀ l : List (Fin m), l.Nodup →
      let P := l.foldr (fun j R ↦ R - MvPolynomial.pderiv j R) Q
      let z : Fin m → ℝ := fun k ↦ if k ∈ l then t + δ else t
      P.IsRealAboveRoots z ∧ ∀ i : Fin m, MvPolynomial.barrierRatio P i z ≤ φ := by
    intro l hl
    induction l with
    | nil => simpa using ⟨hQ_above, hQ_bar⟩
    | cons a s ih =>
      obtain ⟨ha_not, hs_nd⟩ := List.nodup_cons.mp hl
      obtain ⟨hPs, hbrs⟩ := ih hs_nd
      let zs : Fin m → ℝ := fun k ↦ if k ∈ s then t + δ else t
      have hstep := hPs.sub_pderiv_shift a hδ (by linarith [hbrs a, hcond])
      have hz_eq :
          Function.update zs a (zs a + δ) = fun k ↦ if k ∈ a :: s then t + δ else t := by
        ext k
        by_cases hka : k = a
        · subst hka; simp [zs, ha_not]
        · simp [zs, hka]
      rw [hz_eq] at hstep
      exact ⟨hstep.1, fun i ↦ (hstep.2 i).trans (hbrs i)⟩
  have hfin := hind (List.finRange m) (List.nodup_finRange m)
  have htd : t + δ = (1 + Real.sqrt ε) ^ 2 := by
    dsimp only [t, δ]
    have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    nlinarith
  have hfin_eq : (fun k : Fin m ↦ if k ∈ List.finRange m then t + δ else t) =
      fun _ ↦ (1 + Real.sqrt ε) ^ 2 := by
    ext k; simp [List.mem_finRange, htd]
  rw [hfin_eq] at hfin
  intro r hr
  by_contra hgt
  push Not at hgt
  have hne : MvPolynomial.eval (fun _ : Fin m ↦ r)
      ((List.finRange m).foldr (fun j R ↦ R - MvPolynomial.pderiv j R) Q) ≠ 0 :=
    hfin.1.eval_ne_zero fun _ ↦ hgt.le
  rw [← MvPolynomial.finsetProdOneSubPDeriv_univ_eq_foldr] at hne
  rw [← eval_complexMixedCharPoly_eq_finsetProdOneSubPDeriv_linearPencilDetPoly
    hsum hAherm r] at hne
  exact hne (Polynomial.isRoot_of_mem_roots hr)

/-- **Marcus–Spielman–Srivastava random rank-one sum theorem** (Marcus, Spielman, and Srivastava,
*Ann. of Math.* (2) 182 (2015), 327–350, Theorem 1.4). Let `d` be a finite index type and for each
`i : Fin m` let `(p i, v i)` be a finite probability distribution on vectors in `ℂ^d` (`0 ≤ p i j`,
`∑ j, p i j = 1`) such that the expected outer-product matrices satisfy
`∑ i, ∑ j, p i j • (v i j)(v i j)^* = 1` and each expected squared norm is at most `ε` (`0 ≤ ε`).
Then there exists a positive-probability choice `f : ∀ i, κ i` (`∀ i, 0 < p i (f i)`) such that
`∑ i, (v i (f i))(v i (f i))^* ≤ ((1 + √ε) ^ 2) • 1`. -/
theorem marcusSpielmanSrivastava_random_rankOne_sum
    {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {κ : Fin m → Type*} [∀ i, Fintype (κ i)]
    (p : ∀ i, κ i → ℝ) (v : ∀ i, κ i → d → ℂ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∀ i, ∑ j : κ i, p i j = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hiso : ∑ i : Fin m, ∑ j : κ i,
      (p i j : ℂ) • Matrix.vecMulVec (v i j) (star (v i j)) = (1 : Matrix d d ℂ))
    (hnorm : ∀ i : Fin m, ∑ j : κ i, p i j * (star (v i j) ⬝ᵥ v i j).re ≤ ε) :
    ∃ f : ∀ i : Fin m, κ i,
      (∀ i, 0 < p i (f i)) ∧
      (∑ i : Fin m, Matrix.vecMulVec (v i (f i)) (star (v i (f i)))) ≤
        ((1 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d ℂ) := by
  by_cases hd : Nonempty d
  · let : Nonempty d := hd
    let A : Fin m → Matrix d d ℂ :=
      fun i ↦ ∑ j : κ i, (p i j : ℂ) • Matrix.vecMulVec (v i j) (star (v i j))
    have hA_psd (i : Fin m) : (A i).PosSemidef := Matrix.posSemidef_sum Finset.univ fun j _ ↦ by
      simpa [← Complex.real_smul] using (posSemidef_vecMulVec_self_star (v i j)).smul (hp i j)
    have hA_tr (i : Fin m) : (A i).trace.re ≤ ε := by
      have htr_eq : (A i).trace.re = ∑ j : κ i, p i j * (star (v i j) ⬝ᵥ v i j).re := by
        simp only [A, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        congr 1
        simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
        congr 1
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [htr_eq]
      exact hnorm i
    have hε_pos : 0 < ε := by
      by_contra hle
      have hε0 : ε = 0 := le_antisymm (not_lt.mp hle) hε
      have hsum_tr : (∑ i : Fin m, (A i).trace.re) = (Fintype.card d : ℝ) := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, hiso]
        simp [Matrix.trace_one]
      have hle0 : ∑ i : Fin m, (A i).trace.re ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ (hA_tr i).trans hε0.le
      have hcard : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
      linarith
    have hroots := complexMixedCharPoly_root_le hiso hA_psd hε_pos hA_tr
    exact exists_choice_loewner_le_of_complexMixedCharPoly_roots_le p v hp hsum hroots
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hex (i : Fin m) : ∃ j : κ i, 0 < p i j := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : κ i, p i j = 0 := Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hp i j)
      linarith [hsum i]
    choose f hf using hex
    refine ⟨f, hf, ?_⟩
    rw [Subsingleton.elim (∑ i : Fin m, Matrix.vecMulVec (v i (f i)) (star (v i (f i))))
      (((1 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d ℂ))]

/-- **Marcus–Spielman–Srivastava multiway isotropic spectral partition theorem**
(Marcus, Spielman, and Srivastava, *Ann. of Math.* (2) 182 (2015), 327–350, Corollary 1.5).
Given `1 ≤ r`, an isotropic finite vector family `u : ι → d → 𝕜` (`sumVecMulVec u = 1`) over an
`RCLike` scalar field `𝕜`, and `0 ≤ δ` bounding `re (star (u i) ⬝ᵥ u i) ≤ δ` for every `i : ι`,
there exists a pairwise-disjoint `r`-partition `T : Fin r → Finset ι` covering `ι` such that
`finsetSumVecMulVec (T j) u ≤ ((1 / √r + √δ) ^ 2) • 1` for every `j : Fin r`. -/
theorem marcusSpielmanSrivastava_isotropic_partition
    {𝕜 : Type*} [RCLike 𝕜] {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {r : ℕ} (hr : 1 ≤ r) (u : ι → d → 𝕜) {δ : ℝ} (hδ : 0 ≤ δ)
    (hiso : sumVecMulVec u = (1 : Matrix d d 𝕜))
    (hnorm : ∀ i : ι, RCLike.re (star (u i) ⬝ᵥ u i) ≤ δ) :
    ∃ T : Fin r → Finset ι,
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)) ∧
      (∀ i : ι, ∃ j : Fin r, i ∈ T j) ∧
      ∀ j : Fin r,
        finsetSumVecMulVec (T j) u ≤
          ((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) := by
  by_cases hr1 : r = 1
  · exact exists_isotropic_partition_of_eq_one hr1 u hδ hiso
  by_cases hδ1 : 1 ≤ δ
  · exact exists_isotropic_partition_of_one_le hr u hδ1 hiso
  by_cases hd : IsEmpty d
  · let : IsEmpty d := hd
    let j₀ : Fin r := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
    let T : Fin r → Finset ι := fun j ↦ if j = j₀ then Finset.univ else ∅
    refine ⟨T, ?_, fun i ↦ ⟨j₀, by simp [T]⟩, fun j ↦ ?_⟩
    · intro j₁ j₂ hne
      dsimp only [T]
      by_cases h₁ : j₁ = j₀
      · have h₂ : j₂ ≠ j₀ := fun h₂ ↦ hne (h₁.trans h₂.symm)
        simp [h₁, h₂]
      · simp [h₁]
    · rw [Subsingleton.elim (finsetSumVecMulVec (T j) u)
        (((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜))]
  have : Nonempty d := not_isEmpty_iff.mp hd
  classical
  let φ : 𝕜 →+* ℂ := rclikeToComplex 𝕜
  have hφ_star (x : 𝕜) : φ (star x) = star (φ x) := rclikeToComplex_star x
  let m : ℕ := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let uC : Fin m → d → ℂ := fun i a ↦ φ (u (e i) a)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_r_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
  let p : Fin m → Fin r → ℝ := fun _ _ ↦ (r : ℝ)⁻¹
  let w : Fin m → Fin r → (Fin r × d) → ℂ := fun i j ka ↦
    if ka.1 = j then (Real.sqrt (r : ℝ) : ℂ) * uC i ka.2 else 0
  have hp_nonneg (i : Fin m) (j : Fin r) : 0 ≤ p i j := inv_nonneg.mpr hr_pos.le
  have hp_sum (i : Fin m) : ∑ j : Fin r, p i j = 1 := by
    simp [p, Finset.sum_const, Fintype.card_fin, mul_inv_cancel₀ hr_pos.ne']
  have hsq_r : (Real.sqrt (r : ℝ) : ℂ) * (Real.sqrt (r : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr_pos.le, Complex.ofReal_natCast]
  have huC_iso : ∑ i : Fin m, Matrix.vecMulVec (uC i) (star (uC i)) = (1 : Matrix d d ℂ) := by
    ext a b
    have hmap := congrArg (fun x ↦ φ x) (congrFun (congrFun hiso a) b)
    rw [sumVecMulVec_apply, map_sum] at hmap
    have hesum : ∑ i : Fin m, uC i a * star (uC i b) = ∑ s : ι, φ (u s a * star (u s b)) := by
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      rw [map_mul, hφ_star]
    rw [Matrix.sum_apply]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    rw [hesum, hmap]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  have hw_iso : ∑ i : Fin m, ∑ j : Fin r,
      (p i j : ℂ) • Matrix.vecMulVec (w i j) (star (w i j)) =
      (1 : Matrix (Fin r × d) (Fin r × d) ℂ) := by
    ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Pi.star_apply, w, p]
    have hinner (i : Fin m) : ∑ j : Fin r, (((r : ℝ)⁻¹ : ℝ) : ℂ) *
        ((if k₁ = j then (Real.sqrt (r : ℝ) : ℂ) * uC i a₁ else 0) *
          star (if k₂ = j then (Real.sqrt (r : ℝ) : ℂ) * uC i a₂ else 0)) =
        if k₁ = k₂ then uC i a₁ * star (uC i a₂) else 0 := by
      rw [Finset.sum_eq_single k₁]
      · by_cases hk : k₁ = k₂
        · subst hk
          have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [↓reduceIte, star_mul', RCLike.star_def, Complex.conj_ofReal,
            Complex.ofReal_inv]
          calc ((r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℂ) * uC i a₁ *
                ((Real.sqrt r : ℂ) * (starRingEnd ℂ) (uC i a₂)))
              = ((r : ℂ)⁻¹ * ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ))) *
                (uC i a₁ * (starRingEnd ℂ) (uC i a₂)) := by
                push_cast; ring
            _ = uC i a₁ * (starRingEnd ℂ) (uC i a₂) := by
                rw [hsq_r, inv_mul_cancel₀ hrC, one_mul]
        · have hk' : k₂ ≠ k₁ := Ne.symm hk
          simp [hk, hk']
      · intro j _ hjk₁
        have hk₁j : k₁ ≠ j := Ne.symm hjk₁
        simp [hk₁j]
      · intro h; exact (h (Finset.mem_univ k₁)).elim
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
    by_cases hk : k₁ = k₂
    · subst hk
      have hab := congrFun (congrFun huC_iso a₁) a₂
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply] at hab
      simp only [↓reduceIte, hab]
      by_cases ha : a₁ = a₂ <;> simp [Matrix.one_apply, ha]
    · simp [hk]
  have hw_norm (i : Fin m) :
      ∑ j : Fin r, p i j * (star (w i j) ⬝ᵥ w i j).re ≤ (r : ℝ) * δ := by
    have hdot (j : Fin r) : (star (w i j) ⬝ᵥ w i j).re =
        (r : ℝ) * RCLike.re (star (u (e i)) ⬝ᵥ u (e i)) := by
      have hterm : star (w i j) ⬝ᵥ w i j =
          ((r : ℝ) : ℂ) * φ (star (u (e i)) ⬝ᵥ u (e i)) := by
        simp only [dotProduct, Pi.star_apply, w, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_mul, hφ_star]
          simp only [uC, star_mul', RCLike.star_def, Complex.conj_ofReal]
          calc (Real.sqrt r : ℂ) * (starRingEnd ℂ) (φ (u (e i) a)) *
                ((Real.sqrt r : ℂ) * φ (u (e i) a))
              = ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) *
                ((starRingEnd ℂ) (φ (u (e i) a)) * φ (u (e i) a)) := by ring
            _ = (r : ℂ) * ((starRingEnd ℂ) (φ (u (e i) a)) * φ (u (e i) a)) := by rw [hsq_r]
            _ = ((r : ℝ) : ℂ) * ((starRingEnd ℂ) (φ (u (e i) a)) * φ (u (e i) a)) := by simp
        · intro k _ hkj
          simp [hkj]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hterm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        rclikeToComplex_re]
    simp_rw [hdot, p]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hr_pos.ne', one_mul]
    exact mul_le_mul_of_nonneg_left (hnorm (e i)) hr_pos.le
  obtain ⟨f, _, hf_le⟩ := marcusSpielmanSrivastava_random_rankOne_sum p w hp_nonneg hp_sum
    (mul_nonneg hr_pos.le hδ) hw_iso hw_norm
  let T : Fin r → Finset ι := fun j ↦ Finset.univ.filter (fun s ↦ f (e.symm s) = j)
  refine ⟨T, ?_, ?_, fun j ↦ ?_⟩
  · intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ hne ?_
    rw [Finset.mem_filter] at hs₁ hs₂
    exact hs₁.2.symm.trans hs₂.2
  · intro s
    exact ⟨f (e.symm s), Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩⟩
  · have hbound_eq : (1 + Real.sqrt ((r : ℝ) * δ)) ^ 2 / (r : ℝ) =
        (1 / Real.sqrt (r : ℝ) + Real.sqrt δ) ^ 2 := by
      rw [Real.sqrt_mul hr_pos.le]
      field_simp [hsqrt_r_pos.ne']
      exact Real.sq_sqrt hr_pos.le
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH : (((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) -
        finsetSumVecMulVec (T j) u).IsHermitian := by
      refine Matrix.IsHermitian.sub ?_ (posSemidef_finsetSumVecMulVec (T j) u).isHermitian
      simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
    refine ⟨hH, fun x ↦ ?_⟩
    let xC : (Fin r × d) → ℂ := fun ka ↦ if ka.1 = j then φ (x ka.2) else 0
    have hq_nonneg := (Matrix.le_iff.mp hf_le).dotProduct_mulVec_nonneg xC
    have hq_re : 0 ≤ (star xC ⬝ᵥ
        (((1 + Real.sqrt ((r : ℝ) * δ)) ^ 2 : ℝ) • (1 : Matrix (Fin r × d) (Fin r × d) ℂ) -
          ∑ i : Fin m, Matrix.vecMulVec (w i (f i)) (star (w i (f i)))) *ᵥ xC).re :=
      (RCLike.nonneg_iff.mp hq_nonneg).1
    have hterm1 : (star xC ⬝ᵥ (((1 + Real.sqrt ((r : ℝ) * δ)) ^ 2 : ℝ) •
        (1 : Matrix (Fin r × d) (Fin r × d) ℂ)) *ᵥ xC).re =
        (1 + Real.sqrt ((r : ℝ) * δ)) ^ 2 * RCLike.re (star x ⬝ᵥ x) := by
      have hxC_dot : star xC ⬝ᵥ xC = φ (star x ⬝ᵥ x) := by
        simp only [dotProduct, Pi.star_apply, xC, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, map_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_mul, hφ_star]
        · intro k _ hkj; simp [hkj]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hxC_dot, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        rclikeToComplex_re]
    have hterm2 : (star xC ⬝ᵥ (∑ i : Fin m, Matrix.vecMulVec (w i (f i)) (star (w i (f i)))) *ᵥ
        xC).re = (r : ℝ) * RCLike.re (star x ⬝ᵥ finsetSumVecMulVec (T j) u *ᵥ x) := by
      have hdot_sum : star xC ⬝ᵥ
          (∑ i : Fin m, Matrix.vecMulVec (w i (f i)) (star (w i (f i)))) *ᵥ xC =
          ((r : ℝ) : ℂ) * φ (star x ⬝ᵥ finsetSumVecMulVec (T j) u *ᵥ x) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        have hEach (i : Fin m) :
            star xC ⬝ᵥ Matrix.vecMulVec (w i (f i)) (star (w i (f i))) *ᵥ xC =
              if f i = j then ((r : ℝ) : ℂ) *
                φ (star x ⬝ᵥ Matrix.vecMulVec (u (e i)) (star (u (e i))) *ᵥ x) else 0 := by
          rw [dotProduct_vecMulVec_mulVec_eq, dotProduct_vecMulVec_mulVec_eq]
          have hwx : star xC ⬝ᵥ w i (f i) =
              if f i = j then (Real.sqrt r : ℂ) * φ (star x ⬝ᵥ u (e i)) else 0 := by
            simp only [dotProduct, Pi.star_apply, xC, w, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single j]
            · by_cases hfj : f i = j
              · subst hfj
                simp only [↓reduceIte, map_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [map_mul, hφ_star]
                simp only [uC]
                ring
              · have hjf : j ≠ f i := Ne.symm hfj
                simp [hfj, hjf]
            · intro k _ hkj; simp [hkj]
            · intro h; exact (h (Finset.mem_univ j)).elim
          have hwx' : star (w i (f i)) ⬝ᵥ xC =
              if f i = j then (Real.sqrt r : ℂ) * φ (star (u (e i)) ⬝ᵥ x) else 0 := by
            simp only [dotProduct, Pi.star_apply, xC, w, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single j]
            · by_cases hfj : f i = j
              · subst hfj
                simp only [↓reduceIte, map_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [map_mul, hφ_star]
                simp only [uC, star_mul', RCLike.star_def, Complex.conj_ofReal]
                ring
              · have hjf : j ≠ f i := Ne.symm hfj
                simp [hfj, hjf]
            · intro k _ hkj; simp [hkj]
            · intro h; exact (h (Finset.mem_univ j)).elim
          rw [hwx, hwx']
          by_cases hfj : f i = j
          · simp only [hfj, ↓reduceIte, map_mul]
            calc (Real.sqrt r : ℂ) * φ (star x ⬝ᵥ u (e i)) *
                  ((Real.sqrt r : ℂ) * φ (star (u (e i)) ⬝ᵥ x))
                = ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) *
                  (φ (star x ⬝ᵥ u (e i)) * φ (star (u (e i)) ⬝ᵥ x)) := by ring
              _ = ((r : ℝ) : ℂ) * (φ (star x ⬝ᵥ u (e i)) * φ (star (u (e i)) ⬝ᵥ x)) := by
                  rw [hsq_r, Complex.ofReal_natCast]
          · simp [hfj]
        simp_rw [hEach]
        rw [finsetSumVecMulVec_def, Matrix.sum_mulVec, dotProduct_sum, map_sum, Finset.mul_sum]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ ↦ e i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi.2⟩
        · intro i₁ _ i₂ _ heq; exact e.injective heq
        · intro s hs
          rw [Finset.mem_filter] at hs
          exact ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩, e.apply_symm_apply s⟩
        · intro _ _; rfl
      rw [hdot_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        rclikeToComplex_re]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hterm1, hterm2] at hq_re
    have hdiv : 0 ≤ ((1 + Real.sqrt ((r : ℝ) * δ)) ^ 2 / (r : ℝ)) * RCLike.re (star x ⬝ᵥ x) -
        RCLike.re (star x ⬝ᵥ finsetSumVecMulVec (T j) u *ᵥ x) := by
      have hdiv' : 0 ≤ ((1 + Real.sqrt ((r : ℝ) * δ)) ^ 2 * RCLike.re (star x ⬝ᵥ x) -
          (r : ℝ) * RCLike.re (star x ⬝ᵥ finsetSumVecMulVec (T j) u *ᵥ x)) / (r : ℝ) :=
        div_nonneg hq_re hr_pos.le
      rwa [sub_div, mul_div_right_comm, mul_div_cancel_left₀ _ hr_pos.ne'] at hdiv'
    rw [hbound_eq] at hdiv
    set A : Matrix d d 𝕜 :=
      ((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) -
        finsetSumVecMulVec (T j) u
    have hval_eq :
        (star x ⬝ᵥ A *ᵥ x) =
          ((((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) * RCLike.re (star x ⬝ᵥ x) -
            RCLike.re (star x ⬝ᵥ finsetSumVecMulVec (T j) u *ᵥ x) : ℝ) : 𝕜) := by
      have him0 : RCLike.im (star x ⬝ᵥ A *ᵥ x) = 0 := by
        have hconj : star (star x ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ A *ᵥ x := by
          calc star (star x ⬝ᵥ A *ᵥ x)
              = star (A *ᵥ x) ⬝ᵥ x := by rw [star_dotProduct, star_star, dotProduct_comm]
            _ = (star x ᵥ* Aᴴ) ⬝ᵥ x := by rw [Matrix.star_mulVec]
            _ = star x ⬝ᵥ A *ᵥ x := by rw [hH.eq, ← Matrix.dotProduct_mulVec]
        exact RCLike.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hconj)
      have hre_eq : RCLike.re (star x ⬝ᵥ A *ᵥ x) =
          (1 / Real.sqrt r + Real.sqrt δ) ^ 2 * RCLike.re (star x ⬝ᵥ x) -
            RCLike.re (star x ⬝ᵥ finsetSumVecMulVec (T j) u *ᵥ x) := by
        rw [show A = ((1 / Real.sqrt r + Real.sqrt δ) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) -
            finsetSumVecMulVec (T j) u from rfl,
          Matrix.sub_mulVec, dotProduct_sub, map_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
      rw [← hre_eq]
      exact (RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr him0)).symm
    change 0 ≤ star x ⬝ᵥ A *ᵥ x
    rw [hval_eq]
    exact RCLike.nonneg_iff.mpr ⟨by rw [RCLike.ofReal_re]; exact hdiv, RCLike.ofReal_im _⟩


end MultiwayPartitionTheorem
end Matrix
