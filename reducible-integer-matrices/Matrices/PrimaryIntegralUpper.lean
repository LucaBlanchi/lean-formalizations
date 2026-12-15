module

public import Matrices.PrimaryWeightedAverage
public import Matrices.TwoBlockIntegralUpper

@[expose] public section


namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section
variable {k l : ℕ}

def primaryBlockCountFin (m k l : ℕ) (L : ℝ) (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  primaryBlockCount m L (A.submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv)

theorem measurable_primaryBlockCountFin (m k l : ℕ) (L : ℝ) :
    Measurable (primaryBlockCountFin m k l L) :=
  (measurable_primaryBlockCount m L).comp (.of_eval_matrix _ fun _ _ => Matrix.measurable_apply)

theorem primaryBlockCountFin_left_orthogonal (m : ℕ) (L : ℝ)
    {U : Matrix (Fin (k+l)) (Fin (k+l)) ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :
    primaryBlockCountFin m k l L (U * A) = primaryBlockCountFin m k l L A := by
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  have he : (U.submatrix e e)ᵀ * U.submatrix e e = 1 := by
    change Uᵀ.submatrix e e * U.submatrix e e = 1
    rw [submatrix_mul_equiv, hU, submatrix_one_equiv]
  unfold primaryBlockCountFin
  rw [← submatrix_mul_equiv _ _ _ e]
  exact primaryBlockCount_left_orthogonal m L _ he

theorem primaryBlockCountFin_block (m : ℕ) (L : ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (Y : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ) :
    primaryBlockCountFin m k l L (twoBlockFin R Y S) = primaryBlockCount m L (fromBlocks R Y 0 S) := by
  simp [primaryBlockCountFin, twoBlockFin, submatrix_submatrix]

def primaryBlockSlice (m k l : ℕ) (L D H : ℝ) (t : Fin (k+l) → ℝ) (u : UpperPair (k+l) → ℝ) :=
  (twoBlockReductionDomain k l L D).indicator (primaryBlockCountFin m k l H)
    (diagonal (exp ∘ t) * unitUpper u)

theorem measurable_primaryBlockSlice (m k l : ℕ) (L D H : ℝ) (t : Fin (k+l) → ℝ) :
    Measurable (primaryBlockSlice m k l L D H t) := by
  have hu : Measurable (unitUpper (n := k+l)) := by
    apply Measurable.of_eval_matrix
    intro i j
    change Measurable fun u => qrEntry (fun _ => 1) u i j
    unfold qrEntry
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
    · exact measurable_const
  exact ((measurable_primaryBlockCountFin m k l H).indicator
    (twoBlockReductionDomain_measurable k l L D)).comp (measurable_rect_mul measurable_const hu)

theorem primaryBlockCountFin_qr (m k l : ℕ) (L D H : ℝ) :
    (∫⁻ A in qrUpper ⁻¹' twoBlockReductionDomain k l L D,
      primaryBlockCountFin m k l H A ∂matrixVolume (Fin (k+l)) (Fin (k+l))) =
    qrSphereMass (k+l) * ∫⁻ t, twoBlockDensity (k := k) (l := l) t *
      ∫⁻ u, primaryBlockSlice m k l L D H t u := by
  let S := twoBlockReductionDomain k l L D
  have hs : MeasurableSet S := twoBlockReductionDomain_measurable k l L D
  rw [← lintegral_indicator (hs.preimage measurable_qrUpper)]
  rw [matrix_qr_integral ((measurable_primaryBlockCountFin m k l H).indicator (hs.preimage measurable_qrUpper))]
  · congr 1
    apply lintegral_congr
    intro t
    congr 1
    apply lintegral_congr
    intro u
    unfold primaryBlockSlice
    let A := diagonal (exp ∘ t) * unitUpper u
    have h : A ∈ qrUpper ⁻¹' S ↔ A ∈ S := by
      change qrUpper A ∈ S ↔ A ∈ S
      rw [qrUpper_triangular]
    by_cases ha : A ∈ S
    · rw [Set.indicator_of_mem (h.mpr ha), Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem (mt h.mp ha), Set.indicator_of_notMem ha]
  · intro U hU A
    have hu := (mem_orthogonalGroup_iff' (Fin (k+l)) ℝ).mp hU
    have h : U * A ∈ qrUpper ⁻¹' S ↔ A ∈ qrUpper ⁻¹' S := by
      change qrUpper (U * A) ∈ S ↔ qrUpper A ∈ S
      rw [qrUpper_left_orthogonal A hu]
    by_cases ha : A ∈ qrUpper ⁻¹' S
    · rw [Set.indicator_of_mem (h.mpr ha), Set.indicator_of_mem ha,
        primaryBlockCountFin_left_orthogonal m H hu]
    · rw [Set.indicator_of_notMem (mt h.mp ha), Set.indicator_of_notMem ha]

def primaryBlockCoeff (k l : ℕ) (D c : ℝ) :=
  ENNReal.ofReal (exp (((k+l : ℕ) : ℝ) * D)) *
    ENNReal.ofReal (blockConstant k (2^(k-1)) c) *
    ENNReal.ofReal (fixedBlockConstant l (2^(l-1)) c) *
    ENNReal.ofReal c ^ (k*l + k*(k-1)/2) * primaryFiberConstant k l

private theorem density_le (t : Fin (k+l) → ℝ) {D : ℝ} (hd : |∑ i, t i| ≤ D) :
    let a := fun i : Fin k => exp (t (i.castAdd l))
    let b := fun i : Fin l => exp (t (i.natAdd k))
    twoBlockDensity (k := k) (l := l) t ≤ ENNReal.ofReal (exp (((k+l : ℕ) : ℝ) * D)) *
      (ENNReal.ofReal (∏ i, ∏ j with i < j, a i / a j) *
       ENNReal.ofReal (∏ i, ∏ j with i < j, b i / b j) *
       ENNReal.ofReal ((∏ i, a i)^l / (∏ j, b j)^k)) := by
  refine (ENNReal.ofReal_le_ofReal (two_block_log_density_le (k := k) (l := l) t hd)).trans_eq ?_
  have hp {n : ℕ} (a : Fin n → ℝ) :
      0 ≤ ∏ i, ∏ j with i < j, exp (a i) / exp (a j) :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  have ha := hp (fun i : Fin k => t (i.castAdd l))
  have hb := hp (fun j : Fin l => t (j.natAdd k))
  rw [exp_sum, exp_sum, ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha]

private theorem shear_subset (m : ℕ) (t : Fin (k+l) → ℝ)
    (u : UpperPair k → ℝ) (v : UpperPair l → ℝ) (L D H : ℝ) :
    let R := diagonal (exp ∘ (fun i : Fin k => t (i.castAdd l))) * unitUpper u
    let S := diagonal (exp ∘ (fun i : Fin l => t (i.natAdd k))) * unitUpper v
    (∫⁻ X, primaryBlockSlice m k l L D H t (joinUpper (u,v,unitUpper u * X))
      ∂matrixVolume (Fin k) (Fin l)) ≤
    ∫⁻ X in matrixCube (Fin k) (Fin l), primaryBlockCount m H (fromBlocks R (R * X) 0 S)
      ∂matrixVolume (Fin k) (Fin l) := by
  dsimp only
  rw [← lintegral_indicator (matrixCube_measurable _ _)]
  apply lintegral_mono
  intro X
  dsimp only [primaryBlockSlice]
  by_cases hm : diagonal (exp ∘ t) * unitUpper (joinUpper (u,v,unitUpper u * X)) ∈
      twoBlockReductionDomain k l L D
  · have hx := ((twoBlockReductionDomain_pullback t u v X L D).mp hm).2.2.1
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hx, twoBlockReductionDomain_reconstruct hm,
      twoBlockR_join, twoBlockS_join, twoBlockX_join, primaryBlockCountFin_block]
  · rw [Set.indicator_of_notMem hm]
    exact zero_le

private theorem shear_bound (m : ℕ) (t : Fin ((k+1)+(l+1)) → ℝ)
    (u : UpperPair (k+1) → ℝ) (v : UpperPair (l+1) → ℝ)
    (B D : ℝ) {c T : ℝ} (hc : 1 ≤ c) (hT : 1 ≤ T) :
    let x := fun i : Fin (k+1) => t (i.castAdd (l+1))
    let y := fun j : Fin (l+1) => t (j.natAdd (k+1))
    twoBlockDensity (k := k+1) (l := l+1) t *
      (∫⁻ X, primaryBlockSlice m (k+1) (l+1) (B*log T) D (c*T) t (joinUpper (u,v,unitUpper u * X))
        ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    {u : UpperPair (k+1) → ℝ | ∀ i, |u i| ≤ 1 / 2}.indicator (fun _ =>
      {v : UpperPair (l+1) → ℝ | ∀ i, |v i| ≤ 1 / 2}.indicator (fun _ =>
        primaryBlockCoeff (k+1) (l+1) D c * ENNReal.ofReal T ^ ((k+1)^2+((l+1)^2-(l+1))+((k+1)*(l+1)+(k+1)*((k+1)-1)/2)) *
        twoBlockWeight k l T B D (x,y)) v) u := by
  intro x y
  by_cases hm : ∃ X : Matrix (Fin (k+1)) (Fin (l+1)) ℝ,
      diagonal (exp ∘ t) * unitUpper (joinUpper (u,v,unitUpper u * X)) ∈
        twoBlockReductionDomain (k+1) (l+1) (B*log T) D
  · obtain ⟨X,hx⟩ := hm
    obtain ⟨h₁,h₂,_,ht,hd⟩ := (twoBlockReductionDomain_pullback t u v X _ _).mp hx
    obtain ⟨hu,hg⟩ := (reducedBlockShape_log_iff x u).mp h₁
    obtain ⟨hv,hh⟩ := (reducedBlockShape_log_iff y v).mp h₂
    have hr : (x,y) ∈ logRegion k l T B D (log 2) := by
      apply reduced_log_region _ (fun i => ht _) (fun j => ht _)
        (fun i => hg _ _ rfl) (fun j => hh _ _ rfl)
      rwa [Fin.sum_univ_add] at hd
    rw [Set.indicator_of_mem (show u ∈ {u : UpperPair (k+1) → ℝ | ∀ i, |u i| ≤ 1 / 2} from hu),
        Set.indicator_of_mem (show v ∈ {v : UpperPair (l+1) → ℝ | ∀ i, |v i| ≤ 1 / 2} from hv),
        twoBlockWeight, Set.indicator_of_mem hr]
    have hn := numeric_primary_bound m (a := exp ∘ x) (b := exp ∘ y)
      (fun _ => exp_pos _) (fun _ => exp_pos _) hu hv
      (fun i j e => hg i j e.symm) (fun i j e => hh i j e.symm) hc hT
    simp only [Function.comp_apply, log_exp] at hn
    refine (mul_le_mul' (density_le (k := k+1) (l := l+1) t hd)
      (shear_subset m t u v (B*log T) D (c*T))).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_right hn _).trans_eq ?_
    simp only [primaryBlockCoeff, Nat.add_sub_cancel]
    ac_rfl
  · push Not at hm
    have hz (X : Matrix (Fin (k+1)) (Fin (l+1)) ℝ) :
        primaryBlockSlice m (k+1) (l+1) (B*log T) D (c*T) t (joinUpper (u,v,unitUpper u * X)) = 0 :=
      Set.indicator_of_notMem (hm X) _
    simp only [hz, lintegral_zero, mul_zero, zero_le]
private theorem integrate_cubes {f : (UpperPair k → ℝ) → (UpperPair l → ℝ) → ℝ≥0∞}
    {d C : ℝ≥0∞} (hd : d ≠ ⊤)
    (h : ∀ u v, d * f u v ≤
      {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2}.indicator (fun _ =>
      {v : UpperPair l → ℝ | ∀ i, |v i| ≤ 1 / 2}.indicator (fun _ => C) v) u) :
    d * (∫⁻ u, ∫⁻ v, f u v) ≤ C := by
  rw [← lintegral_const_mul' _ _ hd]
  refine le_trans (b := ∫⁻ u, {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2}.indicator
    (fun _ => C) u) ?_ (by rw [lintegral_indicator_const (upperCube_measurable k),
      volume_upperCube, mul_one])
  apply lintegral_mono
  intro u
  dsimp only
  rw [← lintegral_const_mul' _ _ hd]
  refine (lintegral_mono (h u)).trans ?_
  by_cases hu : u ∈ {u : UpperPair k → ℝ | ∀ i, |u i| ≤ 1 / 2}
  · simp only [Set.indicator_of_mem hu, lintegral_indicator_const (upperCube_measurable l),
      volume_upperCube, mul_one, le_refl]
  · simp only [Set.indicator_of_notMem hu, lintegral_zero, le_refl]

theorem primaryBlockCoeff_ne_top (k l : ℕ) (D c : ℝ) : primaryBlockCoeff k l D c ≠ ⊤ := by
  unfold primaryBlockCoeff
  exact ENNReal.mul_ne_top (by finiteness) (primaryFiberConstant_ne_top _ _)

private theorem absorb_coeff {P : ℝ≥0∞} (hP : P ≠ ⊤) {K T : ℝ} (hK : 0 < K)
    (hT : 1 ≤ T) (n : ℕ) :
    P * ENNReal.ofReal T ^ n * ENNReal.ofReal (K * log T) ≤
      ENNReal.ofReal ((P.toReal * K + 1) * T ^ n * log T) := by
  have ht := zero_le_one.trans hT
  rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul (show 0 ≤ (P.toReal*K+1)*T^n by positivity),
    ENNReal.ofReal_mul (show 0 ≤ P.toReal*K+1 by positivity), ENNReal.ofReal_pow ht]
  rw [← mul_assoc, mul_right_comm P]
  apply mul_le_mul_left
  apply mul_le_mul_left
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (show P.toReal * K ≤ P.toReal * K + 1 by linarith))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hP]

theorem primary_integral_upper (m k l : ℕ) {c B D : ℝ} (hc : 1 ≤ c) (hB : 0 ≤ B)
    (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T →
    (∫⁻ A in qrUpper ⁻¹' twoBlockReductionDomain (k+1) (l+1) (B*log T) D,
      primaryBlockCountFin m (k+1) (l+1) (c*T) A
      ∂matrixVolume (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1)))) ≤
    ENNReal.ofReal (C * T ^ ((k+1)^2+((l+1)^2-(l+1))+((k+1)*(l+1)+(k+1)*((k+1)-1)/2)) * log T) := by
  obtain ⟨K,hK,hl⟩ := logRegion_bound k l hB hD (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  let P := qrSphereMass ((k+1)+(l+1)) * primaryBlockCoeff (k+1) (l+1) D c
  have hP : P ≠ ⊤ := ENNReal.mul_ne_top (qrSphereMass_ne_top _) (primaryBlockCoeff_ne_top _ _ _ _)
  refine ⟨P.toReal * K + 1, by positivity, ?_⟩
  intro T hT
  let n := (k+1)^2+((l+1)^2-(l+1))+((k+1)*(l+1)+(k+1)*((k+1)-1)/2)
  have hw : (∫⁻ p, twoBlockWeight k l T B D p) ≤ ENNReal.ofReal (K * log T) := by
    unfold twoBlockWeight
    rw [lintegral_indicator (logRegion_measurable ..)]
    exact hl hT
  rw [← lintegral_logCoordinateSplit] at hw
  have hfin : primaryBlockCoeff (k+1) (l+1) D c * ENNReal.ofReal T ^ n ≠ ⊤ :=
    ENNReal.mul_ne_top (primaryBlockCoeff_ne_top _ _ _ _) (by finiteness)
  rw [primaryBlockCountFin_qr]
  refine le_trans ?_ (absorb_coeff hP hK hT n)
  unfold P
  rw [mul_assoc (qrSphereMass _) _ (ENNReal.ofReal T ^ n), mul_assoc (qrSphereMass _)]
  apply mul_le_mul_right
  refine le_trans ?_ (mul_le_mul_right hw _)
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro t
  dsimp only
  rw [lintegral_upper_shear (k := k+1) (l := l+1) (measurable_primaryBlockSlice m _ _ _ _ _ t)]
  apply integrate_cubes (k := k+1) (l := l+1) ENNReal.ofReal_ne_top
  intro u v
  exact shear_bound m t u v B D hc hT

end
end Matrices
