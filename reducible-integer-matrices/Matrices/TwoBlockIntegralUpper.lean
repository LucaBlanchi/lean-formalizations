module

public import Matrices.FrobCube
public import Matrices.TwoBlockCountFin
public import Matrices.NumericTwoBlockBound
public import Matrices.TwoBlockDensity
public import Matrices.ReducedLogGap
public import Matrices.LogCoordinateSplit

@[expose] public section


namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section
variable {k l : ℕ}

def twoBlockCoeff (k l : ℕ) (D c : ℝ) :=
  ENNReal.ofReal (exp (((k+l : ℕ) : ℝ) * D)) *
    ENNReal.ofReal (blockConstant k (2^(k-1)) c) *
    ENNReal.ofReal (blockConstant l (2^(l-1)) c) *
    ENNReal.ofReal c ^ (k*l) * matrixVolume (Fin k) (Fin l) {X | frob X ≤ 1}

def twoBlockWeight (k l : ℕ) (T B D : ℝ) :=
  (logRegion k l T B D (log 2)).indicator (fun p =>
      ENNReal.ofReal (gapWeight T (gapCoordinates k p.1).2) *
      ENNReal.ofReal (gapWeight T (gapCoordinates l p.2).2))

theorem twoBlock_density_le (t : Fin (k+l) → ℝ) {D : ℝ} (hd : |∑ i, t i| ≤ D) :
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

private theorem shear_subset (t : Fin (k+l) → ℝ)
    (u : UpperPair k → ℝ) (v : UpperPair l → ℝ) (L D H : ℝ) :
    let R := diagonal (exp ∘ (fun i : Fin k => t (i.castAdd l))) * unitUpper u
    let S := diagonal (exp ∘ (fun i : Fin l => t (i.natAdd k))) * unitUpper v
    (∫⁻ X, twoBlockSlice k l L D H t (joinUpper (u,v,unitUpper u * X))
      ∂matrixVolume (Fin k) (Fin l)) ≤
    ∫⁻ X in matrixCube (Fin k) (Fin l), twoBlockCount H (fromBlocks R (R * X) 0 S)
      ∂matrixVolume (Fin k) (Fin l) := by
  dsimp only
  rw [← lintegral_indicator (matrixCube_measurable _ _)]
  apply lintegral_mono
  intro X
  dsimp only [twoBlockSlice]
  by_cases hm : diagonal (exp ∘ t) * unitUpper (joinUpper (u,v,unitUpper u * X)) ∈
      twoBlockReductionDomain k l L D
  · have hx := ((twoBlockReductionDomain_pullback t u v X L D).mp hm).2.2.1
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hx, twoBlockReductionDomain_reconstruct hm,
      twoBlockR_join, twoBlockS_join, twoBlockX_join, twoBlockCountFin_block]
  · rw [Set.indicator_of_notMem hm]
    exact zero_le

theorem twoBlock_shear_bound (t : Fin ((k+1)+(l+1)) → ℝ)
    (u : UpperPair (k+1) → ℝ) (v : UpperPair (l+1) → ℝ)
    (B D : ℝ) {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    let x := fun i : Fin (k+1) => t (i.castAdd (l+1))
    let y := fun j : Fin (l+1) => t (j.natAdd (k+1))
    twoBlockDensity (k := k+1) (l := l+1) t *
      (∫⁻ X, twoBlockSlice (k+1) (l+1) (B*log T) D (c*T) t (joinUpper (u,v,unitUpper u * X))
        ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    {u : UpperPair (k+1) → ℝ | ∀ i, |u i| ≤ 1 / 2}.indicator (fun _ =>
      {v : UpperPair (l+1) → ℝ | ∀ i, |v i| ≤ 1 / 2}.indicator (fun _ =>
        twoBlockCoeff (k+1) (l+1) D c * ENNReal.ofReal T ^ ((k+1)^2+(l+1)^2+(k+1)*(l+1)) *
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
    have hn := numeric_two_block_bound (a := exp ∘ x) (b := exp ∘ y)
      (fun _ => exp_pos _) (fun _ => exp_pos _) hu hv
      (fun i j e => hg i j e.symm) (fun i j e => hh i j e.symm) hc hT
    simp only [Function.comp_apply, log_exp] at hn
    refine (mul_le_mul' (twoBlock_density_le (k := k+1) (l := l+1) t hd)
      (shear_subset t u v (B*log T) D (c*T))).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_right hn _).trans_eq ?_
    simp only [twoBlockCoeff, Nat.add_sub_cancel]
    ac_rfl
  · push Not at hm
    have hz (X : Matrix (Fin (k+1)) (Fin (l+1)) ℝ) :
        twoBlockSlice (k+1) (l+1) (B*log T) D (c*T) t (joinUpper (u,v,unitUpper u * X)) = 0 :=
      Set.indicator_of_notMem (hm X) _
    simp only [hz, lintegral_zero, mul_zero, zero_le]
theorem twoBlock_integrate_cubes {f : (UpperPair k → ℝ) → (UpperPair l → ℝ) → ℝ≥0∞}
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

theorem twoBlockCoeff_ne_top (k l : ℕ) (D c : ℝ) : twoBlockCoeff k l D c ≠ ⊤ := by
  unfold twoBlockCoeff
  exact ENNReal.mul_ne_top (by finiteness) frob_unit_volume_finite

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

theorem two_block_integral_upper (k l : ℕ) {c B D : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T →
    (∫⁻ A in qrUpper ⁻¹' twoBlockReductionDomain (k+1) (l+1) (B*log T) D,
      twoBlockCountFin (k+1) (l+1) (c*T) A
      ∂matrixVolume (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1)))) ≤
    ENNReal.ofReal (C * T ^ ((k+1)^2+(l+1)^2+(k+1)*(l+1)) * log T) := by
  obtain ⟨K,hK,hl⟩ := logRegion_bound k l hB hD (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  let P := qrSphereMass ((k+1)+(l+1)) * twoBlockCoeff (k+1) (l+1) D c
  have hP : P ≠ ⊤ := ENNReal.mul_ne_top (qrSphereMass_ne_top _) (twoBlockCoeff_ne_top _ _ _ _)
  refine ⟨P.toReal * K + 1, by positivity, ?_⟩
  intro T hT
  let n := (k+1)^2+(l+1)^2+(k+1)*(l+1)
  have hw : (∫⁻ p, twoBlockWeight k l T B D p) ≤ ENNReal.ofReal (K * log T) := by
    unfold twoBlockWeight
    rw [lintegral_indicator (logRegion_measurable ..)]
    exact hl hT
  rw [← lintegral_logCoordinateSplit] at hw
  have hfin : twoBlockCoeff (k+1) (l+1) D c * ENNReal.ofReal T ^ n ≠ ⊤ :=
    ENNReal.mul_ne_top (twoBlockCoeff_ne_top _ _ _ _) (by finiteness)
  rw [twoBlockCountFin_qr]
  refine le_trans ?_ (absorb_coeff hP hK hT n)
  unfold P
  rw [mul_assoc (qrSphereMass _) _ (ENNReal.ofReal T ^ n), mul_assoc (qrSphereMass _)]
  apply mul_le_mul_right
  refine le_trans ?_ (mul_le_mul_right hw _)
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro t
  dsimp only
  rw [lintegral_upper_shear (k := k+1) (l := l+1) (measurable_twoBlockSlice _ _ _ _ _ t)]
  apply twoBlock_integrate_cubes (k := k+1) (l := l+1) ENNReal.ofReal_ne_top
  intro u v
  exact twoBlock_shear_bound t u v B D hc hT

end
end Matrices
