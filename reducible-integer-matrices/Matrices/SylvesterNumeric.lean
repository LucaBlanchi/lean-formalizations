module

public import Matrices.SylvesterCount
public import Matrices.FlagSieveBox
public import Matrices.AdjacentLogBound
public import Matrices.ReducedLogGap

@[expose] public section


namespace Matrices
open Real Matrix MeasureTheory Filter
open scoped ENNReal
noncomputable section

def lowOrderWidth (k : ℕ) (c a : ℝ) :=
  entryFactor (k+1) (2^k) c * exp ((k:ℝ)*(log 2+a))

theorem lowOrder_entry_bound {k : ℕ} (t : Fin (k+1) → ℝ)
    (u : UpperPair (k+1) → ℝ) (hu : ∀ p, |u p| ≤ 1/2)
    (hg : ∀ i j : Fin (k+1), i.val+1=j.val → sqrt 3/2*exp (t i) ≤ exp (t j))
    {c T a A : ℝ} (hc : 0 < c) (hT : 1 ≤ T) (ha : 0 ≤ a)
    (hgap : ∀ i : Fin k, t i.succ - t i.castSucc ≤ a)
    (hA : lowOrderWidth k c a ≤ A) :
    let R := diagonal (exp ∘ t) * unitUpper u
    ∀ B : Matrix (Fin (k+1)) (Fin (k+1)) ℤ,
      frob (R * B.map (Int.cast : ℤ → ℝ) * R⁻¹) ≤ c*T → ∀ i j,
      (B i j).natAbs ≤ ⌈A*T⌉₊ := by
  intro R B hB i j
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have he (p q : Fin (k+1)) (hpq : q.val=p.val+1) : |t q-t p| ≤ log 2+a := by
    let s : Fin k := ⟨p.val,by omega⟩
    have hh := hgap s
    rw [show s.castSucc=p from Fin.ext rfl,show s.succ=q from Fin.ext hpq.symm] at hh
    exact abs_le.mpr ⟨by linarith [reduced_log_gap _ _ (hg p q hpq.symm)],by linarith⟩
  have hb : exp (t j)/exp (t i) ≤ exp ((k:ℝ)*(log 2+a)) := by
    rw [← exp_sub]
    exact exp_le_exp.mpr ((le_abs_self _).trans (fin_adjacent_abs_bound t (by positivity) he j i))
  have hd : 0 ≤ entryFactor (k+1) (2^k) c := zero_le_one.trans (le_max_left _ _)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  refine le_trans ((diagonal_sieve_data t u hu hg hc hT).2 B hB i j) (le_trans ?_ (Nat.le_ceil _))
  calc
    _ ≤ entryFactor (k+1) (2^k) c*T*exp ((k:ℝ)*(log 2+a)) := by gcongr
    _ = lowOrderWidth k c a*T := by unfold lowOrderWidth; ring
    _ ≤ _ := by gcongr

def lowOrderCoeff (k l : ℕ) (c : ℝ) :=
  ENNReal.ofReal ((2:ℝ)^k) ^ ((k+1)^2) * ENNReal.ofReal ((2:ℝ)^l) ^ ((l+1)^2) *
  ENNReal.ofReal c ^ ((k+1)*(l+1)) *
  matrixVolume (Fin (k+1)) (Fin (l+1)) {X | frob X ≤ 1}

theorem lowOrderCoeff_ne_top (k l : ℕ) (c : ℝ) : lowOrderCoeff k l c ≠ ⊤ := by
  unfold lowOrderCoeff
  exact ENNReal.mul_ne_top (by finiteness) frob_unit_volume_finite

end
end Matrices
namespace Matrices
open Real Matrix MeasureTheory Filter
open scoped ENNReal

theorem lowOrder_numeric (k l : ℕ) {c a ε δ : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ (x : Fin (k+1) → ℝ) (y : Fin (l+1) → ℝ)
      (u : UpperPair (k+1) → ℝ) (v : UpperPair (l+1) → ℝ),
    (∀ p, |u p| ≤ 1/2) → (∀ p, |v p| ≤ 1/2) →
    (∀ i j : Fin (k+1), i.val+1=j.val → sqrt 3/2*exp (x i) ≤ exp (x j)) →
    (∀ i j : Fin (l+1), i.val+1=j.val → sqrt 3/2*exp (y i) ≤ exp (y j)) →
    (∀ i : Fin k, x i.succ - x i.castSucc ≤ a) →
    (∀ i : Fin l, y i.succ - y i.castSucc ≤ a) →
    let R := diagonal (exp ∘ x) * unitUpper u
    let S := diagonal (exp ∘ y) * unitUpper v
    localDensity x * localDensity y *
      ENNReal.ofReal ((∏ i, exp (x i)) ^ (l+1) / (∏ i, exp (y i)) ^ (k+1)) *
      (∫⁻ X in matrixCube (Fin (k+1)) (Fin (l+1)),
        lowOrderCount (T^((((k+1)*(l+1):ℕ):ℝ)-ε)) (c*T) (fromBlocks R (R * X) 0 S)
        ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    ENNReal.ofReal δ * lowOrderCoeff k l c *
      ENNReal.ofReal T ^ ((k+1)^2+(l+1)^2+(k+1)*(l+1)) *
      ENNReal.ofReal (gapWeight T (gapCoordinates k x).2) *
      ENNReal.ofReal (gapWeight T (gapCoordinates l y).2) := by
  let A := max 1 (max (lowOrderWidth k c a) (lowOrderWidth l c a))
  have hA : 1 ≤ A := le_max_left .. 
  filter_upwards [eventually_ge_atTop (1:ℝ),
    sylvester_box_decay (k+1) (l+1) (by positivity) hA hε hδ] with T ht hh
  intro x y u v hu hv hg hf hx hy R S
  have hR : |R.det| = ∏ i, exp (x i) :=
    diagonal_unitUpper_abs_det (a := exp ∘ x) (fun _ => exp_pos _) _
  have hS : |S.det| = ∏ i, exp (y i) :=
    diagonal_unitUpper_abs_det (a := exp ∘ y) (fun _ => exp_pos _) _
  have hr : R.det ≠ 0 := abs_pos.mp (hR.symm ▸ Finset.prod_pos fun i _ => exp_pos (x i))
  have hs : S.det ≠ 0 := abs_pos.mp (hS.symm ▸ Finset.prod_pos fun i _ => exp_pos (y i))
  have hsi : S⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hs
  have ht0 : 0 < T := by linarith
  have hi := hh hr hsi (mul_pos hc ht0)
  rw [det_nonsing_inv,Ring.inverse_eq_inv,abs_inv,inv_pow,← div_eq_mul_inv,hR,hS] at hi
  have hB := lowOrder_entry_bound x u hu hg hc ht ha hx
    (show lowOrderWidth k c a ≤ A from (le_max_left ..).trans (le_max_right ..))
  have hC := lowOrder_entry_bound y v hv hf hc ht ha hy
    (show lowOrderWidth l c a ≤ A from (le_max_right ..).trans (le_max_right ..))
  have hb := (diagonal_sieve_data x u hu hg hc ht).1
  have hd := (diagonal_sieve_data y v hv hf hc ht).1
  refine (mul_le_mul' (mul_le_mul_left (mul_le_mul' hb hd) _)
    ((lintegral_mono (lowOrderCount_box _ _ _ hr hs hB hC)).trans hi)).trans_eq ?_
  let J := (∏ i, exp (x i)) ^ (l+1) / (∏ i, exp (y i)) ^ (k+1)
  have hj : 0 < J := by unfold J; positivity
  have hJ : ENNReal.ofReal J * ENNReal.ofReal (J⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hj.le, mul_inv_cancel₀ hj.ne', ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_pow ht0.le,ENNReal.ofReal_mul hc.le,mul_pow]
  unfold lowOrderCoeff
  rw [pow_add (ENNReal.ofReal T) ((k+1)^2+(l+1)^2),sq (k+1),sq (l+1)]
  conv_rhs => rw [← one_mul (ENNReal.ofReal δ),← hJ]
  unfold J
  ring

end Matrices
