module

public import Matrices.PrescribedCentralSum
public import Matrices.PrescribedDiscr

@[expose] public section

namespace Matrices.Prescribed
open Polynomial Matrix MeasureTheory
open scoped ENNReal
noncomputable section

def archPower (p : ℝ[X]) (a : ℕ) := a^2 * p.natDegree.choose 2

def archFactor (p : ℝ[X]) (a : ℕ) (T : ℝ) :=
  ENNReal.ofReal T ^ archPower p a * ENNReal.ofReal ((Real.sqrt |p.discr| ^ (a^2))⁻¹)

theorem archPower_mul {p q : ℝ[X]} (hp : p.Monic) (hq : q.Monic) (a : ℕ) :
    archPower (p*q) a = archPower p a + archPower q a + (a*p.natDegree)*(a*q.natDegree) := by
  have he (m n : ℕ) : (m+n).choose 2 = m.choose 2 + n.choose 2 + m*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, Nat.choose_succ_succ,ih,Nat.choose_succ_succ]
      simp only [Nat.choose_one_right]
      ring
  simp only [archPower,natDegree_mul hp.ne_zero hq.ne_zero,he]
  ring

theorem archFactor_mul {p q : ℝ[X]} (hp : p.Monic) (hq : q.Monic)
    (hp' : 0 < p.natDegree) (hq' : 0 < q.natDegree) (a : ℕ) (T : ℝ) :
    archFactor (p*q) a T = archFactor p a T * archFactor q a T *
      (ENNReal.ofReal T ^ ((a*p.natDegree)*(a*q.natDegree)) *
        ENNReal.ofReal ((|q.resultant p|^(a^2))⁻¹)) := by
  rw [archFactor,archFactor,archFactor,archPower_mul hp hq,
    root_discr_mul hp hq hp' hq',pow_add,pow_add,mul_pow,mul_pow,mul_inv,mul_inv,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  ac_rfl

theorem archFactor_scale (p : ℝ[X]) (a n : ℕ) (T : ℝ) :
    archFactor p a ((n:ℝ)^2 * T) =
      ((n:ℝ≥0∞)^2)^archPower p a * archFactor p a T := by
  rw [archFactor,archFactor,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,mul_pow,mul_assoc]

variable {ι κ H K : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [MeasurableSpace H] [MeasurableSpace K]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}

theorem Central.bound_mono {L : Central A H} {μ : Measure H} {T : ℝ} {C D : ℝ≥0∞}
    (hc : L.bound μ T C) (h : C ≤ D) : L.bound μ T D := by
  intro F hf hz c hf'
  exact (hc F hf hz c hf').trans (mul_le_mul_of_nonneg_right h zero_le)

def joinCost (n i j a k : ℕ) (C D : ℝ≥0∞) :=
  (n.factorial:ℝ≥0∞) * C * D * (2:ℝ≥0∞)^(i*j) * 2^(j*i) *
    ((n:ℝ≥0∞)^2)^(a^2*k.choose 2)

theorem Central.bound_join {L : Central A H} {R : Central B K}
    {μ : Measure H} {ν : Measure K} [SFinite μ] [SFinite ν]
    {p q : ℝ[X]} {a : ℕ} (hp : p.Monic) (hq : q.Monic)
    (hp' : 0 < p.natDegree) (hq' : 0 < q.natDegree)
    (hd : |LinearMap.det (Matrices.sylvester A B)| = |q.resultant p|^(a^2))
    (hrq : IsCoprime q p)
    (hi : Fintype.card ι = a*p.natDegree) (hj : Fintype.card κ = a*q.natDegree)
    {C D : ℝ≥0∞}
    (hl : ∀ T,0 < T → L.bound μ T (C*archFactor p a T))
    (hr : ∀ T,0 < T → R.bound ν T (D*archFactor q a T))
    [Nonempty (ι ⊕ κ)] {T : ℝ} (ht : 0 < T) :
    (L.sum R).bound (μ.prod ν) T
      (joinCost (Fintype.card (ι ⊕ κ)) (Fintype.card ι) (Fintype.card κ) a (p*q).natDegree
        C D * archFactor (p*q) a T) := by
  have hn : LinearMap.det (Matrices.sylvester A B) ≠ 0 := by
    rw [← abs_ne_zero,hd]
    exact pow_ne_zero _ (abs_ne_zero.mpr (isUnit_iff_ne_zero.mp
      ((isUnit_resultant_iff_isCoprime hq).mpr hrq)))
  have ht' : 0 < (Fintype.card (ι ⊕ κ):ℝ)^2 * T := by positivity
  apply Central.bound_mono (Central.bound_sum ht hn (hl _ ht') (hr _ ht'))
  have hv : matrixVolume ι κ {X | frob X ≤ 1} ≤ (2:ℝ≥0∞)^(Fintype.card ι * Fintype.card κ) := by
    refine (measure_mono frob_unit_subset_cube).trans_eq ?_
    rw [matrixVolume_box]
    simp [Real.volume_Icc,show (1:ℝ) - -1 = 2 by norm_num,← pow_mul,Nat.mul_comm]
  unfold sepCost joinCost
  rw [hd,← archPower, mul_assoc _ (_ ^ archPower (p*q) a) _, ← archFactor_scale,
    archFactor_mul hp hq hp' hq',← hi,← hj]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hv zero_le) zero_le) zero_le) zero_le) zero_le) zero_le).trans_eq ?_
  ac_rfl
end
end Matrices.Prescribed
