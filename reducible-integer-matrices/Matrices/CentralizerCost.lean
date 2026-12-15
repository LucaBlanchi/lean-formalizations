module

public import Matrices.AdelicAdditiveCost
public import Matrices.PrescribedMovedMajorant
public import Matrices.PrescribedProductOrbital
public import Matrices.PrescribedEventual
public import Matrices.PrescribedActiveExponent
public import Matrices.PrescribedParabolicQR
public import Matrices.PrescribedWindow

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module LocalOrder Finset Filter
open scoped ENNReal Classical
noncomputable section

def Factors.orbitalPrice {n r : ℕ} (F : Factors n r) (w : Columns n r) (L B T : ℝ) :=
  qrSphereMass n * ((∏ s,cost n (F.p (primary w s)).natDegree *
    ENNReal.ofReal (testRadius n T) ^ (length w s ^ 2 * (F.p (primary w s)).natDegree.choose 2) *
    ((orderIndex (F.p (primary w s))).divisors.card:ℝ≥0∞) ^ localExponent n) *
    ((overlapCost n:ℝ≥0∞) * (ENNReal.ofReal (2*testRadius n T) ^
      (∑ p:UpperPair (countActive w), F.dims w p.val.1 * F.dims w p.val.2) *
      chainFactor n L B (testRadius n T) ^ countActive w)))

def orbitalPower (n : ℕ) := (6*n^2+1)*n+n*localExponent n

def sphereCost (n : ℕ) := 1 + ∑ i ∈ range (n+1), (qrSphereMass i)⁻¹

theorem sphereCost_finite (n : ℕ) : sphereCost n ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.sum_ne_top.mpr fun i _ =>
    ENNReal.inv_ne_top.mpr (qrSphereMass_pos i).ne'⟩

variable {n r : ℕ} (F : Factors n r) (w : Columns n r) {T : ℝ}

theorem sphereCost_bound (m : Fin r → ℕ) (hm : ∑ i, m i = n) (hr : r ≤ n) :
    1 ≤ (sphereCost n)^n * blockSphere m := by
  have hi (i : Fin r) : m i ≤ n := (single_le_sum (f := m)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hm.le
  have hb (i : Fin r) : 1 ≤ sphereCost n * qrSphereMass (m i) := by
    have hh : (qrSphereMass (m i))⁻¹ ≤ sphereCost n :=
      (single_le_sum (f := fun i => (qrSphereMass i)⁻¹) (fun _ _ => bot_le)
        (mem_range.mpr (Nat.lt_succ_of_le (hi i)))).trans le_add_self
    exact (ENNReal.inv_mul_cancel (qrSphereMass_pos _).ne' (qrSphereMass_ne_top _)).symm.le.trans
      (mul_le_mul_left hh _)
  have he := one_le_prod₀ (s := univ) (fun i _ => hb i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at he
  exact he.trans (mul_le_mul_left (pow_le_pow_right₀ (show 1 ≤ sphereCost n from le_self_add) hr) _)

theorem Factors.orbital_cap (a : F.Inputs w T) :
    (∏ s, cost n (F.p (primary w s)).natDegree) ≤ cap n ^ (2*n^2) := by
  have hc := F.countActive_le (F.inputs_prop w T a).2.1 (F.inputs_prop w T a).2.2
  have hd (s : Fin (countActive w)) : (F.p (primary w s)).natDegree ≤ n :=
    (Nat.le_mul_of_pos_right _ (length_pos w s)).trans ((single_le_sum (f := F.dims w)
      (fun _ _ => Nat.zero_le _) (mem_univ s)).trans (Factors.inputs_size a).le)
  calc
    _ ≤ ∏ _s : Fin (countActive w),cap n ^ (2*n) := by
      exact prod_le_prod fun s _ => pow_le_pow_right₀ (cap_one _) (by have := hd s; omega)
    _ ≤ _ := by
      rw [prod_const,card_univ,Fintype.card_fin,←pow_mul]
      exact pow_le_pow_right₀ (cap_one _) ((Nat.mul_le_mul_left (2*n) hc).trans (by ring_nf;exact le_rfl))

theorem Factors.tau_one (i : Fin r) : 1 ≤ ((orderIndex (F.p i)).divisors.card:ℝ≥0∞) := by
  let : Fact (Irreducible (F.p i)) := ⟨F.irred i⟩
  have h := orderIndex_pos (F.monic i) (F.integral i)
  have he : 1 ∈ (orderIndex (F.p i)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _,h.ne'⟩
  exact_mod_cast (Finset.card_pos.mpr ⟨1,he⟩)

theorem Factors.orbital_tau (a : F.Inputs w T) :
    (∏ s, ((orderIndex (F.p (primary w s))).divisors.card:ℝ≥0∞)^localExponent n) ≤
      ∏ i, ((orderIndex (F.p i)).divisors.card:ℝ≥0∞)^orbitalPower n := by
  have hc := F.countActive_le (F.inputs_prop w T a).2.1 (F.inputs_prop w T a).2.2
  let τ (i : Fin r) : ℝ≥0∞ := (orderIndex (F.p i)).divisors.card
  calc
    _ ≤ ∏ _s : Fin (countActive w), (∏ i, τ i)^localExponent n := by
      exact prod_le_prod fun s _ => pow_le_pow_left₀ bot_le
        (single_le_prod (f := τ) (fun i _ => F.tau_one i) (mem_univ (primary w s))) _
    _ ≤ _ := by
      rw [prod_const,card_univ,Fintype.card_fin,←pow_mul,←prod_pow]
      exact prod_le_prod fun i _ => pow_le_pow_right₀ (F.tau_one i) (by
        unfold orbitalPower
        rw [mul_comm (localExponent n)]
        exact le_trans (Nat.mul_le_mul_right _ hc) (Nat.le_add_left _ _))
end
end Matrices.Prescribed
