module

public import AiMath.QuantumHammingCharacteristics
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

def walkSchedule (n D ell : ℝ) : ℝ := Real.sqrt ((n-6*ell)^2-D^2)/2
def evenWalkTime (n D ell : ℝ) : ℕ := 2*⌊walkSchedule n D ell/2⌋₊

theorem walkSchedule_nonneg (n D ell : ℝ) : 0 ≤ walkSchedule n D ell := by
  unfold walkSchedule
  positivity

theorem evenWalkTime_bounds (n D ell : ℝ) :
    (evenWalkTime n D ell:ℝ) ≤ walkSchedule n D ell ∧
      walkSchedule n D ell-2 < (evenWalkTime n D ell:ℝ) := by
  have hl := Nat.floor_le (show 0 ≤ walkSchedule n D ell/2 by
    exact div_nonneg (walkSchedule_nonneg n D ell) (by norm_num))
  have hu := Nat.lt_floor_add_one (walkSchedule n D ell/2)
  dsimp only [evenWalkTime]
  push_cast
  constructor <;> linarith

theorem walkSchedule_sq {n D ell : ℝ} (hD : 0 ≤ D) (hDr : D ≤ n-6*ell) :
    4*(walkSchedule n D ell)^2=(n-6*ell)^2-D^2 := by
  have hr : 0 ≤ (n-6*ell)^2-D^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hDr) (show 0 ≤ n-6*ell+D by linarith)]
  have hh := Real.sq_sqrt hr
  dsimp [walkSchedule]
  nlinarith only [hh]

theorem walkSchedule_lower {n D ell alpha : ℝ}
    (hn : 0 < n) (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hD : 0 ≤ D)
    (hDn : D ≤ (1-alpha)*n) (hell : 6*ell ≤ alpha*n/2) :
    alpha*n/4 ≤ walkSchedule n D ell := by
  have har : alpha*n ≤ n := by simpa using mul_le_mul_of_nonneg_right ha1 hn.le
  have hr : n/2 ≤ n-6*ell := by linarith
  have hdiff : alpha*n/2 ≤ n-6*ell-D := by nlinarith
  have hDr : D ≤ n-6*ell := by nlinarith
  have hsq := walkSchedule_sq hD hDr
  have hprod := mul_le_mul hdiff hr (by linarith : 0 ≤ n/2) (by nlinarith : 0 ≤ n-6*ell-D)
  have halpha : alpha^2 ≤ alpha := by nlinarith
  have hscale := mul_le_mul_of_nonneg_right halpha (sq_nonneg n)
  have hextra := mul_nonneg hD (sub_nonneg.mpr hDr)
  have hp := walkSchedule_nonneg n D ell
  nlinarith only [hsq,hprod,hscale,hextra,hp,mul_pos ha hn]

theorem walkSchedule_query_slack {n D ell : ℝ} (hn : 0 < n)
    (hD : 0 ≤ D) (hell : 0 ≤ ell) (hDr : D ≤ n-6*ell) :
    walkSchedule n D ell ≤ n/2-D^2/(4*n) := by
  have hDn : D ≤ n := by linarith
  have hDsq : D^2 ≤ n^2 := by nlinarith
  have hright : 0 ≤ n/2-D^2/(4*n) := by
    have hq : D^2/(4*n) ≤ n/2 :=
      (div_le_iff₀ (show 0 < 4*n by positivity)).2 (by nlinarith)
    exact sub_nonneg.mpr hq
  have hsq := walkSchedule_sq hD hDr
  have hroot := walkSchedule_nonneg n D ell
  have hrange : (n-6*ell)^2 ≤ n^2 := by nlinarith
  have hupper : (walkSchedule n D ell)^2 ≤ (n^2-D^2)/4 := by nlinarith
  have hquad : (n^2-D^2)/4 ≤ (n/2-D^2/(4*n))^2 := by
    have hh : (n/2-D^2/(4*n))^2-(n^2-D^2)/4=D^4/(16*n^2) := by
      field_simp [hn.ne']
      ring
    have hpos : 0 ≤ D^4/(16*n^2) := by positivity
    linarith only [hh,hpos]
  nlinarith only [hupper,hquad,hroot,hright]

theorem positive_root_difference_bound {u v A c : ℝ} (hv : 0 ≤ v)
    (hvu : v ≤ u) (hc : 0 < c) (hcv : c ≤ v) (hsq : u^2-v^2 ≤ A) :
    u-v ≤ A/c := by
  have hm := mul_le_mul_of_nonneg_left (show c ≤ u+v by linarith) (sub_nonneg.mpr hvu)
  apply (le_div_iff₀ hc).2
  nlinarith only [hm,hsq]

#print axioms evenWalkTime_bounds
#print axioms walkSchedule_lower
#print axioms walkSchedule_query_slack
end
end AiMath.Quantum.Hamming
