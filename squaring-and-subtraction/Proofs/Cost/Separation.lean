module

public import Proofs.Cost.CompareCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Separating a projected integer at an earlier tower height. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Finset Polynomial

def center (D C : ℕ) : ℝ := D / 2^C
def radius (a C : ℕ) : ℝ :=
  (lg (tower (a+C)+1) - lg (tower (a+C))) / 2^(a+C)

variable {a C t x y D : ℕ}

lemma center_eq (D C t : ℕ) :
    lg (tower t^D) / 2^(t+C) = center D C := by
  rw [lg_pow,tower_lg,pow_add,center]
  field_simp

lemma radius_pos (a C : ℕ) : 0 < radius a C := by
  have p := tower_big (a+C)
  have e : lg (tower (a+C)) < lg (tower (a+C)+1) :=
    Real.logb_lt_logb (by norm_num) (by exact_mod_cast show 0 < tower (a+C) by omega)
      (by exact_mod_cast Nat.lt_succ_self _)
  exact div_pos (sub_pos.mpr e) (by positivity)

lemma close_scale (hx : 0 < x) (hy : 0 < y)
    (ht : a+2 ≤ t) (h : x*tower (a+C) < y*(tower (a+C)+1)) :
    lg x / 2^(t+C) - lg y / 2^(t+C) ≤ radius a C / 4 := by
  have p : 0 < tower (a+C) := lt_of_lt_of_le (by decide) (tower_big _)
  have l := lg_mono (Nat.mul_pos hx p) h.le
  rw [lg_prod hx p,lg_prod hy (by positivity)] at l
  let z := lg (tower (a+C)+1) - lg (tower (a+C))
  have hz : 0 ≤ z := sub_nonneg.mpr (lg_mono p (by omega))
  rw [←sub_div]
  refine le_trans (div_le_div_of_nonneg_right (by unfold z;linarith : lg x-lg y ≤ z)
    (by positivity)) ?_
  rw [radius,div_div]
  have e : (2:ℝ)^(a+C) * 4 ≤ 2^(t+C) := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact div_le_div_of_nonneg_left hz (by positivity) e

lemma isolate {n : ℕ} (hn : 0 < n) (hu : n ≤ tower (a+C))
    (h : |lg n / 2^(a+C) - center D C| < radius a C) :
    n = tower a^D := by
  let v := tower a^D
  let q := tower (a+C)
  have p : 0 < q := lt_of_lt_of_le (by decide) (tower_big _)
  have b : 0 < v := Nat.pow_pos (lt_of_lt_of_le (by decide) (tower_big _))
  have hv : v ≤ q := by
    by_contra! e
    have le := lg_mono (by positivity : 0 < q+1) e
    rw [←center_eq D C a,radius,←sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^(a+C))] at h
    have l := (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^(a+C))).mp h
    have := lg_mono hn hu
    unfold q v at le
    linarith [neg_le_abs (lg n-lg (tower a^D))]
  rw [←center_eq D C a,radius,←sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^(a+C))] at h
  have l := (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^(a+C))).mp h
  change |lg n - lg v| < lg (q+1) - lg q at l
  have gap (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (le : x ≤ q) (e : x < y) :
      lg (q+1)-lg q ≤ lg y - lg x := by
    have b' : x*(q+1) ≤ y*q := by
      have := Nat.mul_le_mul_right q e
      rw [Nat.succ_mul] at this
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have := lg_mono (Nat.mul_pos hx (by positivity)) b'
    rw [lg_prod hx (by positivity),lg_prod hy p] at this
    linarith
  rcases lt_trichotomy n v with e|e|e
  · linarith [gap n v hn b hu e,neg_le_abs (lg n-lg v)]
  · exact e
  linarith [gap v n b hn hv e,le_abs_self (lg n-lg v)]

lemma blend_near {S : Finset ℕ} (hs : S.Nonempty) {u v c d : ℝ} {X : ℕ → ℝ}
    (h : Blend S u v X) (le : v ≤ u) (hd : 0 < d)
    (hu : |u-c| ≤ d/4) (hx : ∀ i ∈ S, |X i-c| ≤ d/4) : |v-c| < d := by
  have n : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have l : ∑ i ∈ S, X i ≤ S.card * (c+d/4) := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=S) (f:=X) (g:=fun _ => c+d/4)
        (fun i hi => by linarith [(abs_le.mp (hx i hi)).2])
  unfold Blend at h
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ n.le
    linarith [mul_pos n hd,mul_le_mul_of_nonneg_left (abs_le.mp hu).1 n.le]
  linarith [(abs_le.mp hu).2]

end AMC.Cost
