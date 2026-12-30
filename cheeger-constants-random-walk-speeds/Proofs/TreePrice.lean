module

public import Proofs.Tilt

@[expose] public noncomputable section

namespace Cheeger.Speed.Mini
open Classical Finset Street

def beta : ℝ := 231/13
def price : ℝ := 51000000000

lemma poly (n k : ℕ) (h : n ≤ k) :
    (k+4:ℝ)*(1+50*(n+1:ℝ)*k)*((10:ℝ)*(23/13))^k ≤ price*beta^k := by
  let a := (1+1/1000:ℝ)
  have e : (k+4:ℝ) ≤ 1000*a^k := by
    unfold a
    linarith [one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/1000) k]
  have i : (n+1:ℝ) ≤ k+4 := by linarith [show (n:ℝ) ≤ k by exact_mod_cast h]
  have j : 1+50*(n+1:ℝ)*k ≤ 51*(k+4:ℝ)*(k+4) := by
    nlinarith [mul_le_mul_of_nonneg_right i (Nat.cast_nonneg (α := ℝ) k)]
  calc
    _ ≤ (1000*a^k)*(51*(1000*a^k)*(1000*a^k))*((10:ℝ)*(23/13))^k := by
      have ha : 0 ≤ a := by unfold a; positivity
      refine mul_le_mul_of_nonneg_right (mul_le_mul e (j.trans ?_) (by positivity)
        (by positivity)) (by positivity)
      gcongr
    _ = price*(a*a*a*(10*(23/13)))^k := by unfold price; simp only [mul_pow]; ring
    _ ≤ _ := by unfold beta price a; gcongr; norm_num

lemma charge_one (R : Policy) (w : List Color) (k : ℕ) :
    charge R (insert w R) k ≤ price*(1/10000)^w.length * beta^k := by
  have det {u : List Letter} (h : Bad R (insert w R) u) :
      ∃ x, 4*w.length ≤ u.length + count w x u := by
    obtain ⟨z,t,r,h⟩ := single h
    have e : z = w := (Set.mem_insert_iff.mp t).resolve_right r
    subst z; exact h
  have p : 0 < price := by unfold price; norm_num
  have pb : 0 < beta := by unfold beta; norm_num
  by_cases le : w.length ≤ k
  · let c := (k+4:ℝ)*(1/10000)^w.length*10^k
    have hc : 0 ≤ c := by unfold c; positivity
    have bd (u : List Letter) (hu : u.length = k) :
        (if Bad R (insert w R) u then (k:ℝ)+4 else 0) ≤ c*budget w u := by
      split
      next h =>
        obtain ⟨x,e⟩ := det h
        rw [hu] at e
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (budget_le w u x) hc)
        unfold c
        rw [mul_assoc,← pow_add,mul_assoc,show (10000:ℝ) = 10^4 by norm_num,
          div_pow,one_pow,← pow_mul,one_div,inv_mul_eq_div]
        exact le_mul_of_one_le_right (by positivity)
          ((one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) e))
      exact mul_nonneg hc ((show 0 ≤ (10:ℝ)^count w 1 u by positivity).trans (budget_le ..))
    refine ((Trial.runs_length ..).mono bd).trans ?_
    rw [Trial.avg_mul]
    refine (mul_le_mul_of_nonneg_left (budget_avg ..) hc).trans ?_
    unfold c
    convert mul_le_mul_of_nonneg_right (poly w.length k le)
      (by positivity : 0 ≤ (1/10000:ℝ)^w.length) using 1
    · rw [mul_pow]; ring
    ring
  apply (Trial.runs_length ..).upper
  intro u hu
  split
  next h =>
    obtain ⟨x,e⟩ := det h
    have := count_le w x u
    omega
  positivity

lemma charge_tail (R T : Policy) (n k : ℕ)
    (ht : ∀ w ∈ T, w ∉ R → n ≤ w.length) :
    charge R T k ≤ price*(1/2)^n * beta^k := by
  have p : 0 < price := by unfold price; norm_num
  have pb : 0 < beta := by unfold beta; norm_num
  apply (Trial.runs_length ..).upper
  intro u hu
  split
  next h =>
    obtain ⟨w,t,r,x,e⟩ := single h
    have le : n ≤ k := by have := count_le w x u; have := ht _ t r; omega
    calc
      _ ≤ price * (1+k*1:ℝ) := by unfold price; linarith [Nat.cast_nonneg (α := ℝ) k]
      _ ≤ price * (1+1:ℝ)^k :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by norm_num) _) p.le
      _ ≤ price * ((1/2:ℝ)*beta)^k := by unfold beta price; gcongr; norm_num
      _ = price * (1/2)^k * beta^k := by rw [mul_pow,mul_assoc]
      _ ≤ _ := by
        gcongr price * ?_ * _
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) le
  positivity

end Cheeger.Speed.Mini
