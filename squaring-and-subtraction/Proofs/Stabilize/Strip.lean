module

public import Proofs.Stabilize.Ratios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Any short prefix strictly between the tower and the target gives
a positive integer limit for the appropriately scaled natural log gap. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Set Topology Polynomial

variable {p : ℤ[X]} {t y : Seq} {C j b D : ℕ}

lemma ln_upper {x y : ℕ} (p : 0 < x) (q : 0 < y) :
    (lg x-lg y)*Real.log 2 ≤ ((x:ℝ)-y)/y := by
  have u := Real.log_le_sub_one_of_pos (by positivity : 0 < (x:ℝ)/y)
  rw [Real.log_div (by positivity) (by positivity)] at u
  unfold lg Real.logb
  rw [←sub_div,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  refine u.trans ?_
  field_simp;exact le_rfl

lemma ln_gap {x y T : ℕ} (p : 0 < T) (l : T^D ≤ y) (h : y < x) (u : b < D) :
    ((x:ℝ)-y)/(T:ℝ)^b / (x/(T:ℝ)^D) ≤ (lg x-lg y)*Real.log 2*(T:ℝ)^(D-b) ∧
    (lg x-lg y)*Real.log 2*(T:ℝ)^(D-b) ≤ ((x:ℝ)-y)/(T:ℝ)^b := by
  have py : 0 < y := lt_of_lt_of_le (by positivity) l
  have px := py.trans h
  have e : (T:ℝ)^D = (T:ℝ)^b * T^(D-b) := by rw [←pow_add,Nat.add_sub_of_le u.le]
  constructor
  · have le : ((x:ℝ)-y)/x ≤ (lg x-lg y)*Real.log 2 := by
      rw [sub_div];linarith [ln_upper py px,sub_div (y:ℝ) x x]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right le (by positivity))
    rw [e];field_simp;exact le_rfl
  have ub := (ln_upper px py).trans
    (div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast h.le))
      (by positivity : 0 < (T:ℝ)^D) (by exact_mod_cast l))
  refine (mul_le_mul_of_nonneg_right ub (by positivity : 0 ≤ (T:ℝ)^(D-b))).trans ?_
  rw [e];field_simp;exact le_rfl

def mag (t : Seq) (j k : ℕ) : Seq := fun n => t n + k * 2^(t n-j)

lemma mag_moderate (t : Seq) (L j k : ℕ) : Moderate (cut t L) (mag t j k) := by
  refine ⟨k+1,Eventually.of_forall fun n => ?_⟩
  have h : ∀ i : ℕ, i ≤ 2^i := fun i => (Nat.lt_two_pow_self (n:=i)).le
  unfold mag cut
  calc
    _ ≤ 2^t n + k*2^t n := Nat.add_le_add (h _) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
    _ = 2^t n * (k+1) := by ring
    _ ≤ 2^t n * 2^(k+1) := Nat.mul_le_mul_left _ (h _)
    _ ≤ _ := by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)

lemma strip (hp : p.Monic) (hd : 0 < p.natDegree) (g : Large t)
    (len : ∀ᶠ n in F, length (y n) ≤ t n+C)
    (lo : ∀ᶠ n in F, tower (t n)^p.natDegree ≤ y n)
    (hi : ∀ᶠ n in F, y n < input p (t n)) :
    ∃ j k c : ℕ, 0 < c ∧ Lim (fun n =>
      (lg (input p (t n))-lg (y n))*Real.log 2*(refined t j n:ℝ)^k) c := by
  obtain ⟨j,hj⟩ := grid hp hd g len lo hi
  obtain ⟨b,hb,c,hc,W,e⟩ := refine_digits hp hd g hj lo hi
  have u := digit_limit g e
  have v := input_ratio hp hd g ((lo.and hi).mono fun _ e => e.1.trans e.2.le) j
  have l := u.div v (by norm_num)
  rw [div_one] at l
  have cmp : ∀ᶠ n in F,
      ((input p (t n):ℝ)-y n)/(refined t j n:ℝ)^b /
        (input p (t n)/(refined t j n:ℝ)^(p.natDegree*2^j)) ≤
        (lg (input p (t n))-lg (y n))*Real.log 2*(refined t j n:ℝ)^(p.natDegree*2^j-b) ∧
      (lg (input p (t n))-lg (y n))*Real.log 2*(refined t j n:ℝ)^(p.natDegree*2^j-b) ≤
        ((input p (t n):ℝ)-y n)/(refined t j n:ℝ)^b := by
    filter_upwards [lo,hi,g.eventually (eventually_ge_atTop j)] with n ln hn tn
    refine ln_gap (lt_of_lt_of_le (by decide : 0 < 2) (tower_big _)) ?_ hn hb
    unfold refined;rw [mul_comm,pow_mul,←tower_add,Nat.sub_add_cancel tn];exact ln
  exact ⟨j,_,c,hc,tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    (cmp.mono fun _ z => z.1) (cmp.mono fun _ z => z.2)⟩

end AMC.Stabilize
