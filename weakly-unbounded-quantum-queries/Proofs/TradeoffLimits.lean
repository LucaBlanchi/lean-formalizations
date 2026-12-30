module

public import Proofs.Interpolation
public import Proofs.ComplexLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The continuous range of parallel-to-adaptive limits after Theorem 3. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Filter Topology Real

def freeCount (t : ℝ) (d : ℕ) := ⌊t*d⌋₊

def instanceFn (t : ℝ) (d : ℕ) :=
  indexed d (freeCount t d) (d^2-freeCount t d)

def normalizedCost (t : ℝ) (P : ∀ A : Type, Model A) (m d : ℕ) :=
  cost (P _) (instanceFn t d) / (d:ℝ)^m

theorem split_count {t : ℝ} (ht : 0 ≤ t) {d : ℕ} (h : t ≤ d) :
    freeCount t d ≤ d^2 := by
  have he : (freeCount t d:ℝ) ≤ t*d := Nat.floor_le (by positivity)
  exact_mod_cast he.trans (by rw [sq];gcongr : t*d ≤ (d:ℝ)^2)

theorem normalized_bounds {t : ℝ} (ht : 0 ≤ t) {d : ℕ} (hd : 10 ≤ d) (h : t ≤ d) :
    (1-0/d ≤ normalizedCost t classical 3 d ∧ normalizedCost t classical 3 d ≤ 1+10/d) ∧
    (1-1/d ≤ normalizedCost t standard 2 d ∧ normalizedCost t standard 2 d ≤ 1+9/d) ∧
    (2+t/2-(2*t+2)/d ≤ normalizedCost t oneBatch 2 d ∧
      normalizedCost t oneBatch 2 d ≤ 2+t/2+8/d) := by
  have he := split_count ht h
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hp : (0:ℝ) < d := by linarith
  have hf : (freeCount t d:ℝ) ≤ t*d := Nat.floor_le (by positivity)
  have hg : t*d < (freeCount t d:ℝ)+1 := Nat.lt_floor_add_one _
  have hs : ((d^2-freeCount t d:ℕ):ℝ) = (d:ℝ)^2 - freeCount t d := by
    rw [Nat.cast_sub he,Nat.cast_pow]
  obtain ⟨cl,cu,ql,qu,pl,pu⟩ := interpolate hd (Nat.add_sub_of_le he)
  rw [hs] at pl
  unfold normalizedCost instanceFn
  rw [standard_iff,oneBatch_iff]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · field_simp
    linarith only [cl]
  · field_simp
    nlinarith only [cu,mul_le_mul_of_nonneg_right h₁ hp.le]
  · field_simp
    linarith only [ql,h₁]
  · field_simp
    linarith only [qu]
  · field_simp
    linarith only [pl,hf,h₁,mul_lt_mul_of_pos_right hg hp]
  · field_simp
    linarith only [pu,mul_le_mul_of_nonneg_right hf hp.le]

theorem normalized_limit {a b c : ℝ} {f : ℕ → ℝ}
    (h : ∀ᶠ d : ℕ in atTop, a-b/d ≤ f d ∧ f d ≤ a+c/d) :
    Tendsto f atTop (𝓝 a) := by
  have t : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hl := ha.sub (t.const_div_atTop b)
  have hu := ha.add (t.const_div_atTop c)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (h.mono fun _ e => e.1) (h.mono fun _ e => e.2)

theorem input_limit :
    Tendsto (fun d : ℕ => logb 2 (2*(d:ℝ)^2*2^d)/d) atTop (𝓝 1) := by
  have t : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have l := (tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 1 one_ne_zero).comp t
  simp only [Function.comp_def,pow_one,one_mul,add_zero] at l
  have ht := ((t.const_div_atTop 1).add (l.const_mul 2)).add
    (tendsto_const_nhds (x:=(1:ℝ)))
  simp only [mul_zero,add_zero,zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    log_two,logb_pow,log_two_pow,add_div,add_div,div_self hp.ne']
  push_cast
  ring

theorem curve_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun d : ℕ => cost (oneBatch _) (instanceFn t d) /
      cost (standard _) (instanceFn t d)) atTop (𝓝 (2+t/2)) ∧
    Tendsto (fun d : ℕ => cost (classical _) (instanceFn t d) /
      cost (standard _) (instanceFn t d) / logb 2 (2*(d:ℝ)^2*2^d)) atTop (𝓝 1) := by
  have h := ((eventually_ge_atTop 10).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t))).mono
    (fun d hd => normalized_bounds ht hd.1 hd.2)
  have c := normalized_limit (h.mono fun _ e => e.1)
  have a := normalized_limit (h.mono fun _ e => e.2.1)
  have p := normalized_limit (h.mono fun _ e => e.2.2)
  constructor
  · have l := p.div a one_ne_zero
    rw [div_one] at l
    apply l.congr'
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hp : (0:ℝ) < d := by exact_mod_cast hd
    simp only [Pi.div_apply,normalizedCost]
    rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hp.ne')]
  have l := (c.div a one_ne_zero).div input_limit one_ne_zero
  rw [div_one,div_one] at l
  apply l.congr'
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  simp only [Pi.div_apply,normalizedCost]
  rw [show (d:ℝ)^3 = (d:ℝ)*(d:ℝ)^2 by ring,← div_div,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hp.ne'),div_right_comm _ (d:ℝ),
    div_div_div_cancel_right₀ hp.ne']

end WeakQueries.Window
