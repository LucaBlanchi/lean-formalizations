module

public import Proofs.Geo.Construction

/-! Uniform upper bounds at finite precision and over the p-adic integers. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma sv_explicit (p a b k : ℕ) [Fact p.Prime] (ha : 0 < a) (hb : 0 < b) :
    (sv (ZMod (p^b)) (p^a) k : ℝ) ≤
      pairings (k+1) * (1 + 2 * Real.logb 2 p * min a b) ^ k := by
  obtain ⟨C,h,t⟩ := construction p a k ha
  have l := log_prime p
  let ω := supportFee (ZMod (p^b))
  have g : 0 ≤ ∑ i ∈ range a, ω.val ((p:ℤ)^i) := sum_nonneg fun _ _ => ω.pos _
  have j := h.sv_le (finite p hb) (dvd_pow_self _ ha.ne')
  refine (j.trans (t ω)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by positivity))
  · have := zero_le_one.trans l
    positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (survival_sum _ _ _) (by linarith))

lemma sv_one (p a k : ℕ) [Fact p.Prime] (ha : 0 < a) :
    (sv (ZMod p) (p^a) k : ℝ) ≤ pairings (k+1) * (1 + 2 * Real.logb 2 p) ^ k := by
  have t := sv_explicit p a 1 k ha (by decide)
  rw [min_eq_right ha,Nat.cast_one,mul_one] at t
  rwa [congrArg (fun m => sv (ZMod m) (p^a) k) (pow_one p)] at t

lemma nv_explicit (p a k : ℕ) [Fact p.Prime] (ha : 0 < a) :
    nv ℤ_[p] (p^a) k ≤ pairings (k+1) *
      (1 + 2 * Real.logb 2 p * ∑ i ∈ range a, (p:ℝ)⁻¹ ^ i) ^ k := by
  obtain ⟨C,h,t⟩ := construction p a k ha
  rw [←norm_sum_fee]
  exact (h.nv_le (dvd_pow_self _ ha.ne')).trans (t _)

lemma geometric_two (a p : ℕ) [Fact p.Prime] : ∑ i ∈ range a, (p:ℝ)⁻¹ ^ i ≤ 2 := by
  have t : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have g : (p:ℝ)⁻¹ ≤ 2⁻¹ := by simpa using one_div_le_one_div_of_le (by norm_num) t
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ']
    simp only [pow_succ',←mul_sum,pow_zero]
    have b : (0:ℝ) ≤ (p:ℝ)⁻¹ := by positivity
    linarith [mul_le_mul_of_nonneg_left ih b]

def constant (k : ℕ) : ℝ := pairings (k+1) * (5:ℝ)^k

lemma log_estimate {t u : ℝ} (k : ℕ) (g : 1 ≤ t) (h : 0 ≤ u) (b : u ≤ 2*t) :
    pairings (k+1) * (1 + 2 * u) ^ k ≤ constant k * t^k := by
  rw [constant,mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)

lemma sv_upper (p a b k : ℕ) [Fact p.Prime] (ha : 0 < a) (hb : 0 < b) :
    (sv (ZMod (p^b)) (p^a) k : ℝ) ≤ constant k * (min a b * Real.logb 2 p) ^ k := by
  have e : (1:ℝ) ≤ min a b := by exact_mod_cast (le_min ha hb : 1 ≤ min a b)
  have f := log_prime p
  have g := one_le_mul_of_one_le_of_one_le e f
  apply (sv_explicit p a b k ha hb).trans
  rw [mul_assoc,mul_comm (Real.logb _ _)]
  exact log_estimate k g (by linarith) (by linarith)

lemma nv_upper (p a k : ℕ) [Fact p.Prime] (ha : 0 < a) :
    nv ℤ_[p] (p^a) k ≤ constant k * Real.logb 2 p ^ k := by
  have e := log_prime p
  have h := zero_le_one.trans e
  apply (nv_explicit p a k ha).trans
  rw [mul_assoc]
  apply log_estimate k e
  · exact mul_nonneg h (sum_nonneg fun _ _ => by positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (geometric_two _ _) h

end CyclicBar.Geo
