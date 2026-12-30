module
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace ProductRigidity.Torus
open Function
open scoped Classical

/-- Multiplication by 3 + φ on ℤ[φ]. -/
def coeff : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k+1 => let (u,v) := coeff k; (3*u+v, u+4*v)

lemma arithmetic (k : ℕ) :
    let (u,v) := coeff k
    u^2 + u*v - v^2 = 11^k ∧ ∃ t : ℤ, u+4*v = 7^k + 11*t := by
  induction k with
  | zero => exact ⟨by norm_num [coeff], 0, by norm_num [coeff]⟩
  | succ k ih =>
    rw [coeff]
    cases h : coeff k with
    | mk u v =>
      rw [h] at ih
      obtain ⟨hn,t,ht⟩ := ih
      dsimp only at hn ht ⊢
      rw [pow_succ, pow_succ]
      exact ⟨by linear_combination 11 * hn, 7*t-v, by linear_combination 7 * ht⟩

lemma coprime_pow {a b : ℤ} (h : IsCoprime a b) (k : ℕ) : IsCoprime (a^k) b := by
  induction k with
  | zero => exact ⟨1,0,by ring⟩
  | succ k ih => rw [pow_succ]; exact ih.mul_left h

theorem primitive (k : ℕ) :
    let (u,v) := coeff k
    IsCoprime (3*u-v) (u-2*v) := by
  have ha := arithmetic k
  cases h : coeff k with
  | mk u v =>
    rw [h] at ha
    obtain ⟨hn,t,ht⟩ := ha
    dsimp only at hn ht ⊢
    have hc : IsCoprime (5:ℤ) 11 := ⟨-2,1,by norm_num⟩
    have hd : IsCoprime (7:ℤ) 11 := ⟨-3,2,by norm_num⟩
    have he : IsCoprime (6*(3*u-v)-13*(u-2*v)) 11 := by
      rw [show 6*(3*u-v)-13*(u-2*v) = 5*7^k + 11*(5*t) by linear_combination 5*ht]
      obtain ⟨r,s,e⟩ := hc.mul_left (coprime_pow hd k)
      exact ⟨r,s-r*5*t,by linear_combination e⟩
    obtain ⟨r,s,e⟩ := coprime_pow he.symm k
    rw [← hn] at e
    exact ⟨r*v+6*s, r*u-13*s, by linear_combination e⟩

end ProductRigidity.Torus
