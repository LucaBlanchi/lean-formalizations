module

public import Matrices.PrescribedArchScale
public import Matrices.PrescribedRootPolynomials
public import Matrices.PrimarySylvester

@[expose] public section

namespace Matrices.Prescribed
open Polynomial Matrix MeasureTheory
open scoped ENNReal
noncomputable section

def cap (n : ℕ) : ℝ≥0∞ :=
  (n.factorial:ℝ≥0∞) * 2^(n*n) * 2^(n*n) * (((n:ℝ≥0∞)+1)^2)^(n*n)

theorem cap_finite (n : ℕ) : cap n ≠ ⊤ := by
  unfold cap
  finiteness

theorem cap_one (n : ℕ) : 1 ≤ cap n := by
  unfold cap
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos n)
        (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ (one_le_pow₀ (le_add_self)))

def cost (n k : ℕ) : ℝ≥0∞ := cap n ^ (2*k-1)

theorem joinCost_le {n i j a k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hi : i = a*k) (hj : j = a*l) (hn : i+j ≤ n) :
    joinCost (i+j) i j a (k+l) (cost n k) (cost n l) ≤ cost n (k+l) := by
  have h1 : i ≤ n := by omega
  have h2 : j ≤ n := by omega
  have h3 : a^2*(k+l).choose 2 ≤ n*n := by
    have hh : (k+l).choose 2 ≤ (k+l)*(k+l) := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    calc
      _ ≤ a^2*((k+l)*(k+l)) := Nat.mul_le_mul_left _ hh
      _ = (i+j)*(i+j) := by rw [hi,hj];ring
      _ ≤ n*n := Nat.mul_le_mul hn hn
  have h4 : (((i+j:ℕ) : ℝ≥0∞)^2)^(a^2*(k+l).choose 2) ≤
      (((n:ℝ≥0∞)+1)^2)^(n*n) := by
    exact (pow_le_pow_left₀ zero_le (pow_le_pow_left₀ zero_le
      (show ((i+j:ℕ):ℝ≥0∞) ≤ n+1 from (Nat.cast_le.mpr hn).trans le_self_add) _)
      _).trans (pow_le_pow_right₀ (one_le_pow₀ le_add_self) h3)
  unfold cost joinCost
  rw [show 2*(k+l)-1 = 1+(2*k-1)+(2*l-1) by omega,pow_add,pow_add,pow_one]
  rw [show ∀ x y z u v w : ℝ≥0∞,x*y*z*u*v*w = x*u*v*w*y*z by intros;ac_rfl]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ zero_le) zero_le
  unfold cap
  refine mul_le_mul ?_ h4 zero_le zero_le
  gcongr <;> norm_num

variable {ι κ H K : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [MeasurableSpace H] [MeasurableSpace K]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}

structure Orbital (p : ℝ[X]) (a : ℕ) (L : Central A H) (μ : Measure H) : Prop where
  monic : p.Monic
  pos : 0 < p.natDegree
  dim : Fintype.card ι = a*p.natDegree
  char : A.charpoly = p^a
  ann : aeval A p = 0
  estimate : p.Separable → ∀ n, Fintype.card ι ≤ n → ∀ T,0 < T →
    L.bound μ T (cost n p.natDegree * archFactor p a T)

theorem Orbital.join {p q : ℝ[X]} {a : ℕ} {L : Central A H} {R : Central B K}
    {μ : Measure H} {ν : Measure K} [SFinite μ] [SFinite ν]
    (ha : 0 < a) (l : Orbital p a L μ) (r : Orbital q a R ν) :
    Orbital (p*q) a (L.sum R) (μ.prod ν) := by
  have h := natDegree_mul l.monic.ne_zero r.monic.ne_zero
  refine ⟨l.monic.mul r.monic,by rw [h];exact Nat.add_pos_left l.pos _,?_,?_,?_,?_⟩
  · rw [Fintype.card_sum,l.dim,r.dim,h,mul_add]
  · rw [charpoly_fromBlocks_zero₂₁,l.char,r.char,mul_pow]
  · rw [aeval_block_diagonal,map_mul,map_mul,l.ann,r.ann,zero_mul,mul_zero]
    simp
  intro hs n hn T ht
  have h1 := hs.of_dvd (dvd_mul_right p q)
  have h2 := hs.of_dvd (dvd_mul_left q p)
  rw [Fintype.card_sum] at hn
  have : Nonempty (ι ⊕ κ) := Fintype.card_pos_iff.mp
    (by rw [Fintype.card_sum,l.dim,r.dim];exact Nat.add_pos_left (Nat.mul_pos ha l.pos) _)
  apply Central.bound_mono (Central.bound_join l.monic r.monic l.pos r.pos
    (real_sylvester_power h1 h2 l.ann r.ann l.char r.char) hs.isCoprime.symm l.dim r.dim
    (l.estimate h1 n (by omega)) (r.estimate h2 n (by omega)) ht)
  rw [Fintype.card_sum,h]
  exact mul_le_mul_of_nonneg_right (joinCost_le l.pos r.pos l.dim r.dim hn) zero_le
end
end Matrices.Prescribed
