module
public import Proofs.Hamming
public import Mathlib.Algebra.Group.End
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical
variable {X : Type} [Fintype X]

def conj (A T : Perm X) (n : ℕ) := T^n * A * (T^n)⁻¹

def error (A T : Perm X) (n : ℕ) := dist (conj A T n * A) (A * conj A T n)

omit [Fintype X] in
theorem exact_conj {C S : Perm X} {q : ℤ} (h : S*C=C^q*S) (n : ℕ) :
    conj C S n = C^(q^n) := by
  induction n with
  | zero => simp [conj]
  | succ n ih =>
    have e : MulAut.conj S C = C^q := by rw [MulAut.conj_apply,h,mul_inv_cancel_right]
    calc
      _ = MulAut.conj S (conj C S n) := by rw [MulAut.conj_apply,conj,conj,pow_succ']; group
      _ = _ := by rw [ih,map_zpow,e,← zpow_mul,pow_succ']

theorem repair (A T C S : Perm X) {q : ℤ} (h : S*C=C^q*S) (n : ℕ) :
    error A T n ≤ 4*dist A C + 4*n*dist T S := by
  have hc : dist (conj A T n) (conj C S n) ≤ 2*n*dist T S + dist A C := by
    unfold conj
    refine le_trans (mul _ _ _ _) ?_
    rw [inv]
    linarith [mul (T^n) A (S^n) C,power T S n]
  have e : conj C S n * C = C * conj C S n := by
    rw [exact_conj h]
    exact (Commute.refl C |>.zpow_left _).eq
  unfold error
  refine le_trans (tri _ (conj C S n*C) _) ?_
  have one := mul (conj A T n) A (conj C S n) C
  have two := mul A (conj A T n) C (conj C S n)
  rw [← e,symm] at two
  linarith

theorem finite (q : ℤ) (hq : 2 ≤ q.natAbs) (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (A T : Perm Y),
      dist (T*A) (A^q*T) ≤ (q.natAbs:ℝ) / ((q.natAbs:ℝ)^n-1) ∧ error A T n = 1 := by
  let D : Clock := ⟨q,n,hq,he,hn⟩
  suffices hh : ∀ D : Clock, ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (A T : Perm Y),
      dist (T*A) (A^D.q*T) ≤ (D.Q:ℝ) / ((D.Q:ℝ)^D.n-1) ∧ error A T D.n = 1 from hh D
  intro D
  refine ⟨D.Space,inferInstance,inferInstance,D.A,D.T,?_,apart D.moved⟩
  have b : 1 ≤ D.Q^D.n := Nat.one_le_pow _ _ (by have := D.big; unfold Clock.Q; omega)
  have h := D.local_bound
  have eq : (D.N : ℝ) = (D.Q:ℝ)^D.n-1 := by unfold Clock.N; rw [Nat.cast_sub b,Nat.cast_pow,Nat.cast_one]
  rw [eq] at h
  exact h
end BSStability
