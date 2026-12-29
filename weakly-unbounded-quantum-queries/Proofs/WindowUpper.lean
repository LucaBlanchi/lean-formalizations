module

public import Proofs.Guess
public import Proofs.Sequential
public import Proofs.Simultaneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The linearity test with exactly the designated required tables. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} 


variable {A : Type}

theorem classical_bound {p : Signal A} (h : classical A q p) (x : Cube A) : p x ≤ 1 := by
  unfold classical at h
  induction h with
  | pure h =>
    induction h with
    | leaf _ b => exact (le_abs_self _).trans (abs_sign b).le
    | query _ _ _ l r => dsimp only;split <;> assumption
  | average w hw he u _ ih =>
    rw [← he]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (ih i)

theorem classical_test {I : Type} [Fintype I] [Nonempty I] (a : I → V → A) (hq : 3 ≤ q) :
    classical A q (test a) := by
  have h (y z t : A) : classical A q (fails y z t) := by
    have hp := ((Tree.leaf (A:=A) 0 0).prepend (q:=0) (r:=3) ![some y,some z,some t]).pad hq
    have ht := Mix.two (Mix.pure hp) (Mix.pure (Tree.leaf q 1))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    unfold classical
    convert ht using 1
    ext x
    simp only [phase,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,
      Matrix.cons_val_succ,address,sign_one,sign_zero,mul_one]
    rw [← sign_add,← sign_add,← add_assoc (x y)]
    unfold fails sign
    split <;> norm_num
  exact Mix.uniform (fun t : I × V × V => fails (a t.1 t.2.1) (a t.1 t.2.2)
    (a t.1 (t.2.1+t.2.2))) (fun _ => h _ _ _)

theorem total [Nonempty (Lab r s)] {L : Form V} {P : Model (Addr r s V)} {b : ℝ}
    (lt : 0 < b) (le : b ≤ 1)
    (ht : Mix P q (test addr))
    (bound : ∀ p, Mix P q p → ∀ x, p x ≤ 1)
    (run : ∃ p, Mix P q p ∧ ∀ x a, L.labels addr x a → p x = sign (fn L x)*b) :
    feasible (Mix P) (fn (r:=r) (s:=s) L) q (probability (Lab r s) V*b) := by
  obtain ⟨p,hp,hv⟩ := run
  obtain ⟨h₁,h₂⟩ := probability_range (I:=Lab r s) (V:=V)
  have he : probability (Lab r s) V*b ≤ probability (Lab r s) V := mul_le_of_le_one_right h₁.le le
  have small : probability (Lab r s) V ≤ 1 := by linarith
  refine ⟨mul_pos h₁ lt,he.trans small,_,hp.two ht h₁.le small,?_⟩
  intro x
  by_cases u : L.valid addr x
  · rw [test_yes u]
    obtain ⟨a,ha⟩ := u
    rw [hv _ _ ha,mul_zero,add_zero,← mul_assoc,mul_comm (sign _),mul_assoc,
      ← mul_assoc (sign _),sign_mul,one_mul]
  have te := test_no u
  have hh : -1/(Fintype.card (Lab r s × V × V):ℝ) = -4*probability (Lab r s) V := by
    unfold probability
    ring
  rw [hh] at te
  have hh' := mul_le_mul_of_nonneg_left te (sub_nonneg.mpr small)
  have hx := mul_le_mul_of_nonneg_left (bound p hp x) h₁.le
  rw [fn,dite_eq_right u,sign_one,neg_one_mul]
  nlinarith only [he,hh',hx,mul_le_mul_of_nonneg_left h₂ h₁.le,h₁]

theorem card_ge (T : Type) [Fintype T] [Nonempty T] : (1:ℝ) ≤ Fintype.card T :=
  by exact_mod_cast Fintype.card_pos

theorem upper (L : Form V) (h : 3 ≤ r+s) :
    let f := fn (r:=r) (s:=s) L
    let η := probability (Lab r s) V
    feasible (classical _) f (2*(r+s)) (η*(1/Fintype.card (Seq r s → V))) ∧
    feasible (adaptive _) f (r+s) (η*(1/Real.sqrt (Fintype.card V))) ∧
    feasible (parallel _) f (2*(r+s)) (η*(1/Real.sqrt (Fintype.card (Fin r → V)))) := by
  have : Nonempty (Lab r s) := Fintype.card_pos_iff.mp (by simp [Lab,Seq];omega)
  exact ⟨total (by positivity) (one_div_le_one_div_of_le (by norm_num) (card_ge _)
      |>.trans (by norm_num)) (classical_test _ (by omega))
      (fun _ => classical_bound) (random_guess L r s),
    total (by positivity) ((one_div_le_one_div_of_le (by norm_num)
      (Real.one_le_sqrt.mpr (card_ge _))).trans (by norm_num))
      (parallel_adaptive (parallel_pad (test_run _) h))
      (fun _ hp x => (le_abs_self _).trans (adaptive_bound hp x)) (sequential L r s),
    total (by positivity) ((one_div_le_one_div_of_le (by norm_num)
      (Real.one_le_sqrt.mpr (card_ge _))).trans (by norm_num))
      (parallel_pad (test_run _) (by omega))
      (fun _ hp x => (le_abs_self _).trans (adaptive_bound (parallel_adaptive hp) x)) (simultaneous L r s)⟩

end WeakQueries.Window
