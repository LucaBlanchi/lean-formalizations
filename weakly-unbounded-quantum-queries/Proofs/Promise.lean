module

public import Proofs.Tables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Removing the promise costs an additive logarithmic penalty. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {V A I : Type} [AddCommGroup V] [Fintype V] [Fintype I] {q : ℕ} {p : Signal A}

theorem adaptive_bound (h : adaptive A q p) (x : Cube A) : |p x| ≤ 1 := by
  unfold adaptive at h
  induction h with
  | pure h =>
    obtain ⟨W,inst,u,v,hu,hv,rfl⟩ := h
    simpa [hu.norm x,hv.norm x] using inner_cs (u x) (v x)
  | average w hw he u _ ih =>
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← he]
    exact sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_of_le_one_right (hw i) (ih i)

def fails (a b c : A) (x : Cube A) : ℝ :=
  if x a + x b + x c = 0 then 0 else -1

theorem parallel_test (a b c : A) : parallel A 3 (fails a b c) := by
  have hp := parallel_parity (A:=A) (q:=3) ![some a,some b,some c] 0
  have hn := parallel_parity (A:=A) (q:=3) (fun _ => none) 1
  have ht := Mix.two hp hn (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  unfold parallel
  convert ht using 1
  ext x
  simp only [phase,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,address,sign_one,sign_zero,mul_one,one_mul]
  rw [← sign_add,← sign_add,← add_assoc (x a)]
  unfold fails sign
  split <;> norm_num

def test (addr : I → V → A) (x : Cube A) : ℝ :=
  (∑ t : I × V × V, fails (addr t.1 t.2.1) (addr t.1 t.2.2)
    (addr t.1 (t.2.1+t.2.2)) x) / Fintype.card (I × V × V)

theorem test_run [Nonempty I] (addr : I → V → A) : parallel A 3 (test addr) :=
  Mix.uniform (fun t : I × V × V => fails (addr t.1 t.2.1) (addr t.1 t.2.2)
    (addr t.1 (t.2.1+t.2.2))) (fun _ => parallel_test _ _ _)

variable {addr : I → V → A} {L : Form V} {x : Cube A}

theorem test_yes (hv : L.valid addr x) : test addr x = 0 := by
  obtain ⟨a,ha⟩ := hv
  simp [test,fails,ha.test]

theorem test_no (hn : ¬ L.valid addr x) :
    test addr x ≤ -1/(Fintype.card (I × V × V):ℝ) := by
  obtain ⟨i,y,z,h⟩ := L.detection hn
  let f (t : I × V × V) := fails (addr t.1 t.2.1) (addr t.1 t.2.2)
    (addr t.1 (t.2.1+t.2.2)) x
  have he : f (i,y,z) = -1 := by simp [f,fails,h]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change ∑ t, f t ≤ -1
  rw [← add_sum_erase _ _ (mem_univ (i,y,z)),he]
  refine add_le_of_nonpos_right (sum_nonpos fun t _ => ?_)
  unfold f fails
  split <;> norm_num

def probability (I V : Type) [Fintype I] [Fintype V] : ℝ :=
  1/(4*Fintype.card (I × V × V))

theorem probability_range [Nonempty I] : 0 < probability I V ∧ probability I V ≤ 1/4 := by
  have hw : (1:ℝ) ≤ Fintype.card (I × V × V) := by exact_mod_cast Fintype.card_pos
  exact ⟨by unfold probability;positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem remove_promise [Nonempty I] {P : Model A} {f : (I → V) → Bit} {b : ℝ}
    (lt : 0 < b) (le : b ≤ 1) (hq : 3 ≤ q)
    (incl : ∀ p, parallel A q p → Mix P q p) (incl' : ∀ p, Mix P q p → adaptive A q p)
    (hp : Mix P q p) (hv : ∀ x a, L.labels addr x a → p x = sign (f a)*b) :
    feasible (Mix P) (L.target addr f) q (probability I V*b) := by
  have ht := incl _ (parallel_pad (test_run addr) hq)
  obtain ⟨h₁,h₂⟩ := probability_range (I:=I) (V:=V)
  have he : probability I V*b ≤ probability I V := mul_le_of_le_one_right h₁.le le
  have small : probability I V ≤ 1 := by linarith
  refine ⟨mul_pos h₁ lt,he.trans small,_,hp.two ht h₁.le small,?_⟩
  intro x
  by_cases u : L.valid addr x
  · rw [test_yes u]
    obtain ⟨a,ha⟩ := u
    rw [ha.answer,hv _ _ ha,mul_zero,add_zero,← mul_assoc,mul_comm (sign _),mul_assoc,
      ← mul_assoc (sign _),sign_mul,one_mul]
  have te := test_no u
  have hh : -1/(Fintype.card (I × V × V):ℝ) = -4*probability I V := by
    unfold probability
    ring
  rw [hh] at te
  have hh' := mul_le_mul_of_nonneg_left te (sub_nonneg.mpr small)
  have hx := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (adaptive_bound (incl' _ hp) x)) h₁.le
  rw [Form.target,dite_eq_right u,sign_one,neg_one_mul]
  nlinarith only [he,hh',hx,mul_le_mul_of_nonneg_left h₂ h₁.le,h₁]

end WeakQueries
