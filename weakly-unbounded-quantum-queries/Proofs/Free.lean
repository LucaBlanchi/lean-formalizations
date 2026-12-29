module

public import Proofs.Parallelism
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The second half of the tables is now arbitrary. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Form
open Finset
open scoped Classical

variable {V A : Type} [AddCommGroup V] [Fintype V] {m : ℕ} (L : Form V)
  (e : Tables m × V ↪ A)

def required (j : Blocks m) (x : V) := e ((false,j),x)
def optional (j : Blocks m) (x : V) := e ((true,j),x)

def freeScore (a : Blocks m → V) (x : Cube A) :=
  L.cross a + ∑ j, x (optional e j (prefixes a j))

def freeFn (x : Cube A) := if h : L.valid (required e) x then L.freeScore e h.choose x else 1

omit [Fintype V] in
theorem freeAnswer (a : Blocks m → V) (x : Cube A) (h : L.labels (required e) x a) :
    L.freeFn e x = L.freeScore e a x := by
  have v : L.valid (required e) x := ⟨a,h⟩
  rw [freeFn,dite_eq_left v,labels.unique v.choose_spec h]

def running (a : Blocks m → V) (x : Cube A) (t : Bool) (n : ℕ) :=
  before (fun i => x (optional e (t,i) (prefixes a (t,i)))) n

omit [Fintype V] in
theorem free_eq (a : Blocks m → V) (x : Cube A) :
    L.freeScore e a x = L.cross a + (running e a x true m + running e a x false m) := by
  simp [freeScore,Blocks,Fintype.sum_prod_type,running,before]

omit [Fintype V] [AddCommGroup V] in
theorem signed_arbitrary (p : V → A) (x : Cube A) (b : V) (c : Bit) :
    (fun i => sign (x (p i)) * (sign c • unitAt b) i) =
      sign (x (p b)+c) • unitAt b := by
  ext i
  simp only [Pi.smul_apply,smul_eq_mul,unitAt]
  by_cases h : i=b
  · subst i;simp [sign_add]
  simp [h]

theorem free_run (t : Bool) (n : ℕ) (hn : n ≤ m) :
    ∃ u, Run A V (2*n) u ∧ ∀ x a, L.labels (required e) x a →
      u x = sign (running e a x t n) • unitAt (before (side a t) n) := by
  induction n with
  | zero =>
    rw [mul_zero]
    exact ⟨_,.start (unitAt 0) (unit_norm _),fun x a _ => by simp [running]⟩
  | succ n ih =>
    let j : Fin m := ⟨n,hn⟩
    obtain ⟨u,hu,he⟩ := ih (by omega)
    let p := required e (t,j)
    let p' := optional e (t,j)
    let v (x : Cube A) := L.rotate (u x) p x
    have hv : Run A V (2*n+1) v :=
      ((hu.free L.walsh).query (fun i => some (p i))).free L.walsh
    rw [Nat.mul_succ,← Nat.add_assoc _ 1 1]
    refine ⟨_,hv.query (fun i => some (p' i)),?_⟩
    intro x a hx
    let l := side a t
    have z : v x = sign (running e a x t n) • unitAt (before l (j.val+1)) := by
      unfold v
      rw [he x a hx,before_step]
      exact L.rotate_read p x (l j) _ _ (hx _)
    change (fun i => sign (x (p' i))*v x i) =
      sign (running e a x t (j.val+1)) • unitAt (before l (j.val+1))
    have step : running e a x t (j.val+1) = x (p' (before l (j.val+1))) + running e a x t n :=
      before_step (fun i => x (optional e (t,i) (prefixes a (t,i)))) j
    rw [z,step]
    exact signed_arbitrary p' x _ _

theorem free_adaptive :
    ∃ p, adaptive A (2*m) p ∧ ∀ x a, L.labels (required e) x a →
      p x = sign (L.freeScore e a x)*(1/Real.sqrt (Fintype.card V)) := by
  obtain ⟨u,hu,eu⟩ := L.free_run e false m le_rfl
  obtain ⟨v,hv,ev⟩ := L.free_run e true m le_rfl
  refine ⟨fun x => inner (u x) (L.walsh.act (v x)),
    Mix.pure ⟨V,inferInstance,u,_,hu,hv.free L.walsh,rfl⟩,?_⟩
  intro x a hx
  dsimp only
  rw [eu x a hx,ev x a hx,map_smul,L.free_eq,sign_add,sign_add]
  have aux (c : ℝ) (i : V) (y : V → ℝ) :
      inner (c • unitAt i) y = c*y i := by simp [inner,unitAt]
  rw [aux,Pi.smul_apply,smul_eq_mul]
  change sign (running e a x false m) *
      (sign (running e a x true m)*L.wave _ _) = _
  rw [L.wave_value]
  unfold cross
  ring

theorem free_feasible (hm : 3 ≤ 2*m) :
    feasible (adaptive A) (L.freeFn e) (2*m)
      (probability (Blocks m) V * (1/Real.sqrt (Fintype.card V))) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨p,hp,he⟩ := L.free_adaptive e
  have ht := parallel_adaptive (parallel_pad (test_run (required e)) hm)
  obtain ⟨h₁,h₂⟩ := probability_range (I:=Blocks m) (V:=V)
  have lt : 0 < 1/Real.sqrt (Fintype.card V) := by positivity
  have le : 1/Real.sqrt (Fintype.card V) ≤ 1 :=
    (one_div_le_one_div_of_le (by norm_num) (Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos))).trans (by norm_num)
  have z := mul_le_of_le_one_right h₁.le le
  have small : probability (Blocks m) V ≤ 1 := by linarith
  refine ⟨mul_pos h₁ lt,z.trans small,_,Mix.two hp ht h₁.le small,?_⟩
  intro x
  by_cases u : L.valid (required e) x
  · rw [test_yes u]
    obtain ⟨a,ha⟩ := u
    rw [L.freeAnswer e a x ha,he _ _ ha,mul_zero,add_zero,← mul_assoc,mul_comm (sign _),mul_assoc,
      ← mul_assoc (sign _),sign_mul,one_mul]
  have te := test_no u
  have hh : -1/(Fintype.card (Blocks m × V × V):ℝ) = -4*probability (Blocks m) V := by
    unfold probability
    ring
  rw [hh] at te
  have hh' := mul_le_mul_of_nonneg_left te (sub_nonneg.mpr small)
  have hx := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (adaptive_bound hp x)) h₁.le
  rw [freeFn,dite_eq_right u,sign_one,neg_one_mul]
  nlinarith only [z,hh',hx,mul_le_mul_of_nonneg_left h₂ h₁.le,h₁]

end WeakQueries.Form
