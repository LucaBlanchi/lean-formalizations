module

public import Proofs.Prefixes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Interference between two triangular circuits on disjoint halves of
the input. Their final registers are compared in conjugate Walsh bases. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Form
open Finset
open scoped Classical

variable {V A : Type} [AddCommGroup V] [Fintype V] {m : ℕ} (L : Form V)

def rotate (u : V → ℝ) (p : V → A) (x : Cube A) : V → ℝ :=
  L.walsh.act (fun i => sign (x (p i))*L.walsh.act u i)

theorem rotate_read (p : V → A) (x : Cube A) (a b : V) (c : ℝ)
    (h : ∀ i, x (p i) = L.dot a i) :
    L.rotate (c • unitAt b) p x = c • unitAt (a+b) := by
  have e : (fun i => sign (x (p i))*L.walsh.act (c • unitAt b) i) = c • L.wave (a+b) := by
    rw [← L.modulate a b]
    ext i
    rw [h,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
    rfl
  rw [rotate,e,map_smul,L.wave_read]

omit [Fintype V] in
theorem signed_basis (p : V → A) (x : Cube A) (a b : V) (c : Bit)
    (h : ∀ i, x (p i) = L.dot a i) :
    (fun i => sign (x (p i)) * (sign c • unitAt b) i) =
      sign (L.dot b a+c) • unitAt b := by
  ext i
  simp only [Pi.smul_apply,smul_eq_mul,unitAt]
  by_cases e : i=b
  · subst i;rw [h,L.symm,sign_add]
    simp
  simp [e]

def current (a : Tables m → V) (t : Bool) (n : ℕ) :=
  L.partialSign (side (lefts a) t) (side (rights a) t) n

theorem branch_run (addr : Tables m → V → A) (t : Bool) (n : ℕ) (hn : n ≤ m) :
    ∃ u, Run A V (2*n) u ∧ ∀ x a, L.labels addr x a →
      u x = sign (L.current a t n) • unitAt (before (side (lefts a) t) n) := by
  induction n with
  | zero =>
    rw [mul_zero]
    exact ⟨_,.start (unitAt 0) (unit_norm _),fun x a _ => by simp [current,partialSign]⟩
  | succ n ih =>
    let j : Fin m := ⟨n,hn⟩
    obtain ⟨u,hu,he⟩ := ih (by omega)
    let p := addr (false,t,j)
    let p' := addr (true,t,j)
    let v (x : Cube A) := L.rotate (u x) p x
    have hv : Run A V (2*n+1) v :=
      ((hu.free L.walsh).query (fun i => some (p i))).free L.walsh
    rw [Nat.mul_succ,← Nat.add_assoc _ 1 1]
    refine ⟨_,hv.query (fun i => some (p' i)),?_⟩
    intro x a hx
    let l := side (lefts a) t
    let r := side (rights a) t
    have e : v x = sign (L.current a t n) • unitAt (before l (j.val+1)) := by
      unfold v
      rw [he x a hx,before_step]
      exact L.rotate_read p x (l j) _ _ (hx _)
    change (fun i => sign (x (p' i))*v x i) =
      sign (L.partialSign l r (j.val+1)) • unitAt (before l (j.val+1))
    rw [e,L.partial_step]
    exact L.signed_basis p' x (r j) _ _ (hx _)

theorem adaptive_score (addr : Tables m → V → A) :
    ∃ p, adaptive A (2*m) p ∧ ∀ x a, L.labels addr x a →
      p x = sign (L.score a)*(1/Real.sqrt (Fintype.card V)) := by
  obtain ⟨u,hu,eu⟩ := L.branch_run addr false m le_rfl
  obtain ⟨v,hv,ev⟩ := L.branch_run addr true m le_rfl
  refine ⟨fun x => inner (u x) (L.walsh.act (v x)),
    Mix.pure ⟨V,inferInstance,u,_,hu,hv.free L.walsh,rfl⟩,?_⟩
  intro x a hx
  dsimp only
  rw [eu x a hx,ev x a hx,map_smul,L.score_eq,sign_add,sign_add]
  have aux (c : ℝ) (i : V) (y : V → ℝ) :
      inner (c • unitAt i) y = c*y i := by simp [inner,unitAt]
  rw [aux,Pi.smul_apply,smul_eq_mul]
  change sign (L.current a false m) *
      (sign (L.current a true m)*L.wave _ _) = _
  rw [L.wave_value]
  unfold current cross
  ring

theorem adaptive_tables (addr : Tables m → V → A) (hm : 3 ≤ 2*m) :
    feasible (adaptive A) (L.target addr L.score) (2*m)
      (probability (Tables m) V * (1/Real.sqrt (Fintype.card V))) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨p,hp,he⟩ := L.adaptive_score addr
  refine remove_promise (P:=interfere (Run A)) (by positivity) ?_ hm
    (fun _ => parallel_adaptive) (fun _ h => h) hp he
  exact one_div_le_one_div_of_le (by norm_num) (Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos))
    |>.trans (by norm_num)

end WeakQueries.Form
