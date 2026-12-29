module

public import Proofs.Bernstein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Classical-to-quantum upper bounds. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset Real
open scoped Classical

variable {A W : Type} {q : ℕ} {b c a : ℝ} {P : Model A} {f : Cube A → Bit}

theorem feasible.penalty (h : feasible P f q b) : 0 ≤ logb 2 (1/b) :=
  logb_nonneg (by norm_num) ((le_div_iff₀ h.1).mpr (by simpa using h.2.1))

theorem feasible.transfer {T : ℝ} (h : feasible P f q b) (ht : 1 ≤ T)
    (e : ∀ p, P q p → classical A (2*q) (fun x => p x/T)) :
    feasible (classical A) f (2*q) (b/T) := by
  obtain ⟨hb,hle,p,hp,h⟩ := h
  have pos : 0 < T := by linarith
  refine ⟨div_pos hb pos,(div_le_self hb.le ht).trans hle,_,e _ hp,?_⟩
  intro x
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h x) pos.le

theorem feasible.upper (h : feasible P f q b) : cost P f ≤ budget q b := by
  refine csInf_le ⟨0,?_⟩ ⟨q,b,h,rfl⟩
  rintro _ ⟨t,a,h',rfl⟩
  exact add_nonneg (Nat.cast_nonneg _) h'.penalty

def admits (P : Model A) (f : Cube A → Bit) := ∃ q b, feasible P f q b

theorem lower_cost (ha : admits P f) (h : ∀ q b, feasible P f q b → c ≤ budget q b) :
    c ≤ cost P f := by
  obtain ⟨q,b,hb⟩ := ha
  refine le_csInf ⟨_,q,b,hb,rfl⟩ ?_
  rintro _ ⟨i,t,ht,rfl⟩
  exact h i t ht

theorem exact_feasible (h : P q (fun x => sign (f x))) : feasible P f q 1 :=
  ⟨one_pos,le_rfl,_,h,fun _ => by simp⟩

theorem Run.const [Fintype W] {v : Cube A → W → ℝ} (h : Run A W q v)
    (he : q = 0) (x y : Cube A) : v x = v y := by
  induction h with
  | start => rfl
  | free _ U ih => dsimp only;rw [ih he]
  | query => omega

theorem no_query {p : Signal A} (h : adaptive A 0 p) (x y : Cube A) : p x = p y := by
  unfold adaptive at h
  induction h with
  | pure h =>
    obtain ⟨W,inst,u,v,hu,hv,rfl⟩ := h
    dsimp only
    rw [hu.const rfl x y,hv.const rfl x y]
  | average w hw he u _ ih =>
    exact sum_congr rfl fun i _ => congrArg (w i * ·) (ih i)

theorem nonzero (hf : nonconstant f) (h : feasible (adaptive A) f q b) : 1 ≤ q := by
  by_contra! hq
  obtain ⟨x,y,hxy⟩ := hf
  obtain ⟨hp,_,p,hp',h⟩ := h
  have hh := h x
  rw [show q=0 by omega] at hp'
  rw [flip_sign _ _ hxy,no_query hp' x y] at hh
  linarith [h y]

variable [Fintype A]

theorem parallel_admits (f : Cube A → Bit) : admits (parallel A) f :=
  ⟨_,_,exact_feasible (parallel_all f)⟩

theorem adaptive_admits (f : Cube A → Bit) : admits (adaptive A) f :=
  ⟨_,_,exact_feasible (parallel_adaptive (parallel_all f))⟩

theorem classical_admits (f : Cube A → Bit) : admits (classical A) f := by
  obtain ⟨q,b,h⟩ := adaptive_admits f
  exact ⟨_,_,h.transfer (one_le_pow₀ (by simp : (1:ℝ) ≤ Fintype.card A+1))
    (fun _ => adaptive_transfer)⟩

theorem positive_cost (hf : nonconstant f) (hp : P = adaptive A ∨ P = parallel A) :
    1 ≤ cost P f := by
  rcases hp with rfl|rfl
  · exact lower_cost (adaptive_admits _) fun q b h => le_add_of_le_of_nonneg
      (by exact_mod_cast nonzero hf h) h.penalty
  refine lower_cost (parallel_admits _) ?_
  rintro q b h
  have ha : feasible (adaptive A) f q b := by
    obtain ⟨a,c,p,hp,he⟩ := h
    exact ⟨a,c,p,parallel_adaptive hp,he⟩
  exact le_add_of_le_of_nonneg (by exact_mod_cast nonzero hf ha) h.penalty

omit [Fintype A] in
theorem cost_bound (hc : 0 ≤ c) (ha : admits P f) (T : ℕ → ℝ) (ht : ∀ q, 1 ≤ T q)
    (hl : ∀ q, logb 2 (T q) = q*c)
    (h : ∀ q p, P q p → classical A (2*q) (fun x => p x/T q)) :
    cost (classical A) f ≤ (2+c)*cost P f := by
  rw [mul_comm,← div_le_iff₀ (by linarith : 0 < 2+c)]
  apply lower_cost ha
  intro q b hb
  rw [div_le_iff₀ (by linarith)]
  refine (hb.transfer (ht _) (h q)).upper.trans ?_
  have t : 0 < T q := by linarith [ht q]
  unfold budget
  rw [show 1/(b/T q) = 1/b * T q by rw [div_div_eq_mul_div];ring,
    logb_mul (by exact (one_div_ne_zero hb.1.ne')) t.ne',hl]
  push_cast
  nlinarith only [hb.penalty,hc]

theorem adaptive_upper (f : Cube A → Bit) :
    cost (classical A) f ≤ (2+logb 2 ((Fintype.card A:ℝ)+1))*cost (adaptive A) f :=
  cost_bound (logb_nonneg (by norm_num) (by simp)) (adaptive_admits _)
    (fun q => ((Fintype.card A:ℝ)+1)^q) (fun _ => one_le_pow₀ (by simp))
    (fun _ => logb_pow _ _ _) (fun _ _ => adaptive_transfer)

theorem log_root {z : ℝ} (hz : 0 ≤ z) : logb 2 (Real.sqrt z) = logb 2 z / 2 := by
  have h := logb_pow 2 (Real.sqrt z) 2
  rw [Real.sq_sqrt hz] at h
  push_cast at h
  linarith

theorem parallel_upper (f : Cube A → Bit) :
    cost (classical A) f ≤ (2+logb 2 ((Fintype.card A:ℝ)+1)/2)*cost (parallel A) f :=
  cost_bound (div_nonneg (logb_nonneg (by norm_num) (by simp)) (by norm_num))
    (parallel_admits _) (fun q => Real.sqrt (((Fintype.card A:ℝ)+1)^q))
    (fun _ => Real.one_le_sqrt.mpr (one_le_pow₀ (by simp)))
    (fun _ => by rw [log_root (by positivity),logb_pow,mul_div_assoc])
    (fun _ _ => parallel_transfer)

end WeakQueries
