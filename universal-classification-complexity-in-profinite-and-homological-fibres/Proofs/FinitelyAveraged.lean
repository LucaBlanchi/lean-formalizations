module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical

open Filter Finset
open scoped Topology
variable {A : Type}

structure Mean (A : Type) [Group A] where
  eval : (A → ℝ) → ℝ
  const (c : ℝ) : eval (fun _ => c) = c
  bound (f : A → ℝ) (C : ℝ) : (∀ x, |f x| ≤ C) → |eval f| ≤ C
  sub (f g : A → ℝ) (C D : ℝ) : (∀ x, |f x| ≤ C) → (∀ x, |g x| ≤ D) →
    eval (fun x => f x - g x) = eval f - eval g
  left (a : A) (f : A → ℝ) (C : ℝ) : (∀ x, |f x| ≤ C) →
    eval (fun x => f (a*x)) = eval f

variable {m : ℕ}

def avg (m : ℕ) (g : ℕ → ℝ) := (∑ i ∈ range m, g i) / m

lemma avg_const (hm : 0 < m) (c : ℝ) : avg m (fun _ => c) = c := by
  unfold avg
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀]
  positivity

lemma avg_sub (m : ℕ) (f g : ℕ → ℝ) :
    avg m (fun i => f i - g i) = avg m f - avg m g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

lemma avg_bound (hm : 0 < m) (g : ℕ → ℝ) {C : ℝ} (h : ∀ i, |g i| ≤ C) :
    |avg m g| ≤ C := by
  rw [avg,abs_div,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)),div_le_iff₀ (by positivity)]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => C) (fun i _ => h i)).trans
    (by simp [mul_comm]))

lemma avg_shift (g : ℕ → ℝ) {C : ℝ} (h : ∀ i, |g i| ≤ C) :
    |avg m (fun i => g (i+1)) - avg m g| ≤ (2*C) / m := by
  rw [← avg_sub,avg,sum_range_sub,abs_div,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sub _ _).trans (by linarith [h m,h 0])

variable [CommGroup A]

structure Approx (m : ℕ) (S : Finset A) where
  eval : (A → ℝ) → ℝ
  const (c : ℝ) : eval (fun _ => c) = c
  bound (f : A → ℝ) (C : ℝ) : (∀ x, |f x| ≤ C) → |eval f| ≤ C
  sub (f g : A → ℝ) : eval (fun x => f x - g x) = eval f - eval g
  left (a : A) : a ∈ S → ∀ (f : A → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) →
    |eval (fun x => f (a*x)) - eval f| ≤ (2*C)/m

lemma approx_exists (hm : 0 < m) (S : Finset A) : Nonempty (Approx m S) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨⟨fun f => f 1,fun _ => rfl,fun _ _ h => h _,fun _ _ => rfl,by simp⟩⟩
  | @insert a S _ ih =>
    obtain ⟨t⟩ := ih
    let r (f : A → ℝ) (i : ℕ) := t.eval fun x => f (a ^ i * x)
    refine ⟨⟨fun f => avg m (r f),?_,?_,?_,?_⟩⟩
    · intro c; simp only [r,t.const,avg_const hm]
    · intro f C h
      exact avg_bound hm _ (fun i => t.bound _ _ (fun _ => h _))
    · intro f g
      simp only [r,t.sub,avg_sub]
    intro b hb f C h
    rcases mem_insert.mp hb with rfl|bS
    · simpa only [r,pow_succ',mul_assoc] using
        avg_shift (m:=m) (r f) (C:=C) (fun i => t.bound _ _ (fun _ => h _))
    rw [← avg_sub]
    apply avg_bound hm
    intro i
    simpa only [r,mul_left_comm b] using t.left b bS (fun x => f (a^i*x)) C (fun _ => h _)

end ProfiniteFibres.Bounded
