module

public import Proofs.LawDerivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open PowerSeries Finset Filter Topology

def Jets (f : ℝ → ℝ) (P : ℂ⟦X⟧) : Prop :=
  ∃ u : ℕ → ℝ → ℝ, u 0 = f ∧ (∀ n, ContinuousAt (u n) 0) ∧
  (∀ n, coeff n P = (u n 0:ℂ)) ∧ ∀ n t, t < 0 → u n t = u n 0 + t*u (n+1) t

namespace Jets

variable {f g : ℝ → ℝ} {P Q : ℂ⟦X⟧}

theorem unique (hp : Jets f P) (hq : Jets g Q) (h : ∀ t, t < 0 → f t = g t) : P=Q := by
  obtain ⟨u,hu,huc,hup,hus⟩ := hp
  obtain ⟨v,hv,hvc,hvq,hvs⟩ := hq
  have he (n : ℕ) (e : ∀ t, t < 0 → u n t=v n t) : u n 0=v n 0 := by
    have hh : u n =ᶠ[𝓝[<] 0] v n := eventually_mem_nhdsWithin.mono fun t ht => e t ht
    exact tendsto_nhds_unique ((huc n).continuousWithinAt.tendsto.congr' hh)
      (hvc n).continuousWithinAt.tendsto
  have ha (n : ℕ) : ∀ t, t < 0 → u n t=v n t := by
    induction n with
    | zero => rw [hu,hv];exact h
    | succ n ih =>
      intro t ht
      have hh := ih t ht
      rw [hus n t ht,hvs n t ht,he n ih] at hh
      exact mul_left_cancel₀ ht.ne (add_left_cancel hh)
  apply PowerSeries.ext;intro n
  rw [hup,hvq,he n (ha n)]

theorem add (hp : Jets f P) (hq : Jets g Q) : Jets (fun x => f x + g x) (P+Q) := by
  obtain ⟨u,hu,huc,hup,hus⟩ := hp
  obtain ⟨v,hv,hvc,hvq,hvs⟩ := hq
  refine ⟨fun n x => u n x+v n x,by simp only [hu,hv],fun n => (huc n).add (hvc n),
    fun n => by rw [map_add,hup,hvq,Complex.ofReal_add],?_⟩
  intro n t ht
  dsimp only;rw [hus n t ht,hvs n t ht];ring

theorem const (a : ℝ) : Jets (fun _ => a) (C (a:ℂ)) := by
  refine ⟨fun n _ => if n=0 then a else 0,by simp,fun _ => continuousAt_const,?_,?_⟩
  · intro n;cases n <;> simp
  intro n t _;simp

theorem id : Jets (fun x => x) X := by
  refine ⟨fun n x => if n=0 then x else if n=1 then 1 else 0,by simp,?_,?_,?_⟩
  · intro n;cases n <;> simp <;> fun_prop
  · intro n;cases n <;> simp [coeff_X];split <;> simp
  intro n t _;cases n <;> simp

theorem mul (hp : Jets f P) (hq : Jets g Q) : Jets (fun x => f x * g x) (P*Q) := by
  obtain ⟨u,hu,huc,hup,hus⟩ := hp
  obtain ⟨v,hv,hvc,hvq,hvs⟩ := hq
  refine ⟨fun n t => (∑ i ∈ range n, u i 0 * v (n-i) t) + u n t*v 0 t,by simp [hu,hv],?_,?_,?_⟩
  · intro n
    have hc (j : ℕ) : ContinuousAt (fun t => ∑ i ∈ range j, u i 0 * v (n-i) t) 0 := by
      induction j with
      | zero => simp;exact continuousAt_const
      | succ j ih => simp only [sum_range_succ];exact ih.add (continuousAt_const.mul (hvc _))
    exact (hc n).add ((huc n).mul (hvc 0))
  · intro n
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i P * coeff j Q),sum_range_succ]
    simp only [hup,hvq,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,Nat.sub_self]
  intro n t ht
  have hh (i : ℕ) (hi : i ∈ range n) :
      u i 0 * v (n-i) t = u i 0 * v (n-i) 0 + t*(u i 0 * v (n+1-i) t) := by
    have := mem_range.mp hi
    rw [hvs (n-i) t ht,show n+1-i=n-i+1 by omega];ring
  dsimp only;rw [sum_congr rfl hh,sum_add_distrib,←mul_sum,sum_range_succ,
    show n+1-n=1 by omega,hus n t ht]
  linear_combination u n 0 * hvs 0 t ht

end Jets
end ManovaMoments
