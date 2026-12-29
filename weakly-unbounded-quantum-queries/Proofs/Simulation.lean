module

public import Proofs.Mixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Classical simulation of adaptive and one-batch quantum computations. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {A W : Type} [Fintype W] [Fintype A] {q : ℕ} {u v : Cube A → W → ℝ}
  {a b : Path A q → W → ℝ} {T : ℝ} {p : Signal A}

theorem Representation.transfer (ha : Representation u a) (hb : Representation v b)
    (ht : 0 < T) (h : ∑ i, ∑ j, |inner (a i) (b j)| ≤ T) :
    classical A (2*q) (fun x => inner (u x) (v x) / T) := by
  let c (ij : Path A q × Path A q) := inner (a ij.1) (b ij.2)
  let d (ij : Path A q × Path A q) := fun x => phase ij.1 x*phase ij.2 x
  have hc : ∑ ij, |c ij| ≤ T := by rw [Fintype.sum_prod_type];exact h
  have e (x) : inner (u x) (v x) = ∑ ij, c ij*d ij x := by
    rw [ha.expr,inner_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_comm,hb.expr,inner_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change phase i x*(phase j x * inner (b j) (a i)) =
      inner (a i) (b j)*(phase i x*phase j x)
    rw [inner_comm];ring
  simp only [e]
  exact simulate ht c hc d (fun _ => Tree.pair _ _)

theorem adaptive_transfer (h : adaptive A q p) :
    classical A (2*q) (fun x => p x / ((Fintype.card A:ℝ)+1)^q) := by
  refine Mix.scale h _ ?_
  rintro _ ⟨W,inst,u,v,hu,hv,rfl⟩
  obtain ⟨a,ha⟩ := expand_run hu
  obtain ⟨b,hb⟩ := expand_run hv
  refine ha.transfer hb (by positivity) ?_
  have h₁ := total_length ha.norm
  have h₂ := total_length hb.norm
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [Real.mul_self_sqrt (by positivity),path_card,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at h₃
  refine le_trans ?_ h₃
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => inner_cs _ _

theorem parallel_transfer (h : parallel A q p) :
    classical A (2*q) (fun x => p x / Real.sqrt (((Fintype.card A:ℝ)+1)^q)) := by
  refine Mix.scale h _ ?_
  rintro _ ⟨W,inst,u,v,hu,hv,rfl⟩
  obtain ⟨a,ha,_⟩ := expand_batch hu
  obtain ⟨b,hb,ho⟩ := expand_batch hv
  refine ha.transfer hb (by positivity) ?_
  have h₁ := total_length ha.norm
  rw [path_card,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at h₁
  exact le_trans (sum_le_sum (fun i _ => orthogonal_sum hb.norm ho (a i))) h₁

end WeakQueries
