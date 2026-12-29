module

public import Proofs.Cochains

@[expose] public section

open scoped Simplicial
open Finset

namespace JSJLocal

universe u v
variable {X : SSet.{u}} {m n d q : ℕ} {R : Type v} [CommRing R] {I : Type*}

theorem δ_cup (a : X _⦋d⦌ → R) (b : X _⦋q⦌ → R) (x : X _⦋n+1⦌) (h : d+q=n) :
    δ R (fun z : X _⦋n⦌ => a (front d z) * b (back q z)) x =
      δ R a (front (d+1) x) * b (back q x) +
        (-1:R)^d * (a (front d x) * δ R b (back (q+1) x)) :=
  leibniz a b x h

theorem form_closed {a y : X _⦋2⦌ → R} {z : X _⦋1⦌ → R}
    (ha : Closed R a) (hy : Closed R y) (hz : Closed R z) (k : ℕ) :
    Closed R (form a y z k) := by
  induction k with
  | zero =>
    intro x
    have H := δ_cup y z (n := width 0+1) x rfl
    have hv : δ R y _ = 0 := hy (front 3 x)
    have hw : δ R z _ = 0 := hz (back 2 x)
    rw [hv,hw,zero_mul,mul_zero,mul_zero,zero_add] at H
    exact H
  | succ k ih =>
    intro x
    have H := δ_cup a (form a y z k) (n := width (k+1)+1) x (by rw [width]; omega)
    have hv : δ R a _ = 0 := ha (front 3 x)
    have hw : δ R (form a y z k) _ = 0 := ih (back (width k+1+1) x)
    rw [hv,hw,zero_mul,mul_zero,mul_zero,zero_add] at H
    exact H

theorem vanish {a : X _⦋1⦌ → R} {b : X _⦋q⦌ → R}
    {s : Finset I} {x : I → X _⦋q+1+1⦌} {c : I → R}
    (hc : Cycle s c x) (hb : Closed R b) :
    ∑ i ∈ s, c i * (δ R a (front 2 (x i)) * b (back q (x i))) = 0 := by
  refine Eq.trans ?_ (hc (fun z => a (front 1 z) * b (back q z)))
  apply sum_congr rfl
  intro i _
  have hv : δ R b _ = 0 := hb (back (q+1) (x i))
  rw [δ_cup a b _ (by omega), hv, mul_zero, mul_zero, add_zero]

variable [DecidableEq R]

theorem cut_cycle {a : X _⦋2⦌ → R} {s : Finset I} {x : I → X _⦋q+1+2⦌} {c : I → R}
    (hc : Cycle s c x) (ha : Closed R a) :
    Cycle (s.filter (fun i => a (front 2 (x i)) ≠ 0))
      (fun i => c i * a (front 2 (x i))) (fun i => back (q+1) (x i)) := by
  intro b
  rw [sum_subset (filter_subset _ s) (by
    intro i hi h
    have H := not_ne_iff.mp (fun hn => h (mem_filter.mpr ⟨hi, hn⟩))
    simp [H])]
  refine Eq.trans ?_ (hc (fun z => a (front 2 z) * b (back q z)))
  apply sum_congr rfl
  intro i _
  have hv : δ R a _ = 0 := ha (front 3 (x i))
  rw [δ_cup a b _ (by omega), hv, zero_mul, zero_add, neg_one_sq, one_mul, mul_assoc]

theorem cut_pair {a b : X _⦋2⦌ → R} {u : X _⦋1⦌ → R} {w : X _⦋q⦌ → R}
    {s : Finset I} {x : I → X _⦋q+1+1⦌} {c : I → R}
    (hc : Cycle s c x) (hw : Closed R w) (he : ∀ z, b z = a z - δ R u z) :
    ∑ i ∈ s.filter (fun i => b (front 2 (x i)) ≠ 0),
       c i * b (front 2 (x i)) * w (back q (x i)) =
    ∑ i ∈ s, c i * (a (front 2 (x i)) * w (back q (x i))) := by
  rw [sum_subset (filter_subset _ s) (by
    intro i hi h
    have H := not_ne_iff.mp (fun hn => h (mem_filter.mpr ⟨hi, hn⟩))
    simp [H])]
  simp only [he, mul_assoc, sub_mul, mul_sub, sum_sub_distrib, vanish (a := u) hc hw, sub_zero]

end JSJLocal
