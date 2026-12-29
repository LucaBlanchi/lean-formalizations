module

public import Proofs.Transport

@[expose] public section
namespace CyclicBar

def standard : ℕ → Chain F
  | 0 => [[1]]
  | k+1 => (standard k).map (join 1 0) ++ (standard k).map (join 1 1)

theorem standard_shape (k : ℕ) (w : Word F) (h : w ∈ standard k) :
    w.length = 2*k+1 ∧ ∃ x, w = 1::x := by
  induction k generalizing w with
  | zero => simp [standard] at h; simp [h]
  | succ k ih =>
    simp only [standard,List.mem_append,List.mem_map] at h
    rcases h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩ <;> simp [join,(ih _ hx).1] <;> omega

theorem standard_length (k : ℕ) : (standard k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [standard,ih,pow_succ,mul_two]

theorem standard_value (k : ℕ) : eval (standard k) (oddTest k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : eval (standard k) (fun _ => 0) = 0 := eval_zero (by simp)
    rw [standard,eval_append,eval_map,eval_map]
    simp only [join,oddTest,prepend,show carry (1:F) 0 = 0 by decide,
      show carry (1:F) 1 = 1 by decide,zero_mul,one_mul,h,ih,zero_add]

theorem step_cancel (x : Word F) (f : Word F → ℤ) :
    integerDelta f (join 1 0 (1::x)) + integerDelta f (join 1 1 (1::x)) =
      integerDelta (fun v => f (join 1 0 v)) (1::x) +
      integerDelta (fun v => f (join 1 1 v)) (1::x) := by
  simp only [integerDelta,join,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.tail_cons,
    integerRest,zero_add,add_zero,CharTwo.add_self_eq_zero]
  ring

theorem std_boundary (k : ℕ) (f : Word F → ℤ) :
    ((standard k).map (integerDelta f)).sum = 0 := by
  induction k generalizing f with
  | zero => simp [standard,integerDelta,integerRest]
  | succ k ih =>
    rw [standard,List.map_append,List.sum_append,List.map_map,List.map_map,← List.sum_map_add]
    have e : (standard k).map (fun w => integerDelta f (join 1 0 w) +
        integerDelta f (join 1 1 w)) =
        (standard k).map (fun w => integerDelta (fun v => f (join 1 0 v)) w +
          integerDelta (fun v => f (join 1 1 v)) w) := by
      refine List.map_congr_left fun w hw => ?_
      obtain ⟨x,rfl⟩ := (standard_shape k w hw).2
      exact step_cancel x f
    simp only [Function.comp_def,e,List.sum_map_add,ih,zero_add]

variable {A : Type*} [Ring A]
def standardChain (A : Type*) [Ring A] (k : ℕ) : Formal A F :=
  (standard k).map (fun w => (1,w))

theorem std_degree (k : ℕ) : Degree (standardChain A k) (2*k+1) := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  exact (standard_shape k w hw).1

theorem std_closed (k : ℕ) : Closed (standardChain A k) := by
  intro f
  simp only [standardChain,List.map_map,Function.comp_def,one_mul]
  have e := congrArg (Int.castRingHom A) (std_boundary k f)
  simpa [map_list_sum,Function.comp_def] using e

theorem std_detect (φ : A →+* R) (k : ℕ) : detected φ k (standardChain A k) := by
  have e (z : Chain F) :
      reduction (read4 φ (z.map (fun w => (1,w)))) = z := by
    induction z with
    | nil => rfl
    | cons w z ih =>
      unfold reduction read4 units at ih ⊢
      simp at ih ⊢; exact ih
  unfold detected standardChain
  rw [e,standard_value]

theorem std_integral (k : ℕ) :
    (∃ z : Formal ℤ F, Degree z (2*k+1) ∧ Closed z ∧ detected (Int.castRingHom R) k z ∧
       intMass z = 2^k) ∧
    ∀ z : Formal ℤ F, Degree z (2*k+1) → Closed z → detected (Int.castRingHom R) k z →
      2^k ≤ intMass z := by
  refine ⟨⟨standardChain ℤ k,std_degree k,std_closed k,std_detect _ _,?_⟩,?_⟩
  · simp [intMass,standardChain,Function.comp_def,standard_length]
  · intro z u h d
    have e := odd_coarse (by decide : 2 ∣ 2) k _ (red_uniform (read_uniform (Int.castRingHom R) u))
      (red_cycle (read_cycle _ h)) d
    simp only [reduction,List.length_map] at e
    exact e.trans (integral_estimate z)

end CyclicBar
