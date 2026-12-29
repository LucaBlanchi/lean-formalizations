module

public import Proofs.Alternating

@[expose] public section
namespace CyclicBar
variable {m : ℕ} {u : Bool → ZMod m} {h : ZMod m}

theorem even_eval (k : ℕ) (h₀ : carry (u false) h = 0) (h₁ : carry (u true) h = 1) :
    eval (projEven u h k) (evenTest (k+1)) = 1 := by
  unfold projEven
  induction k with
  | zero => simp [allTape,tape,evenTest,prepend,h₀,h₁]
  | succ k ih =>
    rw [eval_all]
    have a (w : Word (ZMod m)) :
        evenTest (k+1+1) (join (u false) h w) = 0 := by
      rw [join,evenTest,prepend,h₀,zero_mul]
    have b (w : Word (ZMod m)) :
        evenTest (k+1+1) (join (u true) h w) = evenTest (k+1) w := by
      rw [join,evenTest,prepend,h₁,one_mul]
    rw [eval_zero (fun w _ => a w),zero_add,eval_congr (fun w _ => b w),ih]

theorem odd_eval (k : ℕ) (h₀ : carry h (u false) = 0) (h₁ : carry h (u true) = 1) :
    eval (projOdd u h k) (oddTest (k+1)) = bit h := by
  unfold projOdd
  rw [eval_map]
  induction k with
  | zero => simp [allTape,tape,oddTest,prepend,letter,h₀,h₁]
  | succ k ih =>
    rw [eval_all]
    have a (w : Word (ZMod m)) :
        oddTest (k+1+1) (h::join (u false) h w) = 0 := by
      rw [join,oddTest,prepend,h₀,zero_mul]
    have b (w : Word (ZMod m)) :
        oddTest (k+1+1) (h::join (u true) h w) = oddTest (k+1) (h::w) := by
      rw [join,oddTest,prepend,h₁,one_mul]
    rw [eval_zero (fun w _ => a w),zero_add,eval_congr (fun w _ => b w),ih]

theorem lone (k : ℕ) (s : Bool)
    (h₀ : carry (u false) h = 0) (h₁ : carry (u true) h = 1)
    (hb : ∀ s, bit (u s) = 1) :
    eval (tape u h [] k s) (oddTest k) = 1 := by
  induction k generalizing s with
  | zero => simp [tape,oddTest,letter,hb]
  | succ k ih =>
    rw [tape,eval_append,eval_map,eval_map]
    have a (w : Word (ZMod m)) : oddTest (k+1) (join (u false) h w) = 0 := by
      rw [join,oddTest,prepend,h₀,zero_mul]
    have b (w : Word (ZMod m)) : oddTest (k+1) (join (u true) h w) = oddTest k w := by
      rw [join,oddTest,prepend,h₁,one_mul]
    rw [eval_zero (fun w _ => a w),zero_add,eval_congr (fun w _ => b w),ih]

theorem other (k : ℕ) (s : Bool) (x : bit h = 0) :
    eval (tape u h [h] k s) (fun w => oddTest (k+1) (h::w)) = 0 := by
  have t (w : Word (ZMod m)) (hw : w ∈ tape u h [h] k s) : oddTest (k+1) (h::w) = 0 := by
    induction k generalizing s w with
    | zero =>
      obtain rfl : w = [u s,h] := by simpa [tape] using hw
      simp [oddTest,prepend,letter,x]
    | succ k ih =>
      rw [tape,List.mem_append] at hw
      rcases hw with e|e <;> obtain ⟨v,hv,rfl⟩ := List.mem_map.mp e
      · rw [join,oddTest,prepend,ih s _ hv,mul_zero]
      · rw [join,oddTest,prepend,ih (!s) _ hv,mul_zero]
  exact eval_zero t

theorem lens_eval (k : ℕ) (h₀ : carry (u false) h = 0) (h₁ : carry (u true) h = 1)
    (hb : ∀ s, bit (u s) = 1) (x : bit h = 0) :
    eval (lens u h k) (oddTest (k+1)) = 1 := by
  rw [lens,eval_append,lone _ _ h₀ h₁ hb,eval_map,other _ _ x,add_zero]

end CyclicBar
