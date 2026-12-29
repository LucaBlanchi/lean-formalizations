module

public import Proofs.ShiftGradient

@[expose] public section

namespace ZeroSeminorm.Polar

open Finset Filter Topology Encoding

variable {D : Data} {v : Form} {F : Point → ℤ}

theorem diff_eval (a b : State) (v : Form) :
    evaluate (fun i => a i - b i) v = evaluate a v - evaluate b v := by
  have E (l : List ℕ) :
      (l.map (fun i => a i - b i)).sum = (l.map a).sum - (l.map b).sum := by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.sum_cons,ih];abel
  unfold evaluate
  rw [E,E]
  abel

theorem ramp {B : Type} [AddCommGroup B] {e : ℤ →+ B} (hf : projected e D v F) (hr : ∀ i, 1 ≤ D.R i)
    {n : ℕ} (hm : remembers F D n)
    (w : State) (d : ℕ) (hd : 0 < d) (hw : ∀ i, |w i| ≤ d)
    (h : ∀ j < n, dot D.r j w = 0) : e (evaluate w v) = 0 := by
  let y (i : ℕ) : ℝ := (w i:ℝ) / d
  let a (t : ℤ) := cuts y t
  let s (t : ℤ) (j : ℕ) := if j < n then dot D.r j (a t) else 0
  have D₀ : (0:ℝ) < d := by exact_mod_cast hd
  have H (t : ℤ) : fits D (s t) := by
    intro j
    unfold s
    split
    · rename_i hj
      have R := dot_error D D.r j (cuts y t) (fun i => (t:ℝ)*y i)
        (fun i => by simpa [cuts] using cut_error y 0 t i)
      have V : eval D.r j y = 0 := by
        have E : y = fun i => (d:ℝ)⁻¹*(w i : ℝ) := by funext i;simp [y,div_eq_mul_inv,mul_comm]
        rw [E,eval_scaled,mul_eq_zero]
        exact Or.inr (by unfold eval;dsimp;exact_mod_cast (show
          ∑ i ∈ range (j+1), D.r j i * w i = 0 from h _ hj))
      rw [eval_scaled,V,mul_zero,sub_zero] at R
      exact_mod_cast R
    · simpa using margin_nonneg D D.r j
  have B (t : ℤ) (i : ℕ) : |a (t+1) i - a t i| ≤ 1 := by
    have H₀ : |y i| ≤ 1 := by
      rw [show y i = _ from rfl,abs_div,abs_of_pos D₀,div_le_one D₀]
      exact_mod_cast hw i
    obtain ⟨hl,hu⟩ := abs_le.mp H₀
    have h₁ := Int.floor_mono (show (t:ℝ)*y i - ((1:ℤ):ℝ) ≤ ((t+1:ℤ):ℝ)*y i by
      push_cast;linarith)
    have h₂ := Int.floor_mono (show ((t+1:ℤ):ℝ)*y i ≤ (t:ℝ)*y i + ((1:ℤ):ℝ) by
      push_cast;linarith)
    rw [Int.floor_sub_intCast] at h₁
    rw [Int.floor_add_intCast] at h₂
    change |⌊((t+1:ℤ):ℝ)*y i⌋ - ⌊(t:ℝ)*y i⌋| ≤ _
    rw [abs_le];omega
  have K (t : ℤ) : e (F (steady (s (t+1))) - F (steady (s t))) =
      e (evaluate (a (t+1)) v - evaluate (a t) v) := by
    rw [← diff_eval]
    refine transition hf hr (B t) hm (H t) (H (t+1)) ?_
    intro j hj
    simp only [s,ite_eq_left hj,dot,mul_sub,sum_sub_distrib]
  have Q (m : ℕ) :
      e (F (steady (s m)) - F (steady (s 0))) = e (evaluate (a m) v - evaluate (a 0) v) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      have h := K m
      rw [map_sub,map_sub] at ih h ⊢
      exact (sub_add_sub_cancel _ (e (F (steady (s m)))) _).symm.trans
        ((congrArg₂ (· + ·) h ih).trans (sub_add_sub_cancel _ _ _))
  have A₀ : a 0 = (fun _ => 0) := by funext i;simp [a,cuts]
  have A₁ : a d = w := by
    funext i
    simp only [a,cuts,Int.cast_natCast,y,mul_div_cancel₀ _ D₀.ne',Int.floor_intCast]
  have U : s d = s 0 := by
    funext j
    by_cases hj : j < n
    · simp [s,hj,A₁,h j hj,A₀,show dot D.r j (fun _ => 0) = 0 by simp [dot]]
    · simp [s,hj]
  have q := Q d
  rw [U,sub_self,map_zero,A₀,A₁,show evaluate (fun _ => (0:ℤ)) v = 0 by simp [evaluate],sub_zero] at q
  exact q.symm

end ZeroSeminorm.Polar
