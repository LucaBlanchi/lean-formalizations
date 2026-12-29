module
public import Proofs.DualCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Lower bounds for accepting polynomial amplitudes. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


variable {ε : ℝ} {l : ℕ}

theorem leakage (h : lin D) (hm : ∀ s : Finset A, #{u ∈ D | #(u ∆ s) ≤ r} ≤ l)
    (hl : l ≤ #D) (f : Cube A → Vec W) (hf : ∀ i, (fun x => f x i) ∈ low A (r+1))
    (hf₁ : ∀ x, test D x = true → 1-ε ≤ inner (f x) (f x))
    (hf₀ : ∀ x, test D x = false → inner (f x) (f x) ≤ ε) :
    (#D-l:ℝ)*(1-ε) ≤ (#D-1:ℝ)*l*ε := by
  let m := ((#D:ℝ)-l)*(1-ε)
  let d := (∑ x : Cube A, if test D x then (1:ℝ) else 0)
  have he : d * #D = Fintype.card (Cube A) := size h
  have p : 0 < d := pos_of_mul_pos_left (he.symm ▸ (by positivity : (0:ℝ) < Fintype.card (Cube A)))
    (Nat.cast_nonneg _)
  have z : (#D:ℝ) * (∑ x, if test D x then inner (f x) (f x) else 0) ≤
      l * ∑ x, inner (f x) (f x) := by
    have e := sum_le_sum (s:=univ) (fun i _ => compression h hm (hf i))
    rw [← mul_sum,← mul_sum] at e
    unfold inner at e
    rw [sum_comm,sum_comm (f:=fun i x => f x i * f x i)] at e
    convert e using 2
    swap; rfl
    exact sum_congr rfl fun x _ => by cases hx : test D x <;>simp [inner,restrict,hx]
  have z' (x : Cube A) : (if test D x then (1:ℝ) else 0) * (m + l*ε) - l*ε ≤
      #D * (if test D x then inner (f x) (f x) else 0) - l * inner (f x) (f x) := by
    cases hx : test D x
    · simp [mul_le_mul_of_nonneg_left (hf₀ x hx) (Nat.cast_nonneg (α:=ℝ) l)]
    have hi := mul_le_mul_of_nonneg_left (hf₁ x hx)
      (sub_nonneg.mpr (Nat.cast_le.mpr hl : (l:ℝ) ≤ #D))
    simp only [↓reduceIte,one_mul,add_sub_cancel_right]
    unfold m;linarith
  have s := sum_le_sum (s:=univ) (fun x _ => z' x)
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,sum_const,card_univ,
    nsmul_eq_mul,← he,← mul_sum,← mul_sum] at s
  apply le_of_mul_le_mul_left _ p
  unfold d m at *
  linarith only [s,z]

theorem decision_lower (h : lin D) (hm : ∀ s : Finset A, #{u ∈ D | #(u ∆ s) ≤ r} ≤ l)
    (hl : l ≤ #D) (t : decision (test D) ε r) :
    (#D-l:ℝ)*(1-ε) ≤ (#D-1:ℝ)*l*ε := by
  obtain ⟨W,hw,U,a,M,hU,ha,_,he⟩ := t
  let P := negative M
  have e (x) : inner (P (U x a)) (P (U x a)) = (1-inner (U x a) (M.act (U x a)))/2 := by
    unfold P
    rw [negative_eq,scale_left,scale_right,sub_left,sub_right,sub_right,M.preserve,
      hU.norm,ha,symm (M.act _)]
    ring
  apply leakage h hm hl _ (op_low P (hU.low a))
  · intro x hx;rw [e];specialize he x;rw [hx,sign_true] at he;linarith
  intro x hx;rw [e];specialize he x;rw [hx,sign_false] at he;linarith

theorem error_lower (h : lin D) (hm : ∀ s : Finset A, #{u ∈ D | #(u ∆ s) ≤ r} ≤ l)
    (hl : l ≤ #D) (hd : 1 < #D) :
    (#D-l:ℝ)/((#D-l:ℝ)+(#D-1:ℝ)*l) ≤ error (test D) r := by
  have p : (1:ℝ) < #D := by exact_mod_cast hd
  have z : (0:ℝ) < (#D-l:ℝ)+(#D-1:ℝ)*l := by
    have := mul_pos (sub_pos.mpr p) (by linarith : (0:ℝ) < #D)
    by_cases v : l=0
    · rw [v,Nat.cast_zero,sub_zero,mul_zero,add_zero];linarith
    have u := mul_pos (sub_pos.mpr p) (by positivity : (0:ℝ)<l)
    linarith [show (l:ℝ) ≤ #D from Nat.cast_le.mpr hl]
  refine le_csInf ⟨1/2, by norm_num, decision_iff.mpr (fair le_rfl)⟩ ?_
  intro ε he
  rw [div_le_iff₀ z]
  linarith [decision_lower h hm hl he.2]

end Code
end ParityComposition
