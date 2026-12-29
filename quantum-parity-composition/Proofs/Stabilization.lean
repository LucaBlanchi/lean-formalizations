module
public import Proofs.TwistTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sharp stabilization of the Fourier completely bounded unit balls. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B W H : Type} [Fintype W] [Fintype H] [Fintype A] [Fintype B] {q t : ℕ}


namespace Probe

theorem scalar {p : Vec (Cube A)} {r : ℝ} (h : fcbLE p t r) (x : Cube A) : |p x| ≤ r := by
  let D (i : Option A) : Op Unit := letter x i • LinearMap.id
  have hc : contractive D := by
    intro i v; cases i with
    | none => simp [D,letter]
    | some i => simp [D,letter,← mul_assoc]
  have e (l : List (Option A)) : runWord D l 1 = word l x • (1:Vec Unit) := by
    induction l with
    | nil => simp [word,runWord]
    | cons i l ih =>
      change D i (runWord D l 1) = _
      rw [ih]
      simp [D,word,smul_smul,mul_comm]
  have he : inner (1:Vec Unit) 1 = 1 := by simp [inner]
  have y := h Unit _ 1 1 D (basis x) hc rfl (by rw [he];norm_num)
    (fun l _ => by rw [e,scale_right,he,mul_one,basis_left])
  rwa [basis_left,he,mul_one] at y

theorem upper {p : Vec (Cube A)} {r : ℝ} (h : ∀ x, |p x| ≤ r)
    (z : ∀ f : Cube A → Bool, L₀ f ≤ t) : fcbLE p t r := by
  intro H _ u v D μ hc huv hv ht
  let f (x) := decide (μ x < 0)
  have he (x) : μ x * sign (f x) = |μ x| := by
    by_cases q : μ x < 0
    · simp [f,q,abs_of_neg q]
    simp [f,q,abs_of_nonneg (le_of_not_gt q)]
  have g := unit_bound (z f) H _ u v D μ hc huv hv ht
  rw [inner,one_mul] at g
  simp only [he] at g
  have y : 0 ≤ r := (abs_nonneg _).trans (h (fun _ => false))
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans g) y))
  rw [mul_sum]
  exact sum_le_sum fun x _ => by rw [abs_mul,mul_comm r];gcongr; exact h x

theorem stabilization [Nonempty A] (ht : 2*Fintype.card A-1 ≤ t) (p : Vec (Cube A)) (r : ℝ) :
    fcbLE p t r ↔ ∀ x, |p x| ≤ r :=
  ⟨scalar,fun h => upper h fun f => (universal_phase f).trans ht⟩

theorem sharp_drop {n : ℕ} (a : n ≤ t) (b : t < 2*n-1) :
    ∃ (I : Type) (_ : Fintype I) (f : Cube I → Bool), Fintype.card I = n ∧
      ¬ fcbLE (fun x => sign (f x)) t 1 ∧ fcbLE (fun x => sign (f x)) (t+1) 1 := by
  let C := Fin (t-n+2)
  let E := Fin (n-(t-n+2))
  have c : Fintype.card C = t-n+2 := Fintype.card_fin _
  have g : Fintype.card E = n-(t-n+2) := Fintype.card_fin _
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  refine ⟨C ⊕ E,inferInstance,xorFn (conjunction C) (parity E),
    by rw [Fintype.card_sum];omega,obstruction (by omega) E (by omega),unit_bound ?_⟩
  rw [← L_zero,parity_add _ _ le_rfl (by norm_num),L_zero,and_cost]
  omega

end Probe
end ParityComposition
