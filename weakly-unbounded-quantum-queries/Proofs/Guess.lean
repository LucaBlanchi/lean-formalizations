module

public import Proofs.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Guessing the entire tuple and checking it with one random character. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} 


def rhs : Seq r s → V → Addr r s V :=
  Sum.elim raw (fun i => addr (.inr i))

def guess (L : Form V) (a b : Seq r s → V) (x : Cube (Addr r s V)) :=
  sign (evaluate x (pref a)) *
    (sign ((L.array (Seq r s)).dot a b) * sign (∑ i, x (addr (.inl i) (b i))))

theorem parity {A I : Type} [Fintype I] (p : I → A) :
    Tree A (Fintype.card I) (fun x => sign (∑ i, x (p i))) := by
  let t (j : Fin (Fintype.card I)) := some (p ((Fintype.equivFin I).symm j))
  have eq (x : Cube A) : phase t x = sign (∑ i, x (p i)) := by
    rw [sign_sum,phase]
    exact Fintype.prod_equiv (Fintype.equivFin I).symm _ _ fun _ => rfl
  simpa [eq] using (Tree.leaf (A:=A) 0 0).prepend t

omit [Fintype V] in
theorem guess_tree (L : Form V) (a b : Seq r s → V) :
    Tree (Addr r s V) (2*(r+s)) (guess L a b) := by
  let t := fun i => rhs i (pref a i)
  let path (j : Fin (Fintype.card (Seq r s))) := some (t ((Fintype.equivFin _).symm j))
  have eq (x : Cube (Addr r s V)) : phase path x = sign (evaluate x (pref a)) := by
    rw [phase, Fintype.prod_equiv (Fintype.equivFin (Seq r s)).symm (fun i => address x (path i))
      (fun i => sign (x (t i))) (fun _ => rfl), ←sign_sum,Fintype.sum_sum_type]
    rfl
  have h := parity (fun i => addr (r:=r) (s:=s) (.inl i) (b i))
  have u : Tree (Addr r s V) (Fintype.card (Seq r s)) (fun x =>
      sign ((L.array (Seq r s)).dot a b) * sign (∑ i, x (addr (.inl i) (b i)))) := by
    rcases bit_cases ((L.array (Seq r s)).dot a b) with e|e
    · rw [e,sign_zero];simp only [one_mul];exact h
    simpa [e] using h.flip
  rw [two_mul, ← show Fintype.card (Seq r s)=r+s by simp [Seq]]
  unfold guess
  simpa only [eq] using u.prepend path

theorem random_guess (L : Form V) (r s : ℕ) :
    ∃ p, classical (Addr r s V) (2*(r+s)) p ∧ ∀ x a, L.labels addr x a →
      p x = sign (fn L x)*(1/(Fintype.card (Seq r s → V):ℝ)) := by
  let C := (Fintype.card (Seq r s → V):ℝ)
  let signal := fun (a : Seq r s → V) x => (∑ b, guess L a b x)/C
  have h (a : Seq r s → V) : classical (Addr r s V) (2*(r+s)) (signal a) :=
    Mix.uniform (guess L a) (fun b => Mix.pure (guess_tree L a b))
  refine ⟨_, Mix.uniform signal h,?_⟩
  intro x a ha
  have eq (u : Seq r s → V) : signal u x =
      if u = a ∘ Sum.inl then sign (fn L x) else 0 := by
    have e (b : Seq r s → V) : (∑ i, x (addr (.inl i) (b i))) =
        (L.array (Seq r s)).dot (a ∘ Sum.inl) b := sum_congr rfl fun _ _ => ha _ _
    simp only [signal,guess,e,← mul_sum,(L.array _).ortho]
    split <;> rename_i hh
    · subst u
      rw [answer ha]
      exact mul_div_cancel_right₀ _ (by positivity)
    simp
  simp [eq,div_eq_mul_inv]

end WeakQueries.Window
