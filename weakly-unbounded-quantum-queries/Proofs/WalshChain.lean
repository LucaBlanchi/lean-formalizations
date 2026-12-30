module

public import Proofs.Sharp
import Mathlib.Tactic.Positivity

/-! Walsh chains and their explicit Fourier coefficients on distinct tables. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Partition
open Finset
open scoped Classical
variable {A V : Type} [AddCommGroup V] [Fintype V] {q : ℕ}

def chain (L : Form V) : (q : ℕ) → (Fin q → V → A) → Cube A → V → ℝ
  | 0, _, _ => L.wave 0
  | q+1, a, x => L.transform (fun j => sign (x (a 0 j)) *
      chain L q (fun k => a k.succ) x j)

theorem chain_run (L : Form V) (a : Fin q → V → A) : Run A V q (chain L q a) := by
  induction q with
  | zero => exact .start _ (L.wave_norm 0)
  | succ q ih =>
    exact ((ih (fun k => a k.succ)).query (fun j => some (a 0 j))).free L.walsh

def weightSign (L : Form V) : (q : ℕ) → V → (Fin q → V) → Bit
  | 0, _, _ => 0
  | q+1, i, z => L.dot i (z 0) + weightSign L q (z 0) (fun k => z k.succ)

def chainValue (L : Form V) (q : ℕ) : Signal (Fin q × V) :=
  fun x => chain L q Prod.mk x 0

theorem chain_formula (L : Form V) (a : Fin q → V → A) (x : Cube A) (i : V) :
    chain L q a x i = (∑ z : Fin q → V, sign (weightSign L q i z) *
      ∏ k, sign (x (a k (z k)))) / Real.sqrt (Fintype.card V)^(q+1) := by
  induction q generalizing i with
  | zero => simp [chain,Form.wave_value,weightSign]
  | succ q ih =>
    let e : V × (Fin q → V) ≃ (Fin (q+1) → V) := Fin.consEquiv (fun _ => V)
    rw [← e.sum_comp,Fintype.sum_prod_type,chain]
    change (∑ j, sign (L.dot i j) * (sign (x (a 0 j)) *
      chain L q (fun k => a k.succ) x j)) / _ = _
    rw [pow_succ _ (q+1),← div_div]
    apply congrArg (· / Real.sqrt (Fintype.card V))
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [ih,← mul_div_assoc,← mul_div_assoc,mul_sum,mul_sum]
    apply congrArg (· / Real.sqrt (Fintype.card V)^(q+1))
    refine sum_congr rfl fun z _ => ?_
    simp only [e,weightSign,sign_add,Fin.prod_univ_succ,Fin.consEquiv_apply,
      Fin.cons_zero,Fin.cons_succ]
    ring

theorem chain_expansion (L : Form V) (x : Cube (Fin q × V)) :
    chainValue L q x = (∑ z : Fin q → V, sign (weightSign L q 0 z) *
      ∏ k, sign (x (k,z k))) / Real.sqrt (Fintype.card V)^(q+1) :=
  chain_formula L Prod.mk x 0

end WeakQueries.Partition
