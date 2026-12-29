module

public import Proofs.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Product laws and independent execution. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X : Type} [Fintype X] {m n : ℕ} {p : X → ℝ} {a b : ℝ} {f : Word X m → ℝ}
  {g : Word X n → ℝ}

theorem payoff_const (hp : law p) (m : ℕ) (a : ℝ) : payoff p (fun _ : Word X m => a) = a := by
  unfold payoff
  rw [← sum_mul,← Fintype.prod_sum (fun (_ : Fin m) (x : X) => p x)]
  simp [hp.2]

theorem payoff_mono (hp : law p) {g : Word X m → ℝ} (h : ∀ x, f x ≤ g x) :
    payoff p f ≤ payoff p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun _ _ => hp.1 _)

theorem payoff_le (hp : law p) (h : ∀ x, f x ≤ a) : payoff p f ≤ a :=
  (payoff_mono hp (g:=fun _ => a) h).trans_eq (payoff_const hp m a)

theorem le_payoff (hp : law p) (h : ∀ x, a ≤ f x) : a ≤ payoff p f :=
  (payoff_const hp m a).symm.trans_le (payoff_mono hp h)

def pairWord (X : Type) (m n : ℕ) : Word X m × Word X n ≃ Word X (m+n) where
  toFun x := Fin.append x.1 x.2
  invFun x := (x ∘ Fin.castAdd n,x ∘ Fin.natAdd m)
  left_inv x := by ext <;>simp
  right_inv x := by
    ext i
    cases i using Fin.addCases <;>simp

theorem payoff_product (p : X → ℝ) (f : Word X m → ℝ) (g : Word X n → ℝ) :
    payoff p (join f g) = payoff p f*payoff p g := by
  unfold payoff
  rw [← (pairWord X m n).sum_comp,Fintype.sum_prod_type,Fintype.sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Fin.prod_univ_add]
  simp only [pairWord,Equiv.coe_fn_mk,Fin.append_left,Fin.append_right,join,Function.comp_def]
  exact mul_mul_mul_comm _ _ _ _

theorem payoff_mix {I : Type} [Fintype I] (p : X → ℝ) (f : I → Word X m → ℝ) :
    payoff p (mix f) = (Fintype.card I : ℝ)⁻¹ * ∑ i, payoff p (f i) := by
  simp only [payoff,mix,mul_left_comm _ ((Fintype.card I : ℝ)⁻¹),← mul_sum]
  congr 1
  simp only [mul_sum]
  exact sum_comm

theorem continuous_payoff (f : Word X m → ℝ) : Continuous (fun p => payoff p f) :=
  by unfold payoff;fun_prop

theorem compact_law (X : Type) [Fintype X] : IsCompact {p : X → ℝ | law p} := by
  have hc : IsClosed {p : X → ℝ | law p} := by
    unfold law
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_eq (continuous_finsetSum _ fun _ _ => continuous_apply _) continuous_const)
  apply (isCompact_Icc (a:=(0:X → ℝ)) (b:=1)).of_isClosed_subset hc
  intro p hp
  exact ⟨hp.1,fun i => (single_le_sum (f:=p) (fun _ _ => hp.1 _) (mem_univ i)).trans_eq hp.2⟩

theorem law_exists (X : Type) [Fintype X] [Nonempty X] : ∃ p : X → ℝ, law p := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  refine ⟨fun i => if i=x then 1 else 0,fun _ => by dsimp only;split <;>norm_num,by simp⟩

end DirectProduct
