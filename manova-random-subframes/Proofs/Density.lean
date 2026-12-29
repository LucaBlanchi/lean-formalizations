module

public import Proofs.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {p s : ℝ}

def updates (f : Bits ι → ℝ) (b : Bits ι) :=
  ∑ i, (f (update b i true) - f b)

def dmass (s : ℝ) (b : Bits ι) :=
  ∑ i, (∏ j ∈ univ.erase i, prob s (b j)) * (if b i then (1:ℝ) else -1)

def select (s : ℝ) (v : Bool) := if v then (1-s)/s else -1

theorem mass_deriv (s : ℝ) (b : Bits ι) : HasDerivAt (fun x => mass x b) (dmass s b) s := by
  apply HasDerivAt.fun_finsetProd (f:=fun i x => prob x (b i)) (f':=fun i => if b i then (1:ℝ) else -1)
  intro i _
  cases he : b i
  · simpa [prob] using (hasDerivAt_id' s).const_sub (1:ℝ)
  · simpa [prob] using (hasDerivAt_id' s)

theorem mass_law (hs : 0 < s) (b : Bits ι) :
    (1-s)*dmass s b = ∑ i, mass s b * select s (b i) := by
  rw [dmass,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mass,←mul_prod_erase _ _ (mem_univ i)]
  cases b i <;> simp only [prob,select,ite_true,Bool.false_eq_true,ite_false]
  · ring
  field_simp

theorem select_updates (hs : 0 < s) (f : Bits ι → ℝ) (i : ι) :
    E s (fun b => select s (b i)*f b) = E s (fun b => f (update b i true) - f b) := by
  rw [←E_smooth s i,←E_smooth s i (fun b => f (update b i true) - f b)]
  congr 1; funext b
  simp [select]
  field_simp;ring

theorem updates_mean (hs : 0 < s) (f : Bits ι → ℝ) :
    (1-s)*(∑ b, dmass s b * f b) = E s (updates f) := by
  simp only [Finset.mul_sum,←mul_assoc,mass_law hs,Finset.sum_mul]
  unfold updates; rw [sum_comm]
  rw [E_sum (f:=fun i b => f (update b i true) - f b)]
  exact sum_congr rfl fun i _ => by simpa only [E,mul_assoc] using select_updates hs f i

theorem moving_mean (s : ℝ) {f : ℝ → Bits ι → ℝ} {g : Bits ι → ℝ}
    (h : ∀ b, HasDerivAt (fun x => f x b) (g b) s) :
    HasDerivAt (fun x => E x (f x)) ((∑ b, dmass s b*f s b) + E s g) s := by
  unfold E
  rw [←sum_add_distrib]
  exact HasDerivAt.fun_sum fun b _ => (mass_deriv s b).mul (h b)

theorem E_zero (f : Bits ι → ℝ) : E 0 f = f (fun _ => false) := by
  rw [E,sum_eq_single (fun _ => false)]
  · simp [mass,prob]
  · intro b _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hg : b i = true := by simpa using hi
    have hu : mass 0 b = 0 := prod_eq_zero (mem_univ i) (by simp [prob,hg])
    rw [hu,zero_mul]
  · simp

end ManovaMoments
