module

public import Proofs.Substitution
import Mathlib.Tactic.Linarith

/-! Conditional distributions of the dual witness at the two output
values. Their low-degree moments coincide. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Substitution
open Finset
open scoped Classical
variable {A B : Type} [Fintype A] [Fintype B] {q d : ℕ}
    {f : Cube A → Bool} {g : Cube B → Bool} {ψ : Vec (Cube B)}

def condMass (ψ : Vec (Cube B)) (b : Bool) (x : Cube B) := |ψ x| + sign b*ψ x

theorem moments (h : dual ψ d) (b : Bool) {u : Vec (Cube B)} (hu : u ∈ low B d) :
    inner (condMass ψ b) u = ∑ x,|ψ x| *u x := by
  have eq : condMass ψ b = (fun x => |ψ x|) + sign b • ψ := rfl
  rw [eq,add_left,scale_left,h.2 _ hu,mul_zero,add_zero]
  rfl

theorem cond_sum (h : dual ψ d) (hd : 0 < d) (b : Bool) : ∑ x,condMass ψ b x = 1 := by
  simpa [inner,h.1] using moments h b (low_mono hd (low_constant (B:=B) 1))

omit [Fintype B] in
theorem cond_nonneg (ψ : Vec (Cube B)) (b : Bool) (x : Cube B) : 0 ≤ condMass ψ b x := by
  cases b <;>simp [condMass] <;>linarith [neg_le_abs (ψ x),le_abs_self (ψ x)]

omit [Fintype B] in
theorem cond_support (hs : ∀ y,ψ y*sign (g y) = |ψ y|) {x : Cube B} {b : Bool}
    (h : condMass ψ b x ≠ 0) : g x = b := by
  by_contra e
  apply h
  rw [condMass,← hs]
  cases hx : g x <;>cases b <;>simp_all

def mass (ψ : Vec (Cube B)) (z : Cube A) (y : A → Cube B) := ∏ i,condMass ψ (z i) (y i)
def average (ψ : Vec (Cube B)) (u : Vec (Cube (A × B))) (z : Cube A) :=
  ∑ y : A → Cube B,mass ψ z y * u (Function.uncurry y)

theorem mass_sum (h : dual ψ d) (hd : 0 < d) (z : Cube A) : ∑ y,mass ψ z y = 1 := by
  have e := Fintype.prod_sum (κ:=fun _ : A => Cube B) (fun i y => condMass ψ (z i) y)
  simpa [cond_sum h hd,mass] using e.symm

theorem strict_average (h : dual ψ d) (hd : 0 < d) (hs : ∀ y,ψ y*sign (g y) = |ψ y|)
    {u : Vec (Cube (A × B))} (hu : strict (blockCompose f g) u) :
    strict f (average ψ u) := by
  intro z
  have nonneg (y : A → Cube B) : 0 ≤ mass ψ z y := prod_nonneg fun _ _ => cond_nonneg _ _ _
  have aux (y : A → Cube B) (hy : mass ψ z y ≠ 0) :
      0 < sign (f z) * (mass ψ z y * u (Function.uncurry y)) := by
    have e : (fun i => g (y i)) = z :=
      funext fun i => cond_support hs ((prod_ne_zero_iff.mp hy) i (mem_univ i))
    have hh := hu (Function.uncurry y)
    change 0 < sign (f (fun i => g (y i))) * u _ at hh
    rw [e] at hh
    rw [mul_left_comm]
    exact mul_pos (lt_of_le_of_ne (nonneg y) (Ne.symm hy)) hh
  rw [average,mul_sum]
  apply sum_pos'
  · intro y _
    by_cases hm : mass ψ z y = 0
    · simp [hm]
    exact (aux y hm).le
  by_contra! e
  have hz : ∑ y,mass ψ z y = 0 := sum_eq_zero fun y hy => by
    by_contra hh
    exact (e y hy).not_gt (aux y hh)
  rw [mass_sum h hd] at hz
  norm_num at hz

omit [Fintype A] in
theorem unary (i : A) (u : Bool → ℝ) : (fun x : Cube A => u (x i)) ∈ low A 2 := by
  have h := low_mono (Nat.le_succ 1) (low_constant (B:=A) ((u false+u true)/2))
  convert (low A 2).add_mem h ((low A 2).smul_mem ((u false-u true)/2) (low_bit i)) using 1
  funext x
  cases e : x i <;>simp [e] <;>ring

end ParityComposition.Substitution
