module

public import Proofs.Substitution
import Mathlib.Tactic.Linarith

/-! Exact readout is equivalent to orthogonal final states across
different outputs. Two such computations suffice for an arbitrary
two-bit outer function. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Substitution
open Finset
open scoped Classical
variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] {q : ℕ}
    {f : Cube A → Bool} {g : Cube B → Bool}

theorem separate (h : decision f 0 q) :
    ∃ (W : Type) (_ : Fintype W) (U : CircuitFn A W) (a : Vec W),
      Circuit A W q U ∧ inner a a = 1 ∧ ∀ x y,f x ≠ f y → inner (U x a) (U y a) = 0 := by
  obtain ⟨W,_,U,a,M,hU,ha,_,e⟩ := h
  have he (x : Cube A) : M.act (U x a) = sign (f x) • U x a := by
    apply sub_eq_zero.mp
    apply definite
    apply le_antisymm _ (pos _)
    rw [sub_left,sub_right,sub_right,M.preserve,scale_left,scale_right,scale_right,
      symm (M.act _),scale_left,hU.norm,ha,mul_one,sign_mul]
    linarith [e x]
  refine ⟨_,inferInstance,U,a,hU,ha,fun x y h => ?_⟩
  have h₁ := M.preserve (U x a) (U y a)
  rw [he,he,scale_left,scale_right] at h₁
  cases hx : f x <;>cases hy : f y <;>simp [hx,hy] at h h₁ <;>linarith

theorem readout {U : CircuitFn A W} {a : Vec W} (hU : Circuit A W q U) (ha : inner a a = 1)
    (h : ∀ x y,f x ≠ f y → inner (U x a) (U y a) = 0) : decision f 0 q := by
  have e : Moment.gram (fun x => U x a) = Moment.gram (fun x => sign (f x) • U x a) := by
    funext x y
    by_cases hxy : f x = f y
    · simp [Moment.gram,hxy,← mul_assoc]
    simp [Moment.gram,h x y hxy]
  obtain ⟨G,hG⟩ := Moment.align _ _ e
  obtain ⟨V,hV,hv⟩ := hU.reverse
  rw [decision_iff,two_mul]
  refine ⟨_,inferInstance,_,a,a,(hU.free G).append hV,ha,ha,fun x => ?_⟩
  rw [symm,hv,hG,scale_left,hU.norm,ha,mul_one,sign_mul]
  norm_num

theorem pair_decide (f : Cube Bool → Bool) (h : decision g 0 q) :
    decision (blockCompose f g) 0 (q+q) := by
  obtain ⟨W,_,U,a,hU,ha,e⟩ := separate h
  obtain ⟨Y,hY,hy⟩ := (on_block hU true).columns W
  obtain ⟨Z,hZ,hz⟩ := (on_block hU false).rows W
  refine readout (a:=tensor a a) (hY.append hZ) (by rw [tensor_inner,ha,mul_one]) ?_
  intro x y he
  rw [hy,hy,hz,hz,tensor_inner]
  by_cases hx : g (fun j => x (true,j)) = g (fun j => y (true,j))
  · have hh : g (fun j => x (false,j)) ≠ g (fun j => y (false,j)) := by
      intro hh
      exact he (congrArg f (funext fun i => by cases i;exact hh;exact hx))
    rw [e _ _ hh,mul_zero]
  rw [e _ _ hx,zero_mul]

end ParityComposition.Substitution
