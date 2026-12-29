module

public import Proofs.Sharp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! No emptiness issue for the pure model: arbitrary angle functions
can be synthesized using reflections of a two-dimensional state. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {q : ℕ}

def circle (t : ℝ) (i : Bool) := if i then sin t else cos t

def rotation (t : ℝ) : Gate Bool where
  act :=
    { toFun := fun u i => if i then sin t*u false + cos t*u true else cos t*u false - sin t*u true
      map_add' := by intro u v;ext i;cases i <;> simp <;>ring
      map_smul' := by intro r u;ext i;cases i <;> simp <;>ring }
  preserve u v := by
    simp [inner]
    linear_combination (u false * v false + u true * v true) * sin_sq_add_cos_sq t

theorem rotate_circle (t r : ℝ) : (rotation t).act (circle r) = circle (r+t) := by
  ext i;cases i <;> simp [rotation,circle,sin_add,cos_add] <;>ring

def Encodes (g : Signal A) :=
  ∃ q : ℕ, ∀ {r : ℕ} (a : Signal A), Register A Bool r (fun x => circle (a x)) →
    Register A Bool (r+q) (fun x => circle (a x+g x))

theorem Encodes.const (t : ℝ) : Encodes (fun _ : Cube A => t) := by
  refine ⟨0,fun a h => ?_⟩
  simpa only [rotate_circle,Nat.add_zero] using h.free (rotation t)

theorem Encodes.add {f g : Signal A} (h : Encodes f) (k : Encodes g) :
    Encodes (fun x => f x+g x) := by
  obtain ⟨r,h⟩ := h
  obtain ⟨s,k⟩ := k
  refine ⟨r+s,fun a ha => ?_⟩
  simpa only [add_assoc] using k _ (h a ha)

theorem reflect_circle (i : A) (a : Signal A)
    (h : Register A Bool q (fun x => circle (a x))) :
    Register A Bool (q+1) (fun x => circle (sign (x i)*a x)) := by
  let p (j : Bool) := if j then some i else none
  have hp : routed p := by
    constructor
    · intro u v z;cases u <;> cases v <;>simp [p]
    have hs : Subsingleton {j // p j = none} := by
      constructor
      rintro ⟨u,hu⟩ ⟨v,hv⟩
      cases u <;> cases v <;>simp [p] at hu hv ⊢
    have : Nonempty A := ⟨i⟩
    exact (Fintype.card_le_one_iff_subsingleton.mpr hs).trans Fintype.card_pos
  convert h.query p hp using 1
  ext x j
  rcases bit_cases (x i) with e|e <;> cases j <;> simp [circle,p,address,e]

theorem Encodes.sign_mul {f : Signal A} (h : Encodes f) (i : A) :
    Encodes (fun x => sign (x i)*f x) := by
  obtain ⟨r,h⟩ := h
  refine ⟨1+r+1,fun a ha => ?_⟩
  simpa only [add_assoc,mul_add,← mul_assoc,WeakQueries.sign_mul,one_mul] using
    reflect_circle i _ (h _ (reflect_circle i a ha))

theorem encode (s : Finset A) (g : Signal A)
    (hg : ∀ x y, (∀ i ∈ s, x i = y i) → g x = g y) : Encodes g := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    have h : g = fun _ => g 0 := funext fun _ => hg _ _ (by simp)
    rw [h];exact .const _
  | insert j s hj ih =>
    let t (a : Bit) (x : Cube A) := g (Function.update x j a)
    have ht (a : Bit) (x y : Cube A) (he : ∀ i ∈ s, x i = y i) : t a x = t a y := by
      apply hg
      intro i hi
      by_cases h : i=j
      · simp [h]
      rw [Function.update_of_ne h,Function.update_of_ne h]
      exact he i ((mem_insert.mp hi).resolve_left h)
    let f (x) := (t 0 x+t 1 x)/2
    let z (x) := (t 0 x-t 1 x)/2
    have hf := ih f (fun x y h => by unfold f;rw [ht 0 x y h,ht 1 x y h])
    have hz := ih z (fun x y h => by unfold z;rw [ht 0 x y h,ht 1 x y h])
    convert hf.add (hz.sign_mul j) using 1
    ext x
    have hh : t (x j) x = g x := by simp [t]
    rcases bit_cases (x j) with he|he <;> rw [he] at hh ⊢ <;> simp [f,z,hh] <;>ring

theorem pure_admits [Nonempty A] (f : Cube A → Bit) : admits (pureRegister A) f := by
  let a := fun x => if f x = 0 then (0:ℝ) else π/2
  obtain ⟨r,h⟩ := encode univ a (fun x y h => congrArg a (funext fun i => h i (mem_univ i)))
  have hu : Register A Bool r (fun x => circle (a x)) := by
    simpa only [zero_add] using h (r:=0) (fun _ => 0)
      (.start _ (by simp [circle,inner]))
  let M := Gate.diagonal (fun i : Bool => if i then 1 else 0)
  refine ⟨r,1,exact_feasible ⟨Bool,inferInstance,_,M,?_,hu,?_,?_⟩⟩
  · rw [Fintype.card_bool]
    have := Fintype.card_pos (α:=A);omega
  · intro y;ext i
    change sign _*(sign _*y i) = _
    rw [← mul_assoc,sign_mul,one_mul]
  ext x
  rcases bit_cases (f x) with he|he <;> simp [a,he,inner,M,Gate.diagonal,circle]

end WeakQueries
