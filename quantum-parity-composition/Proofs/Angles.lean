module

public import Proofs.Decisions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! No emptiness issue for the pure model: arbitrary angle functions
can be synthesized using reflections of a two-dimensional state. -/
@[expose] public section
noncomputable section
namespace ParityComposition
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


variable {W : Type} [Fintype W]

def Oracle.single (i : A) (f : W → Bool) : Oracle A W where
  part j :=
    { toFun := fun u k => if i=j ∧ f k then u k else 0
      map_add' := by intro u v;ext k;by_cases h : i=j ∧ f k <;>simp [h]
      map_smul' := by intro r v;ext k;by_cases h : i=j ∧ f k <;>simp [h] }
  adj j u v := by
    refine sum_congr rfl fun k _ => ?_
    by_cases h : i=j ∧ f k <;> simp [h]
  idem j v := by ext k;by_cases h : i=j ∧ f k <;> simp [h]
  disjoint j k h v := by
    ext l
    by_cases e : i=j
    · simp [e,h]
    · simp [e]

theorem single_step (i : A) (f : W → Bool) (x : Cube A) (u : Vec W) (w : W) :
    (Oracle.single i f).step x u w = if f w then sign (x i)*u w else u w := by
  simp only [Oracle.step,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single i]
  · cases h : f w <;>simp [Oracle.single,h] ;ring
  · intro j _ hj;simp [Oracle.single,Ne.symm hj]
  · simp

def Encodes (g : Vec (Cube A)) :=
  ∃ q U, Circuit A Bool q U ∧ ∀ x t, U x (circle t) = circle (t+g x)

theorem Encodes.const (t : ℝ) : Encodes (fun _ : Cube A => t) :=
  ⟨_,_,Circuit.start.free (rotation t),fun _ r => rotate_circle t r⟩

theorem Encodes.add {f g : Vec (Cube A)} (h : Encodes f) (k : Encodes g) :
    Encodes (fun x => f x+g x) := by
  obtain ⟨q,U,hU,hu⟩ := h
  obtain ⟨r,V,hV,hv⟩ := k
  exact ⟨_,_,hU.append hV,fun x t => by rw [hu,hv,add_assoc]⟩

theorem reflect_circle (i : A) (x : Cube A) (t : ℝ) :
    (Oracle.single i id).step x (circle t) = circle (sign (x i)*t) := by
  ext j
  rw [single_step]
  cases h : x i <;> cases j <;> simp [circle]

theorem Encodes.sign_mul {f : Vec (Cube A)} (h : Encodes f) (i : A) :
    Encodes (fun x => sign (x i)*f x) := by
  obtain ⟨q,U,hU,hu⟩ := h
  let P := Oracle.single i (id : Bool → Bool)
  refine ⟨_,_,((Circuit.start.query P).append hU).query P,fun x t => ?_⟩
  unfold P
  rw [reflect_circle,hu,reflect_circle,mul_add,← mul_assoc,ParityComposition.sign_mul,one_mul]

theorem encode (s : Finset A) (g : Vec (Cube A))
    (hg : ∀ x y, (∀ i ∈ s, x i = y i) → g x = g y) : Encodes g := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    have h : g = fun _ => g (fun _ => false) := funext fun _ => hg _ _ (by simp)
    rw [h];exact .const _
  | insert j s hj ih =>
    let t (a : Bool) (x : Cube A) := g (Function.update x j a)
    have ht (a : Bool) (x y : Cube A) (he : ∀ i ∈ s, x i = y i) : t a x = t a y := by
      apply hg
      intro i hi
      by_cases h : i=j
      · simp [h]
      rw [Function.update_of_ne h,Function.update_of_ne h]
      exact he i ((mem_insert.mp hi).resolve_left h)
    let f (x) := (t false x+t true x)/2
    let z (x) := (t false x-t true x)/2
    have hf := ih f (fun x y h => by unfold f;rw [ht false x y h,ht true x y h])
    have hz := ih z (fun x y h => by unfold z;rw [ht false x y h,ht true x y h])
    convert hf.add (hz.sign_mul j) using 1
    ext x
    have hh : t (x j) x = g x := by simp [t]
    cases he : x j <;> rw [he] at hh <;> simp [f,z,hh] <;>ring


theorem phase_exists (f : Cube A → Bool) : ∃ q, phase f q := by
  let a := fun x => if f x then π else 0
  obtain ⟨r,U,hU,h⟩ := encode univ a (fun x y h => congrArg a (funext fun i => h i (mem_univ i)))
  have hn : inner (circle 0) (circle 0) = 1 := by simp [circle,inner]
  refine ⟨r,Bool,inferInstance,U,circle 0,circle 0,hU,hn,hn,fun x => ?_⟩
  rw [h]
  ext i;cases e : f x <;> cases i <;> simp [a,e,circle]

end ParityComposition
