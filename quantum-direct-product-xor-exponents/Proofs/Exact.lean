module

public import Proofs.Formula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reading a finite input exactly and mapping it to a valid answer. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A : Type}

def pairAmp (_b : Bool) : ℝ := Real.sqrt 2 / 2

def pairVec (i : A) (x : Cube A) (b : Bool) :=
  phase x (if b then some i else none) * pairAmp b

theorem pair_pure (i : A) : Pure A Bool 1 (pairVec i) := by
  refine (Pure.start pairAmp ?_).query (fun b => if b then some i else none)
  simp [dot,pairAmp]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem pair_orth (i : A) (x y : Cube A) (h : x i ≠ y i) :
    dot (pairVec i x) (pairVec i y) = 0 := by
  cases hx : x i <;>cases hy : y i <;>simp [hx,hy,dot,pairVec,phase,pairAmp] at *

theorem encode (s : Finset A) :
    ∃ (I : Type) (_ : Fintype I) (v : Cube A → Vec I),Pure A I s.card v ∧
      ∀ x y i,i ∈ s → x i ≠ y i → dot (v x) (v y) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit,inferInstance,_,Pure.start (fun _ => 1) (by simp [dot]),by simp⟩
  | @insert j s hj ih =>
    obtain ⟨I,_,v,hv,he⟩ := ih
    rw [card_insert_of_notMem hj]
    refine ⟨_,inferInstance,_,pure_product hv (pair_pure j),?_⟩
    intro x y i hi h
    rw [dot_product]
    rcases mem_insert.mp hi with rfl|hi
    · rw [pair_orth _ _ _ h,mul_zero]
    rw [he x y i hi h,zero_mul]

variable [Fintype X] [Fintype A] {enc : X → Cube A} {R : X → Y → Prop}

theorem exact_reach (he : Function.Injective enc) :
    Reach enc (Fintype.card A) (fun x y => if y = x then 1 else 0) := by
  obtain ⟨I,_,v,hv,hh⟩ := encode (univ : Finset A)
  refine ⟨I,inferInstance,v,hv,Empty,inferInstance,fun _ => 0,?_⟩
  intro x y
  by_cases h : x = y
  · subst y
    rw [hv.norm]
    simp [dot]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (he.ne h)
  rw [hh _ _ _ (mem_univ i) hi]
  simp [dot,Ne.symm h]

theorem exact_search [Nonempty Y] (he : Function.Injective enc) (ok : ∀ x,∃ y,R x y)
    (n : ℕ) : ∃ f,Search enc R n (n*Fintype.card A) f ∧ ∀ x,f x = 1 := by
  choose o ho using ok
  have inj : Function.Injective (codes enc n) := by
    intro x y e
    ext i
    exact he (funext fun j => congrFun e (i,j))
  obtain ⟨f,hf,hh⟩ := (exact_reach inj).search R (fun x i => o (x i))
  refine ⟨f,by simpa using hf,fun x => le_antisymm (hf.bounded x).2 ?_⟩
  refine le_trans ?_ (hh x)
  unfold marks
  have hv : ∀ y : Word X n, rights R n y (fun i => o (y i)) := fun y i => ho _
  refine le_trans ?_ (single_le_sum ?_ (mem_univ x))
  · simp [hv]
  · intro j _; split;exact sq_nonneg _;exact le_rfl

end DirectProduct
