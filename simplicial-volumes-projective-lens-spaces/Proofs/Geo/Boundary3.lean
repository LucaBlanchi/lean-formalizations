module

public import Proofs.Geo.Faces3

/-! The integral boundary matrices and one extra row recording the degree test. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


open Matrix Module
variable {ι J : Type} [Fintype ι] {r : ℕ} [NeZero r]

def degree3 (u : Tet r) : ℤ := digit u.1 u.2.1 * (u.2.2.val : ℤ)

omit [NeZero r] in
lemma degree3_eq (u : Tet r) :
    (degree3 u : A) = tests (fun _ : Fin 1 => false) (listTet u) := by
  simp [degree3,tests,listTet,front,tile,-ZMod.natCast_val]

def isFace (y : Tr r) (z : Tr r) : ℤ := if z = y then 1 else 0
def matrix3 (t : ι → Tet r) : Matrix (Option (Triangles t)) ι ℤ :=
  Matrix.of fun j i => match j with
    | none => degree3 (t i)
    | some j => signs (t i) (isFace j.val)

def oneEdge (x y : ZMod r) : ℤ := if y = x then 1 else 0
def sides (u : Tr r) (y : ZMod r) : ℤ :=
  oneEdge u.1 y + oneEdge u.2 y - oneEdge (u.1+u.2) y

def matrix2 (t : ι → Tet r) : Matrix (Option (Triangles t)) (ZMod r) ℤ :=
  Matrix.of fun j => match j with
  | none => 0
  | some j => sides j.val

def eachCarry (t : ι → Tet r) : Option (Triangles t) → ℤ
  | none => 0
  | some j => digit j.val.1 j.val.2

lemma sides_eq (u : Tr r) (f : ZMod r → ℤ) :
    sides u ⬝ᵥ f = f u.1 + f u.2 - f (u.1+u.2) := by
  simp [sides,oneEdge,dotProduct,sub_mul,add_mul,ite_mul,sum_add_distrib,sum_sub_distrib]

omit [Fintype ι] in lemma carry_eq (t : ι → Tet r) :
    matrix2 t *ᵥ (fun i => (i.val:ℤ)) = (r:ℤ) • eachCarry t := by
  funext j
  cases j with
  | none => simp [mulVec,matrix2,eachCarry]
  | some j =>
    change sides j.val ⬝ᵥ _ = _ * (digit _ _ : ℤ)
    rw [sides_eq]
    exact sub_eq_of_eq_add' (by exact_mod_cast (add_digit j.val.1 j.val.2).symm)

omit [Fintype ι] [NeZero r] in lemma matrix2_double (t : ι → Tet r) (n : ℕ) (a : Fin n → Option (Triangles t))
    (c : Fin n → ZMod r) (_hc : Function.Injective c) (i : Fin n) :
    Double c (((matrix2 t).submatrix a c) i) := by
  have eg (x : ZMod r) : Simple c (oneEdge x ∘ c) :=
    ⟨some x,none,by ext j;simp [oneEdge,spike]⟩
  have z : Simple c 0 := ⟨none,none,(sub_self _).symm⟩
  cases e : a i with
  | none =>
    exact ⟨0,0,z,z,by ext j;simp [matrix2,e]⟩
  | some j =>
    let x := j.val.1
    let y := j.val.2
    exact ⟨_,spike c (some y) - spike c (some (x+y)),eg x,⟨some y,some (x+y),rfl⟩,by
      ext k
      simp [matrix2,e,sides,oneEdge,spike,x,y]
      ring⟩

omit [Fintype ι] in lemma matrix3_eval (t : ι → Tet r) (i : ι) (f : Tr r → A) :
    ∑ j : Triangles t, (matrix3 t (some j) i : A)* f j.val = signs (t i) f := by
  simp only [matrix3,Matrix.of_apply,signs,isFace,Int.cast_sum,Int.cast_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one,Int.cast_ite,Int.cast_zero,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single (faceIndex t (i,b))]
  · simp [faceIndex]
  · intro j _ hj
    have d : tri (t i) b ≠ j.val := fun h => hj (Subtype.ext h.symm)
    simp [d]
  simp
omit [Fintype ι] in
lemma matrix_product (t : ι → Tet r) : (matrix3 t)ᵀ * matrix2 t = 0 := by
  ext i x
  rw [mul_apply,Fintype.sum_option]
  simp only [transpose_apply,matrix2,Matrix.of_apply,Pi.zero_apply,mul_zero,zero_add,Matrix.zero_apply]
  have e := matrix3_eval t i (fun u => sides u x)
  simp only [Int.cast_id] at e
  rw [e,signs_eq];simp only [sides,add_assoc]
  ring

end CyclicBar.Geo
