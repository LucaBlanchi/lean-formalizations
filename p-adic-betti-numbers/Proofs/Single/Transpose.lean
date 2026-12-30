module

public import Proofs.Single.Orthogonal

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {H K A Y : Type} [Group H] [Fintype H] [Field K]
variable (σ : A → H)

def adj : Expr Unit A → Expr Y A → Expr Y A
  | .atom _,v => v
  | .zero,_ => .zero
  | .sub a b,v => .sub (adj a v) (adj b v)
  | .shift a e,v => adj e (.shift a v)

def invmark (σ : A → H) := fun a => (σ a)⁻¹

theorem adj_dot (f : H → K) (g : Y → H → K) (e : Expr Unit A) (v : Expr Y A) :
    dot f (Expr.eval (Expr.trans K (invmark σ)) g (adj e v)) =
    dot (Expr.eval (Expr.trans K σ) (fun _ => f) e)
      (Expr.eval (Expr.trans K (invmark σ)) g v) := by
  induction e generalizing v with
  | atom x => rfl
  | zero => simp [adj,Expr.eval,dot]
  | sub a b ha hb =>
    simp only [adj,Expr.eval,dot,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]
    exact congrArg₂ (· - ·) (ha v) (hb v)
  | shift a e he =>
    rw [adj,he,Expr.eval,Expr.eval]
    exact (dot_rot (σ a) _ _).symm

def plus (e f : Expr Y A) : Expr Y A := .sub e (.sub .zero f)

variable [Fintype Y]

def column (F : Y → Expr Unit A) :=
  (univ.toList.map fun y => adj (F y) (.atom y)).foldr plus .zero

def action (K : Type) [Field K] (σ : A → H) (F : Y → Expr Unit A) :
    (Y → H → K) →ₗ[K] (H → K) where
  toFun g := Expr.eval (Expr.trans K (invmark σ)) g (column F)
  map_add' _ _ := Expr.eval_add ..
  map_smul' _ _ := Expr.eval_smul ..

theorem column_dot (F : Y → Expr Unit A) (f : H → K) (g : Y → H → K) :
    dot f (action K σ F g) =
      ∑ y, dot (Expr.eval (Expr.trans K σ) (fun _ => f) (F y)) (g y) := by
  have he (l : List Y) : dot f (Expr.eval (Expr.trans K (invmark σ)) g
      ((l.map fun y => adj (F y) (.atom y)).foldr plus .zero)) =
      (l.map fun y => dot (Expr.eval (Expr.trans K σ) (fun _ => f) (F y)) (g y)).sum := by
    induction l with
    | nil => simp [Expr.eval,dot]
    | cons a l ih =>
      simp only [List.map_cons,List.foldr_cons,List.sum_cons,plus,Expr.eval,zero_sub,sub_neg_eq_add]
      have hh := adj_dot σ f g (F a) (.atom a)
      rw [show Expr.eval (Expr.trans K (invmark σ)) g (.atom a) = g a from rfl] at hh
      rw [← ih,← hh]
      simp [dot,mul_add,sum_add_distrib]
  simpa [action,column] using he univ.toList

end PadicBetti.Single
