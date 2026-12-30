module

public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! Augmented singular chains indexed by the number of vertices. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

abbrev Body (m : ℕ) := StdSimplex ℝ (Fin m)
abbrev Sing (X : Type) [TopologicalSpace X] (m : ℕ) := C(Body m,X)
abbrev Sc (A : Type) [CommRing A] (X : Type) [TopologicalSpace X] (m : ℕ) := Sing X m →₀ A

def reindex (f : Fin m → Fin n) : C(Body m,Body n) :=
  ⟨StdSimplex.map f,StdSimplex.continuous_map _ _⟩

def face (j : Fin (m+1)) (x : Sing X (m+1)) : Sing X m := x.comp (reindex j.succAbove)

def cell (x : Sing X m) : Sc A X m := Finsupp.single x 1

abbrev applyCell {M : Type} [AddCommGroup M] [Module A M] (f : Sing X m → M) :
    Sc A X m →ₗ[A] M := Finsupp.linearCombination A f

@[simp] lemma applyCell_cell {M : Type} [AddCommGroup M] [Module A M] (f : Sing X m → M)
    (x : Sing X m) : applyCell (A:=A) f (cell x) = f x := by simp [cell,applyCell]

lemma cell_ext {M : Type} [AddCommGroup M] [Module A M] {f g : Sc A X m →ₗ[A] M}
    (h : ∀ x, f (cell x) = g (cell x)) : f = g := by
  ext x
  exact h x

def bd : Sc A X (m+1) →ₗ[A] Sc A X m :=
  applyCell fun x => ∑ i, (-1:A)^i.val • cell (face i x)

lemma bd_cell (x : Sing X (m+1)) :
    bd (A:=A) (cell x) = ∑ i, (-1:A)^i.val • cell (face i x) := applyCell_cell _ _

-- The two-face involution is adapted from Product Inequalities, Proofs/Faces.lean.
def interchange (p : Fin (n+2) × Fin (n+1)) : Fin (n+2) × Fin (n+1) :=
  if _h : p.1.val ≤ p.2.val then (p.2.succ,⟨p.1.val, by omega⟩)
  else (p.2.castSucc,⟨p.1.val-1,by omega⟩)

theorem interchange_involutive (p : Fin (n+2) × Fin (n+1)) :
    interchange (interchange p) = p := by
  rcases p with ⟨i,j⟩
  simp only [interchange]
  split <;> dsimp only [Fin.val_succ,Fin.val_castSucc] <;> split <;>
    apply Prod.ext <;> apply Fin.ext <;>
    simp only [Fin.val_castSucc,Fin.val_succ] at * <;> omega

theorem interchange_ne (p : Fin (n+2) × Fin (n+1)) : interchange p ≠ p := by
  intro h
  have he := congrArg Prod.fst h
  unfold interchange at he
  split at he <;> simp only [Fin.ext_iff, Fin.val_castSucc,Fin.val_succ] at he <;> omega

theorem interchange_face (p : Fin (n+2) × Fin (n+1)) :
    (interchange p).1.succAbove ∘ (interchange p).2.succAbove =
      p.1.succAbove ∘ p.2.succAbove := by
  funext k
  apply Fin.ext
  unfold interchange
  split <;> simp only [Function.comp_apply, Fin.succAbove] <;>
    split_ifs <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at * <;> omega

theorem interchange_sign (p : Fin (n+2) × Fin (n+1)) :
    (-1:A)^(interchange p).1.val * (-1:A)^(interchange p).2.val =
      -((-1:A)^p.1.val * (-1:A)^p.2.val) := by
  simp only [← pow_add,interchange]
  split
  · simp only [Fin.val_succ]
    rw [show p.2.val+1+p.1.val = (p.1.val+p.2.val)+1 by omega,pow_succ,mul_neg_one]
  · simp only [Fin.val_castSucc]
    rw [show p.1.val+p.2.val = p.2.val+(p.1.val-1)+1 by omega,pow_succ,mul_neg_one,neg_neg]

theorem cancel_faces (A : Type) [CommRing A] {E : Type*} [AddCommGroup E] [Module A E]
    (x : (Fin n → Fin (n+2)) → E) :
    ∑ i : Fin (n+2), ∑ j : Fin (n+1),
      (-1:A)^i.val • (-1:A)^j.val • x (i.succAbove ∘ j.succAbove) = 0 := by
  let f := fun p : Fin (n+2) × Fin (n+1) =>
    (-1:A)^p.1.val • (-1:A)^p.2.val • x (p.1.succAbove ∘ p.2.succAbove)
  rw [← Fintype.sum_prod_type f]
  refine Finset.sum_involution (fun p _ => interchange p) ?_
    (fun p _ _ => interchange_ne p) (fun _ _ => Finset.mem_univ _)
    (fun p _ => interchange_involutive p)
  intro p _
  simp only [f,smul_smul,interchange_face,interchange_sign,neg_smul,add_neg_cancel]

lemma bd_bd (c : Sc A X (m+2)) : bd (bd c) = 0 := by
  have e : (bd (m:=m)).comp (bd (A:=A) (X:=X)) = 0 := by
    refine cell_ext fun x => ?_
    simp only [LinearMap.comp_apply,bd_cell,map_sum,map_smul,Finset.smul_sum,LinearMap.zero_apply]
    refine Eq.trans ?_ (cancel_faces A (fun f : Fin m → Fin (m+2) =>
      cell (x.comp (reindex f)) : _ → Sc A X m))
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    congr 3
    ext z
    simp [face,reindex,StdSimplex.map_comp]
  exact LinearMap.congr_fun e c

def Cycle : {m : ℕ} → Sc A X m → Prop := fun {m} c => match m,c with
  | 0,_ => True
  | _+1,c => bd c = 0

lemma cycle_bd (c : Sc A X (m+1)) : Cycle (bd c) := by
  cases m
  · trivial
  exact bd_bd c

instance : IsEmpty (Body 0) := by
  constructor
  intro x
  simpa using x.total_of_fintype

def empty (X : Type) [TopologicalSpace X] : Sing X 0 := ⟨isEmptyElim,continuous_of_discreteTopology⟩

lemma eq_empty (x : Sing X 0) : x = empty X := by ext t;exact isEmptyElim t

abbrev run : Sing X m ≃ C(Body m,X) := Equiv.refl _
def model (m : ℕ) : Sing (Body m) m := ContinuousMap.id _
abbrev facet (m : ℕ) (i : Fin (m+1)) := reindex i.succAbove

lemma run_face (x : Sing X (m+1)) (i : Fin (m+1)) :
    run (face i x) = (run x).comp (facet m i) := rfl

end CyclicBar.Geo
