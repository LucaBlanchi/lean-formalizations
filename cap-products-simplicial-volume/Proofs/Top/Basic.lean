module

public import Proofs.ProjectiveSimplex
public import Proofs.Complex

/-! Singular chains over the binary field, including degree zero. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

abbrev F := ZMod 2
abbrev ss (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
open scoped Simplicial in
abbrev Sing (X : Type) [TopologicalSpace X] (m : ℕ) := ss X _⦋m⦌
abbrev Sc (X : Type) [TopologicalSpace X] (m : ℕ) := Chains F (ss X) m

def run : Sing X m ≃ C(Body m,X) := (TopCat.of X).toSSetObjEquiv _
def model (m : ℕ) : Sing (Body m) m := run.symm (ContinuousMap.id _)
def facet (m i : ℕ) : C(Body m,Body (m+1)) :=
  ⟨StdSimplex.map (skip m i).toOrderHom,StdSimplex.continuous_map _ _⟩

lemma run_face (x : Sing X (m+1)) (i : ℕ) :
    run (face i x) = (run x).comp (facet m i) := rfl

lemma twice {M : Type*} [AddCommGroup M] [Module F M] (z : M) : z+z = 0 := by
  have t := congrArg (fun r : F => r • z) (by decide : (1:F)+1=0)
  simpa only [add_smul, one_smul, zero_smul] using t

lemma flip {M : Type*} [AddCommGroup M] [Module F M] {x y : M} : x+y=0 ↔ x=y := by
  exact ⟨fun h => add_right_cancel (h.trans (twice y).symm),fun h => h ▸ twice y⟩

def cell (x : Sing X m) : Sc X m := Finsupp.single x 1

abbrev applyCell {M : Type*} [AddCommGroup M] [Module F M] (f : Sing X m → M) :
    Sc X m →ₗ[F] M := Finsupp.linearCombination F f

@[simp] lemma applyCell_cell {M : Type*} [AddCommGroup M] [Module F M] (f : Sing X m → M)
    (x : Sing X m) : applyCell f (cell x) = f x := by simp [cell,applyCell]

lemma cell_ext {M : Type*} [AddCommGroup M] [Module F M] {f g : Sc X m →ₗ[F] M}
    (h : ∀ x, f (cell x) = g (cell x)) : f = g := by
  ext x
  exact h x

def bd : Sc X (m+1) →ₗ[F] Sc X m := applyCell (boundary F)
def aug : Sc X 0 →ₗ[F] F := applyCell fun _ => 1

lemma bd_cell (x : Sing X (m+1)) :
    bd (cell x) = ∑ i ∈ range (m+2), cell (face i x) := by
  rw [bd,applyCell_cell]
  simp [boundary,show (-1:F) = 1 by decide,cell]

@[simp] lemma aug_cell (x : Sing X 0) : aug (cell x) = 1 := applyCell_cell _ _

lemma bd_bd (c : Sc X (m+2)) : bd (bd c) = 0 := by
  have e : (bd (m:=m)).comp (bd (X:=X)) = 0 := by
    refine cell_ext fun x => ?_
    have h := δ_closed F (cell (X:=X) (m:=m)) x
    simp only [δ,show (-1:F) = 1 by decide,one_pow,one_smul] at h
    simpa only [LinearMap.comp_apply,bd_cell,map_sum,LinearMap.zero_apply] using h
  exact LinearMap.congr_fun e c

lemma aug_bd (c : Sc X 1) : aug (bd c) = 0 := by
  have e : aug.comp (bd (m:=0) (X:=X)) = 0 := by
    refine cell_ext fun x => ?_
    simp only [LinearMap.comp_apply,bd_cell,map_sum,aug_cell,LinearMap.zero_apply]
    rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,twice]
  exact LinearMap.congr_fun e c

def Cycle : {m : ℕ} → Sc X m → Prop := fun {m} c => match m,c with
  | 0,_ => True
  | _+1,c => bd c = 0

lemma cycle_bd (c : Sc X (m+1)) : Cycle (bd c) := by
  cases m
  · trivial
  exact bd_bd c

lemma Cycle.add {c b : Sc X m} (h : Cycle c) (k : Cycle b) : Cycle (c+b) := by
  cases m
  · trivial
  simp [Cycle] at *
  rw [h,k,add_zero]

end CapVolume.Top
