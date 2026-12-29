module
public import Proofs.Strong
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]
variable {P : Pattern J} {j : J} {f m : Family J X}

def base (_ : J) : Finset (Finset J) := {∅}
def density (f : Family J X) : ℝ := 𝔼 x, ∏ i, f i x
def leaf (f : Family J X) (j : J) (x : J → X) := ∏ i ∈ univ.erase j, f i x
def slice (f : Family J X) (j : J) (x : J → X) := 𝔼 y, leaf f j (update x j y)

section
omit [Fintype X] [Nonempty X] [Fintype J]
omit [DecidableEq J] in theorem base_valid : Valid (base (J:=J)) := by intro i; simp [base]
omit [DecidableEq J] in theorem base_fresh (j : J) : Fresh base j := by intro i; simp [base]
theorem one_copy (p : Pair J X) (f : Family J X) (j : J) :
    copies base f j p = f j p.1 := by
  simp [copies,base,show mix p ∅ = p.1 by ext; simp [mix]]
end

theorem base_val (f : Family J X) : val base f = density f := by
  rw [val,pair_mean]
  simp [many,one_copy,density]

omit [Nonempty X] in
theorem on_edge (f : Family J X) (j : J) : Face j (slice f j) := by
  intro x z
  simp [slice]

omit [Fintype X] [Nonempty X] in
theorem changed (f : Family J X) (g : (J → X) → ℝ) (j : J) :
    leaf (update f j g) j = leaf f j := by
  ext x
  exact prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]

theorem first_mean (f : Family J X) (g : (J → X) → ℝ) (e : Face j g) :
    density (update f j g) = 𝔼 x, g x * slice f j x := by
  have t : Skip j (fun p : Pair J X => g p.1) := fun p x => e _ _
  have s := pull t (fun p => leaf f j p.1)
  rw [pair_mean,pair_mean (fun p : Pair J X => g p.1 * avg j (fun p => leaf f j p.1) p)] at s
  simp only [avg,put,Fintype.expect_const] at s
  unfold slice
  rw [← s]
  apply expect_congr rfl
  intro x _
  rw [← mul_prod_erase _ _ (mem_univ j),update_self]
  exact congrArg (fun l : (J → X) → ℝ => g x * l x) (changed f g j)

theorem second_mean (f : Family J X) (g : (J → X) → ℝ) (e : Face j g) :
    val (step base j) (update f j g) = 𝔼 x, g x * (slice f j x)^2 := by
  let m := fun (_:J) => g
  let b := fun p : Pair J X => g p.1
  let v := fun p : Pair J X => leaf f j p.1
  have s : Skip j b := fun p x => e _ _
  have r : Skip j (fun p => b p * avg j v p) := by
    intro p x
    simp only [s p x]; simp [avg,put]
  have k : Skip j (fun p => b p * v (flip j p)) := by
    intro p x
    simp only [s p x]; simp [v,flip,put]
  have h : val (step base j) (update f j g) =
      𝔼 p, b p * v (flip j p) * v p := by
    apply expect_congr rfl
    intro p _
    change many (step base j) (update f j (m j)) p = _
    rw [step_eq (base_fresh j)]
    simp only [one_copy,other,b,v,leaf,m]
    ring
  rw [h,pull k]
  have d : Involutive (flip (X:=X) j) := by rintro ⟨x,y⟩; simp [flip]
  calc
    _ = 𝔼 p, (b p * avg j v p) * v p := Fintype.expect_equiv d.toPerm _ _
      (fun p => by
        have a : b (flip j p) = b p := e _ _
        have c : avg j v (flip j p) = avg j v p := by simp [avg,v,put,flip]
        change _ = (b (flip j p) * avg j v (flip j p)) * v (flip j p)
        rw [a,c]; ring)
    _ = _ := by
      rw [pull r,pair_mean]
      simp [avg,b,v,put,slice,sq,mul_assoc]
end SimplexRemoval.Box
