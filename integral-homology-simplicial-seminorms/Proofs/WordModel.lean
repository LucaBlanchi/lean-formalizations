module

public import Proofs.Certificates
public import Proofs.RealTransfer

@[expose] public section

namespace ZeroSeminorm.Words

open Digits

/-- An effective presentation by names. The kernel test needs only positive
witnesses and never a decision procedure for the word problem. -/
structure Names (G : Type) [Group G] where
  read : ℕ → G
  onto : Function.Surjective read
  test : CE (fun a : (ℕ × ℕ) × (ℕ × ℕ) =>
    (read a.1.1)⁻¹ * read a.1.2 = (read a.2.1)⁻¹ * read a.2.2)

abbrev Atom := List ℕ
abbrev Expr := List Atom × List Atom

def plus (x y : Expr) : Expr := (x.1 ++ y.1, x.2 ++ y.2)
def opp (x : Expr) : Expr := (x.2, x.1)
def mass (x : Expr) : ℕ := x.1.length + x.2.length

def copies (d : ℕ) (x : Expr) : Expr :=
  ((List.range d).flatMap (fun _ => x.1),(List.range d).flatMap (fun _ => x.2))

variable {G : Type} [Group G]
noncomputable section

def tuple (A : Names G) (n : ℕ) (a : Atom) : Fin (n+1) → G :=
  fun i => A.read (a.getD i.val 0)

def coords (A : Names G) (n : ℕ) (a : Atom) := Bar.normTuple (tuple A n a)

def tally {α : Type} (l : List α) : α →₀ ℤ :=
  (l.map (fun x => Finsupp.single x (1:ℤ))).sum

def expand (A : Names G) (n : ℕ) (l : List Atom) : Chains ℤ G n :=
  tally (l.map (coords A n))

def value (A : Names G) (n : ℕ) (x : Expr) : Chains ℤ G n :=
  expand A n x.1 - expand A n x.2

def real {α : Type} (x : α →₀ ℤ) : Chain α :=
  Finsupp.mapRange (fun c : ℤ => (c:ℝ)) (by simp) x

theorem real_add {α : Type} (x y : α →₀ ℤ) : real (x+y) = real x + real y := by
  apply Finsupp.ext
  intro i
  change _ = (↑(x i) : ℝ) + ↑(y i)
  simp [real]

theorem real_sub {α : Type} (x y : α →₀ ℤ) : real (x-y) = real x - real y := by
  apply Finsupp.ext
  intro i
  change _ = (↑(x i) : ℝ) - ↑(y i)
  simp [real]

@[simp] theorem real_zero (α : Type) : real (0 : α →₀ ℤ) = 0 := by
  apply Finsupp.ext
  intro i
  simp [real]

theorem real_single {α : Type} (i : α) : real (Finsupp.single i 1) = Chain.basis i := by
  rw [real,Finsupp.mapRange_single]
  simp [Chain.basis]

theorem coords_onto (A : Names G) (n : ℕ) : Function.Surjective (coords A n) := by
  intro x
  choose v hv using A.onto
  refine ⟨List.ofFn (fun i => v (Bar.unitTuple x i)),?_⟩
  have h : tuple A n (List.ofFn (fun i => v (Bar.unitTuple x i))) = Bar.unitTuple x := by
    funext j
    rw [tuple,List.getD,List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact j.isLt),List.getElem_ofFn]
    exact hv _
  rw [coords,h]
  funext j
  simp [Bar.normTuple,Bar.unitTuple]

variable (A : Names G) (n : ℕ)

@[simp] theorem expand_nil : expand A n [] = 0 := by simp [expand,tally]

theorem expand_cons (a : Atom) (l : List Atom) :
    expand A n (a::l) = simplex ℤ (tuple A n a) + expand A n l := by
  simp [expand,tally,simplex,coords]

theorem expand_append (l m : List Atom) :
    expand A n (l ++ m) = expand A n l + expand A n m := by
  simp [expand,tally]

@[simp] theorem value_empty : value A n ([],[]) = 0 := by simp [value]

theorem value_plus (x y : Expr) : value A n (plus x y) = value A n x + value A n y := by
  simp only [value,plus,expand_append]
  abel

theorem value_opp (x : Expr) : value A n (opp x) = -value A n x := by simp [value,opp]

theorem value_copies (d : ℕ) (x : Expr) : value A n (copies d x) = d • value A n x := by
  induction d with
  | zero => simp [copies]
  | succ d ih =>
    rw [add_smul,one_smul,← ih,← value_plus]
    simp [copies,plus,List.range_succ]

theorem mass_plus (x y : Expr) : mass (plus x y) = mass x + mass y := by
  simp [mass,plus]; omega

theorem mass_opp (x : Expr) : mass (opp x) = mass x := Nat.add_comm _ _

theorem mass_copies (d : ℕ) (x : Expr) : mass (copies d x) = d * mass x := by
  induction d with
  | zero => simp [copies,mass]
  | succ d ih =>
    rw [Nat.succ_mul,← ih,← mass_plus]
    simp [copies,plus,List.range_succ]

end
end ZeroSeminorm.Words
