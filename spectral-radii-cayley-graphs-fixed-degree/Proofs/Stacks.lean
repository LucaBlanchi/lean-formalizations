module
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
open List Function
namespace SpectralRadii.Stacks

/-- Each generator keeps a stack of the heights of its blockers at the
times when it was used. A matching top entry is popped instead of pushed.
Consecutive entries in each stack are distinct. -/
abbrev Stack (A : Type) := {l : List A // l.IsChain (· ≠ ·)}

noncomputable section
open Classical
variable {A : Type}

def flip (z : A) (s : Stack A) : Stack A :=
  if h : s.val.head? = some z then ⟨s.val.tail, s.property.tail⟩ else
    ⟨z :: s.val, by
      obtain ⟨_|⟨t,l⟩,hs⟩ := s
      · simp
      · exact isChain_cons_cons.mpr ⟨fun he => h (by simp [he]),hs⟩⟩

theorem flip_invol (z : A) : Involutive (flip z) := by
  rintro ⟨l,hl⟩
  apply Subtype.ext
  cases l with
  | nil => simp [flip]
  | cons i l =>
    by_cases h : i = z
    · subst i
      cases l with
      | nil => simp [flip]
      | cons j l =>
        have hj := (isChain_cons_cons.mp hl).1.symm
        simp [flip,hj]
    · simp [flip,h]

abbrev Store (X : Type) := X → Stack (X → ℕ)
variable {X : Type} (R : X → X → Prop)

def tag (x : X) (s : Store X) : X → ℕ := fun y =>
  if y = x ∨ R x y then 0 else (s y).val.length

def step (x : X) (s : Store X) : Store X :=
  update s x (flip (tag R x s) (s x))

theorem unchanged (x y : X) (s : Store X) (h : y = x ∨ R x y) :
    tag R x (step R y s) = tag R x s := by
  funext z
  by_cases e : z = y
  · subst z; simp [tag,h]
  · simp [tag,step,update_of_ne e]

theorem undo (x : X) : Involutive (step R x) := by
  intro s
  rw [step,unchanged R x x s (Or.inl rfl)]
  simp [step,flip_invol _ _]

def toggle (x : X) : Equiv.Perm (Store X) := Involutive.toPerm _ (undo R x)

theorem invol (x : X) : toggle R x * toggle R x = 1 :=
  Equiv.Perm.ext (undo R x)

theorem commute (sym : ∀ i j, R i j → R j i) (x y : X) (h : R x y) :
    Commute (toggle R x) (toggle R y) := by
  by_cases e : x = y
  · rw [e]
  apply Equiv.Perm.ext
  intro s
  change step R x (step R y s) = step R y (step R x s)
  rw [step, show step R y (step R x s) = update (step R x s) y (flip (tag R y (step R x s)) (step R x s y)) from rfl,unchanged R x y s (.inr h),
    unchanged R y x s (.inr (sym _ _ h))]
  simp only [step,update_of_ne e,update_of_ne (Ne.symm e)]
  exact update_comm (Ne.symm e) _ _ _

def zeroStore (X : Type) : Store X := fun _ => ⟨[],by simp⟩

def run (w : List X) : Store X := (w.map (toggle R)).prod (zeroStore X)

theorem run_cons (x : X) (w : List X) :
    run R (x::w) = step R x (run R w) := rfl

end
end SpectralRadii.Stacks
