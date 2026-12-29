module
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
/- Adapted locally from SpectralRadii.Stacks in the companion project. -/
open List Function
namespace Cheeger.Stacks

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


variable {R : X → X → Prop}
def Shortenable (R : X → X → Prop) (w : List X) : Prop :=
  ∃ (a b c : List X) (x : X), w = a ++ x :: (b ++ x :: c) ∧ ∀ y ∈ b, R x y

/-- On a word with no permitted cancellation, no stack ever pops. -/
theorem grow {w : List X} (h : ¬ Shortenable R w) :
    (∀ y, (run R w y).val.length = w.count y) ∧
    ∀ x z, (run R w x).val.head? = some z →
      ∃ a b, w = a ++ x :: b ∧ x ∉ a ∧ z = fun y => if y = x ∨ R x y then 0 else b.count y := by
  induction w with
  | nil => exact ⟨fun _ => rfl,fun _ _ h' => by cases h'⟩
  | cons i l ih =>
    have hl : ¬ Shortenable R l := by
      rintro ⟨a,b,c,x,rfl,hb⟩
      exact h ⟨i::a,b,c,x,rfl,hb⟩
    obtain ⟨size,top⟩ := ih hl
    have push : (run R l i).val.head? ≠ some (tag R i (run R l)) := by
      intro he
      obtain ⟨a,b,e,hi,ht⟩ := top _ _ he
      apply h
      refine ⟨[],a,b,i,by simp [e],?_⟩
      intro y hy
      by_contra hb
      have ne : y ≠ i := fun ey => hi (ey ▸ hy)
      have eq := congrFun ht y
      simp [tag,ne,hb,size] at eq
      rw [e,count_append,count_cons] at eq
      have := count_pos_iff.mpr hy
      omega
    constructor
    · intro y
      rw [run_cons,count_cons]
      by_cases ey : y = i
      · subst y; simp [step,flip,push,size]
      · simp [step,update_of_ne ey,size,Ne.symm ey]
    · intro x z hz
      rw [run_cons] at hz
      by_cases ex : x = i
      · subst x
        simp [step,flip,push] at hz
        exact ⟨[],l,rfl,by simp,by rw [← hz]; funext t; simp [tag,size]⟩
      · simp only [step,update_of_ne ex] at hz
        obtain ⟨a,b,e,ha,hb⟩ := top _ _ hz
        exact ⟨i::a,b,by rw [e]; rfl,by simp [ex,ha],hb⟩


end
end Cheeger.Stacks
