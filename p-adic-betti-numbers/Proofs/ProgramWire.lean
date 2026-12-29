module

public import Proofs.Word
public import Proofs.BaseLimit
public import Proofs.Group

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Step

inductive Test
  | digit
  | first
  | second
  deriving DecidableEq

instance : Fintype Test := ⟨{.digit,.first,.second},by intro t; cases t <;> simp⟩

abbrev Side := Test × Bool

/-- The two sides of each comparison. Left is false. When c is false
only the digit test is active. -/
def words (p j w u v : ℕ) (c : Bool) : Side → List Step
  | (.digit,false) => sPower 0 (p*j) ++ sPower w p
  | (.digit,true) => sPower 1 (p*(j+1))
  | (.first,false) => if c then sWord 0 ++ rWord u else []
  | (.first,true) => if c then sWord u ++ rWord 0 else []
  | (.second,false) => if c then sWord 0 ++ rWord v else []
  | (.second,true) => if c then sWord v ++ rWord 0 else []

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem comparisons_iff (a H : Module.End K V) (x : V) (N p j w u v : ℕ) (c : Bool) :
    comparisons a (cyc N H) (invOn N a) x p w u v j c ↔
      ∀ t, eval a H N (words p j w u v c (t,false)) x =
        eval a H N (words p j w u v c (t,true)) x := by
  have he (f : Test → Prop) : (∀ t, f t) ↔ f .digit ∧ f .first ∧ f .second :=
    ⟨fun h => ⟨h _,h _,h _⟩,fun h => by rintro (_|_|_); exact h.1; exact h.2.1; exact h.2.2⟩
  rw [he]
  cases c <;> simp [comparisons,words,eval_append,eval_pow,eval_r,eval_s]

/-- At each comparison a common terminal value is required. The auxiliary
wires are indexed by side and operation. -/
abbrev Ports (l : Side → List Step) := Σ i : Side, Fin (l i).length

def runs (a H : Module.End K V) (l : Side → List Step) (x : V) (u : Ports l → V) : Prop :=
  ∀ t, ∃ y,
    run a H (l (t,false)) x (fun i => u ⟨(t,false),i⟩) y ∧
    run a H (l (t,true)) x (fun i => u ⟨(t,true),i⟩) y

def portOp (a H : Module.End K V) (l : Side → List Step) (i : Ports l) :=
  diff a H ((l i.fst).get i.snd)

def centre (a H : Module.End K V) (N : ℕ) (l : Side → List Step) (i : Ports l) :=
  canon a H N (l i.fst) i.snd

theorem runs_iff {a H : Module.End K V} {N : ℕ} [NeZero (N : K)]
    (ha : a^N=1) (hh : H^N=1) (l : Side → List Step) (x : V) (u : Ports l → V) :
    runs a H l x u ↔
      (∀ t, eval a H N (l (t,false)) x = eval a H N (l (t,true)) x) ∧
      ∀ i, portOp a H l i (u i)=portOp a H l i (centre a H N l i x) := by
  simp only [runs,run_iff ha hh]
  constructor
  · intro h
    constructor
    · intro t
      obtain ⟨y,⟨hl,_⟩,hr,_⟩ := h t
      exact hl.symm.trans hr
    · rintro ⟨⟨t,b⟩,i⟩
      obtain ⟨y,⟨_,hl⟩,_,hr⟩ := h t
      cases b
      · exact hl i
      · exact hr i
  · rintro ⟨h,he⟩ t
    exact ⟨_,⟨rfl,fun i => he ⟨(t,false),i⟩⟩,h t,fun i => he ⟨(t,true),i⟩⟩

end PadicBetti.Affine
