module

public import Proofs.Target
public import Proofs.DirectSum

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical Affine

variable {p M : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]

abbrev Tokens (p : ℕ) := Unit ⊕ Bool ⊕ (Bool × Fin 8) ⊕ Fin (p^4)

def letters (p : ℕ) (c : Bool) : Letters (Tokens p) where
  horiz := .inl ()
  vert := .inr (.inl true)
  cutoff := .inr (.inl false)
  atPower i := .inr (.inr (.inl (c,⟨i%8,Nat.mod_lt _ (by decide)⟩)))

def low (i : Fin (p^4)) : Tokens p := .inr (.inr (.inr i))

/-- The numerals 2,4,6 in the symbolic program denote marked exponents.
The successor symbols 5,7 denote one more than a marked exponent. -/
def key {R : Type} [Zero R] [One R] [Add R] (x y z : R) (n : ℕ) : R :=
  match n with
  | 0 => 0
  | 1 => 1
  | 2 => x
  | 4 => y
  | 5 => y + 1
  | 6 => z
  | 7 => z + 1
  | _ => 0

def powers (x y z : ℤ_[p]) (M i : ℕ) :=
  key (residue x M) (residue y M) (residue z M) (i%8)

theorem powers_reduce (x y z : ℤ_[p]) (M i : ℕ) :
    PadicInt.toZModPow M (key x y z (i%8)) = (powers x y z M i : ZMod (p^M)) := by
  unfold powers
  generalize i%8 = n
  unfold key
  split <;> simp [residue]

def marking (r : ℕ) (b w u v : ℤ_[p]) : Tokens p → Target p
  | .inl () => ⟨1,0⟩
  | .inr (.inl true) => ⟨0,1⟩
  | .inr (.inl false) => ⟨0,(p:ℤ_[p])^4⟩
  | .inr (.inr (.inl (c,i))) =>
    ⟨0,key (if c then w else b) (if c then u else b) (if c then v else b) i.val⟩
  | .inr (.inr (.inr i)) => ⟨0,if i.val < r then p else 1⟩

def actions (K : Type) [Field K] (M r : ℕ) (b w u v : ℤ_[p]) (t : Tokens p) :=
  right K (Target.red M (marking r b w u v t))

theorem horizontal (M r : ℕ) (b w u v : ℤ_[p]) (c : Bool) :
    actions K M r b w u v (letters p c).horiz = H p M K := by
  simp [actions,letters,marking,Target.red,H_right,h]

theorem low_action (M r : ℕ) (b w u v : ℤ_[p]) (i : Fin (p^4)) :
    actions K M r b w u v (low i) = A p M K ^ (if i.val < r then p else 1) := by
  rw [A_right,← right_pow,a_pow]
  by_cases e : i.val < r <;> simp [actions,marking,low,Target.red,e]

theorem marked (M r : ℕ) (b w u v : ℤ_[p]) (c : Bool) :
    Marks (actions K M r b w u v) (A p M K) (H p M K) p (letters p c)
      (powers (if c then w else b) (if c then u else b) (if c then v else b) M) := by
  refine ⟨horizontal M r b w u v c,?_,?_,?_⟩
  · simp [actions,letters,marking,A_right,Target.red,a]
  · rw [A_right,← right_pow,a_pow]
    simp [actions,letters,marking,Target.red]
  · intro i
    rw [A_right,← right_pow,a_pow]
    simp only [actions,letters,marking,Target.red,MonoidHom.coe_mk,OneHom.coe_mk,
      map_zero,powers_reduce]

def script (p j : ℕ) (c : Bool) := words p j 2 4 6 c

theorem relabel_power (d : ℕ → ℕ) (i k : ℕ) :
    (Step.sPower i k).map (relabel d) = Step.sPower (d i) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Step.sPower,Step.sWord,ih,relabel]

theorem relabel_script (j : ℕ) (c : Bool) (x y z : ℤ_[p]) (M : ℕ) :
    (fun i => (script p j c i).map (relabel (powers x y z M))) = plan j c x y z M := by
  funext i
  rcases i with ⟨(_|_|_),(_|_)⟩ <;> cases c <;>
    simp only [script,words,plan,List.map_append,relabel_power] <;> rfl

theorem block_rank (M r j : ℕ) (c : Bool) (b w u v : ℤ_[p]) :
    Module.finrank K (Expr.sol ((letters p c).rows (script p j c)) (actions K M r b w u v)) =
      nullity j c K (if c then w else b) (if c then u else b) (if c then v else b) M := by
  rw [Letters.rows_rank _ (marked M r b w u v c)]
  rw [relabel_script]
  rfl

end PadicBetti.Covers
