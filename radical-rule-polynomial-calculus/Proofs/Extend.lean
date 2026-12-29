module
public import Proofs.Columns

@[expose] public section
noncomputable section
namespace RadicalPC
open Finset
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J

variable {D : ℕ}

structure Room (K J T : Type) [Field K] [Fintype J] [Fintype T] (D : ℕ) : Prop where
  pos : 0 < Fintype.card T
  fit : Fintype.card T ≤ D
  long : Long D (Fintype.card T) (Fintype.card J)
  safe : Safe K (D / Fintype.card T)

def Solves (D : ℕ) (u rhs : Vec (J × T) K) :=
  ∀ I : Finset (J × T), I.card + t ≤ D → step u I = rhs I

theorem extend (room : Room K J T D) (u rhs : Vec (J × T) K) (cut : ℕ)
    (ok : ∀ I : Finset (J × T), I.card + t < cut → step u I = rhs I) :
    ∃ v, Solves D v rhs ∧ ∀ I : Finset (J × T), I.card < cut → v I = u I := by
  suffices hh : ∀ n ≤ D, ∃ v, Solves n v rhs ∧ ∀ I : Finset (J × T), I.card < cut → v I = u I from
    hh D le_rfl
  intro n hn
  induction n with
  | zero =>
    have := room.pos
    exact ⟨u,fun _ h => by omega,fun _ _ => rfl⟩
  | succ n ih =>
    by_cases small : n+1 < cut ∨ n+1 < t
    · exact ⟨u,fun I h => ok I (by omega),fun _ _ => rfl⟩
    obtain ⟨v,hv,agree⟩ := ih (by omega)
    obtain ⟨w,hw,sw⟩ := solve_layer (k := n+1-t) room.pos (by omega) room.long room.safe
      (fun I => rhs I - step v I)
    refine ⟨v+w,?_,fun I hi => by rw [Pi.add_apply,hw I (by omega),add_zero,agree I hi]⟩
    intro I hi
    rw [step_add]
    by_cases he : I.card+t = n+1
    · rw [sw I (by omega),add_sub_cancel]
    rw [hv I (by omega)]
    have e : step w I = 0 := by
      apply sum_eq_zero
      intro j _
      apply hw
      have h := card_union_le I (row T j)
      rw [row_card] at h
      omega
    rw [e,add_zero]

def Starts (w : ℕ) (u : Vec (J × T) K) := ∀ I : Finset (J × T), I.card < w → u I = 0

theorem choose_upper (room : Room K J T D) {w : ℕ} (a : Vec (J × T) K) (h : Starts w a) :
    ∃ b, Solves D b a ∧ Starts (w+t) b := by
  have ok (I : Finset (J × T)) (hi : I.card+t < w+t) : step 0 I = a I := by
    simp [step,h I (by omega)]
  exact extend room 0 a (w+t) ok

structure Pair (J T K : Type) where
  lo : Vec (J × T) K
  hi : Vec (J × T) K

structure Valid (D w : ℕ) (p : Pair J T K) : Prop where
  lower : Starts w p.lo
  upper : Starts (w+t) p.hi
  annihilate : Solves D p.lo 0
  lift : Solves D p.hi p.lo

theorem make_pair (room : Room K J T D) {w : ℕ} (hw : w ≤ D) (a : Vec (J × T) K)
    (h : Starts w a) (ok : ∀ I : Finset (J × T), I.card+t < D → step a I = 0) :
    ∃ p : Pair J T K, Valid D w p ∧ ∀ I : Finset (J × T), I.card < D → p.lo I = a I := by
  obtain ⟨v,hv,agree⟩ := extend room a 0 D ok
  have hvw : Starts w v := fun I hi => (agree I (by omega)).trans (h I hi)
  obtain ⟨b,hb,bw⟩ := choose_upper room v hvw
  exact ⟨⟨v,b⟩,⟨hvw,bw,hv,hb⟩,agree⟩

theorem canonical (room : Room K J T D) :
    ∃ p : Pair J T K, Valid D 0 p ∧ p.lo ∅ = 1 := by
  obtain ⟨p,hp,e⟩ := make_pair room (Nat.zero_le _) (base _ _) (fun _ h => by omega) (by
    intro I _
    apply sum_eq_zero
    intro j _
    have ne : I ∪ row T j ≠ ∅ := by
      have h := card_le_card (subset_union_right (s₁ := I) (s₂ := row T j))
      rw [row_card] at h
      exact card_pos.mp (room.pos.trans_le h) |>.ne_empty
    simp [base,ne])
  exact ⟨p,hp,(e _ (by rw [card_empty]; exact room.pos.trans_le room.fit)).trans (by simp [base])⟩

end RadicalPC
