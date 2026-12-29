module
public import Proofs.Extend

@[expose] public section
noncomputable section
namespace RadicalPC
open Finset
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J

variable {D w : ℕ} {p : Pair J T K}

theorem Valid.weaken (h : Valid D w p) : Valid D 0 p :=
  ⟨fun _ hi => h.lower _ (by omega),fun _ hi => h.upper _ (by omega),h.annihilate,h.lift⟩

theorem step_ins (u : Vec (J × T) K) (x : J × T) (I : Finset (J × T)) :
    step (fun S => u (insert x S)) I = step u (insert x I) := by
  simp [step,insert_union]

theorem split_pair (room : Room K J T D) (h : Valid D 0 p) (x : J × T) :
    ∃ a b : Pair J T K, Valid D 0 a ∧ Valid D (t-1) b ∧
      ∀ I : Finset (J × T), I.card < D →
        p.lo (insert x I) = a.lo I ∧ p.hi (insert x I) = a.hi I + b.lo I := by
  let f (I : Finset (J × T)) := p.lo (insert x I)
  let g (I : Finset (J × T)) := p.hi (insert x I)
  obtain ⟨a,ha,ea⟩ := make_pair room (Nat.zero_le _) f (fun _ hi => by omega) (by
    intro I hi
    rw [show step f I = step p.lo (insert x I) from step_ins _ _ _]
    exact h.annihilate _ (by have := card_insert_le x I; omega))
  have start : Starts (t-1) (g - a.hi) := by
    intro I hi
    rw [Pi.sub_apply,ha.upper I (by omega),sub_zero]
    exact h.upper _ (by have := card_insert_le x I; omega)
  obtain ⟨b,hb,eb⟩ := make_pair room ((Nat.sub_le t 1).trans room.fit) _ start (by
    intro I hi
    have e : step (g - a.hi) I = step g I - step a.hi I := by simp [step,sum_sub_distrib]
    rw [e,ha.lift I hi.le,ea I (by omega),show step g I = step p.hi (insert x I) from step_ins _ _ _,
      h.lift _ (by have := card_insert_le x I; omega),sub_eq_zero])
  refine ⟨a,b,ha,hb,fun I hi => ⟨(ea I hi).symm,?_⟩⟩
  rw [eb I hi,Pi.sub_apply,add_sub_cancel]

end RadicalPC
