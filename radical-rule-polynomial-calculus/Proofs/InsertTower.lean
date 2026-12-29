module
public import Proofs.Sequence
@[expose] public section
noncomputable section
namespace RadicalPC.Substitution
open Finset MvPolynomial
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J
variable {D w : ℕ}
local notation "Vec₁" => Vec (J × T) K
local notation "Seq₁" => ℕ → Vec (J × T) K



theorem extend_tower {p : Seq₁} (room : Enough K J T D)
    (hp : ∀ k, Starts (w+k*t) (p k))
    (h0 : ∀ I : Finset (J × T), I.card+t < D → step (p 0) I = 0)
    (hs : ∀ k (I : Finset (J × T)), I.card+t < D → step (p (k+1)) I = p k I) :
    ∃ q : Seq₁, Good D w q ∧ ∀ k (I : Finset (J × T)), I.card < D → q k I = p k I := by
  let rhs : Seq₁ := fun k => Nat.casesOn (motive := fun _ => Vec₁) k 0 p
  have hh (k : ℕ) : ∃ v, Starts (w+k*t) v ∧ Solves D v (rhs k) ∧
      ∀ I : Finset (J × T), I.card < D → v I = p k I := by
    refine prolong room _ _ _ (hp k) (.inr ?_) ?_
    · cases k with
      | zero => exact fun _ _ => rfl
      | succ k =>
        intro I hi
        rw [Nat.succ_mul] at hi
        exact hp k I (by omega)
    · cases k with
      | zero => exact h0
      | succ k => exact hs k
  choose q hq hq' e using hh
  refine ⟨q,⟨hq,hq' 0,?_⟩,e⟩
  intro k I hi
  rw [hq' (k+1) I hi,e k I (by have := room.pos;omega)]

/-- Split the inserted variable as a weight-zero moment and the
shift of a moment vanishing below t-1. -/
theorem split_tower {p : Seq₁} (room : Enough K J T D) (hp : Good D 0 p) (x : J × T) :
    ∃ a b : Seq₁, Good D 0 a ∧ Good D (t-1) b ∧
      ∀ I : Finset (J × T), I.card < D →
        p 0 (insert x I) = a 0 I ∧
        ∀ k, p (k+1) (insert x I) = a (k+1) I + b k I := by
  let f (k : ℕ) (I : Finset (J × T)) := p k (insert x I)
  obtain ⟨c,_,hc,e⟩ := prolong (w := 0) room (f 0) 0 D (fun _ hi => by omega)
    (.inl (by omega)) (by
      intro I hi
      unfold f
      rw [step_ins]
      exact hp.ann _ (by have := card_insert_le x I;omega))
  obtain ⟨a,ha,ha'⟩ := tower room c hc
  let b := fun k => f (k+1) - a (k+1)
  have wt (k : ℕ) : Starts (t-1+k*t) (b k) := by
    have := room.pos
    intro I hi
    have h' := card_insert_le x I
    have hq : (insert x I).card < 0+(k+1)*t := by rw [Nat.succ_mul];omega
    have hq' : I.card < 0+(k+1)*t := by rw [Nat.succ_mul];omega
    unfold b f
    rw [Pi.sub_apply,hp.weight _ _ hq,ha.weight _ _ hq',sub_zero]
  have next (k : ℕ) (I : Finset (J × T)) (hi : I.card+t < D) :
      step (b k) I = f k I - a k I := by
    have h : step (b k) I = step (f (k+1)) I - step (a (k+1)) I := by
      simp [step,b,sum_sub_distrib]
    rw [h,ha.next _ I hi.le]
    unfold f
    rw [step_ins,hp.next k _ (by have := card_insert_le x I;omega)]
  obtain ⟨d,hd,hd'⟩ := extend_tower room wt
    (by intro I hi;rw [next _ _ hi,ha',e I (by omega),sub_self])
    (fun k I hi => next (k+1) I hi)
  refine ⟨a,d,ha,hd,?_⟩
  intro I hi
  refine ⟨by rw [ha',e I hi],?_⟩
  intro k
  rw [hd' k I hi,show b k I = f (k+1) I - a (k+1) I from rfl,add_sub_cancel]

end RadicalPC.Substitution
