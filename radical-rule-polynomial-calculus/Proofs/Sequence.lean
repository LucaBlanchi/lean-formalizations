module
public import Proofs.Substitution
public import Proofs.Split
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

structure Enough (K J T : Type) [Field K] [Fintype J] [Fintype T] (D : ℕ) : Prop where
  pos : 0 < Fintype.card T
  long : Long D (Fintype.card T) (Fintype.card J)
  safe : Safe K (D / Fintype.card T)

structure Good (D w : ℕ) (u : Seq₁) : Prop where
  weight : ∀ k, Starts (w+k*t) (u k)
  ann : Solves D (u 0) 0
  next : ∀ k, Solves D (u (k+1)) (u k)

theorem prolong (room : Enough K J T D) (u r : Vec₁) (k : ℕ)
    (hu : Starts w u) (hcut : w ≤ k ∨ ∀ I : Finset (J × T), I.card + t < w → r I = 0)
    (h : ∀ I : Finset (J × T), I.card+t < k → step u I = r I) :
    ∃ v, Starts w v ∧ Solves D v r ∧ ∀ I : Finset (J × T), I.card < k → v I = u I := by
  by_cases ht : t ≤ D
  swap
  · exact ⟨u,hu,fun I hi => by omega,fun _ _ => rfl⟩
  have hh (I : Finset (J × T)) (hi : I.card+t < max w k) : step u I = r I := by
    by_cases h' : I.card+t < k
    · exact h I h'
    have lt : I.card+t < w := by omega
    rw [hcut.resolve_left (by omega) I lt]
    apply sum_eq_zero
    intro j _
    apply hu
    have e := card_union_le I (row T j)
    rw [row_card] at e
    omega
  obtain ⟨v,hv,e⟩ := extend (D := D) ⟨room.pos,ht,room.long,room.safe⟩ u r (max w k) hh
  exact ⟨v,fun I hi => (e I (by omega)).trans (hu _ hi),hv,fun I hi => e I (by omega)⟩

theorem tower (room : Enough K J T D) (c : Vec₁) (hc : Solves D c 0) :
    ∃ p : Seq₁, Good D 0 p ∧ p 0 = c := by
  have lift (k : ℕ) (u : {v : Vec₁ // Starts (k*t) v}) :
      ∃ v : {v : Vec₁ // Starts ((k+1)*t) v}, Solves D v.val u.val := by
    obtain ⟨v,hv,hv',_⟩ := prolong (w := (k+1)*t) room 0 u.val 0 (fun _ _ => rfl)
      (.inr (by intro I h; rw [Nat.succ_mul] at h;exact u.property I (by omega))) (by intro I h;omega)
    exact ⟨⟨v,hv⟩,hv'⟩
  choose f hf using lift
  let seq : ∀ k : ℕ, {v : Vec₁ // Starts (k*t) v} := Nat.rec
    ⟨c,fun _ h => by simp at h⟩ f
  refine ⟨fun k => (seq k).val,⟨?_,hc,fun k => hf k (seq k)⟩,rfl⟩
  intro k
  rw [zero_add]
  exact (seq k).property

end RadicalPC.Substitution
