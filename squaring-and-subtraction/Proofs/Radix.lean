module

public import Proofs.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Shared tables of scaled radix digits and block Horner evaluation. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {B n r p w : ℕ} {S T : Set ℕ}


def Table (B w : ℕ) (S : Set ℕ) :=
  0∈S ∧ B^w∈S ∧ ∀ j<w, ∀d<B, d*B^j∈S

theorem Table.sub (h : Table B w S) (ht : S ⊆ T) : Table B w T :=
  ⟨ht h.1,ht h.2.1,fun j hj d hd => ht (h.2.2 j hj d hd)⟩

theorem mults (h : Bag r S) (h0 : 0∈S) (hp : p∈S) (d : ℕ) :
    ∃ T,S ⊆ T ∧ Bag (r+d) T ∧ ∀ i≤d,i*p∈T := by
  induction d with
  | zero => exact ⟨_,Set.Subset.rfl,h,by intro i hi;simp [show i=0 by omega,h0]⟩
  | succ d ih =>
    obtain ⟨T,ht,hT,hm⟩ := ih
    refine ⟨_,fun _ hx => .inr (ht hx),hT.new (hm d le_rfl) (ht hp)
      ((d+1)*p) (.inl (Nat.succ_mul d p)),?_⟩
    intro i hi
    by_cases e : i=d+1
    · exact .inl (by rw [e])
    exact .inr (hm i (by omega))

theorem table (B w : ℕ) : ∃ S,Bag (w*B) S ∧ Table B w S := by
  induction w with
  | zero =>
    rw [zero_mul]
    exact ⟨_,Bag.small 0,by simp [Table]⟩
  | succ w ih =>
    obtain ⟨S,hS,ht⟩ := ih
    obtain ⟨T,h,hT,hm⟩ := mults hS ht.1 ht.2.1 B
    rw [Nat.succ_mul]
    refine ⟨_,hT,h ht.1,?_,?_⟩
    · rw [pow_succ'];exact hm B le_rfl
    intro j hj d hd
    by_cases e : j=w
    · rw [e];exact hm _ hd.le
    exact h (ht.2.2 j (by omega) d hd)

theorem digit_group (h : Bag r S) (hb : 1<B) (ht : Table B w S) (hn : n<B^w) :
    ∃ T,S ⊆ T ∧ Bag (r+w) T ∧ n∈T := by
  induction w generalizing n with
  | zero =>
    rw [pow_zero] at hn
    exact ⟨_,Set.Subset.rfl,h,by rw [show n=0 by omega];exact ht.1⟩
  | succ w ih =>
    have hp : 0 < B^w := by positivity
    have hu : Table B w S := ⟨ht.1,by simpa using ht.2.2 w (Nat.lt_succ_self w) 1 hb,
      fun i hi => ht.2.2 i (by omega)⟩
    obtain ⟨T,hs,hT,hm⟩ := ih hu (Nat.mod_lt n hp)
    rw [pow_succ'] at hn
    have hd := (Nat.div_lt_iff_lt_mul hp).mpr hn
    refine ⟨_,fun _ hx => .inr (hs hx),hT.new hm (hs (ht.2.2 w (Nat.lt_succ_self w) _ hd)) n (.inl ?_),.inl rfl⟩
    rw [Nat.mul_comm,Nat.mod_add_div]

theorem blocks (h : Bag r S) (hb : 1<B) (ht : Table B w S) (q : ℕ) (hn : n<(B^w)^q) :
    ∃ T,S ⊆ T ∧ Bag (r+q*(w+2)) T ∧ n∈T := by
  induction q generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [zero_mul]
    exact ⟨_,Set.Subset.rfl,h,by rw [show n=0 by omega];exact ht.1⟩
  | succ q ih =>
    have hp : 0<B^w := by positivity
    rw [pow_succ] at hn
    obtain ⟨T,hs,hT,hm⟩ := ih ((Nat.div_lt_iff_lt_mul hp).mpr hn)
    obtain ⟨U,hu,hU,hv⟩ := digit_group hT hb (ht.sub hs) (Nat.mod_lt n hp)
    have h' := hU.new (hu (hs ht.2.1)) (hu hm) (B^w*(n/B^w)) (.inr rfl)
    rw [Nat.succ_mul,←Nat.add_assoc,←Nat.add_assoc]
    refine ⟨_,fun _ hx => .inr (.inr (hu (hs hx))),h'.new (Or.inr hv) (Or.inl rfl) n
      (.inl (Nat.mod_add_div n (B^w)).symm),.inl rfl⟩

end AMC.Simulation
