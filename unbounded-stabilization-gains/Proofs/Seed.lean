module

public import Proofs.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Initial odd digits and budget for the recursive phases. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {a b k d X Y Z V R Q H I x y g h i j s r N p A L : ℕ}
  {D E : Finset ℕ}

theorem Shelf.lift (h : Shelf D R X) (hu : R ≤ V) : Shelf D V X :=
  ⟨h.odd,h.le,fun _ hi _ hj e => h.inj _ hi _ hj (e.of_dvd (Nat.pow_dvd_pow _ hu))⟩

def room (A L Q s : ℕ) := (s+4*(s/A))*(L+2*Q+8)+1
def suffix (L Q : ℕ) := L+1+2*Q

structure Ready (A L Q s X : ℕ) : Prop where
  odd : Odd X
  bound : X < 2^room A L Q s
  stock : ∃ D : Finset ℕ, s+1 ≤ 2*D.card ∧ Shelf D (suffix L Q) X ∧ Available s X D

theorem unit_ready (A L Q : ℕ) : Ready A L Q 0 1 := by
  refine ⟨by decide,by simp [room],{1},by simp,⟨by simp,by simp,by simp⟩,?_⟩
  exact ⟨fun _ => 1,0,⟨rfl,by simp⟩,Nat.zero_le _,rfl,by simp⟩

def seed (i : ℕ) := if i=0 then 1 else if i=1 then 2 else 2*i-1

theorem seed_chain (s : ℕ) : Chain seed s := by
  refine ⟨rfl,?_⟩
  intro i hi
  by_cases e : i = 0
  · subst i
    exact ⟨0,le_rfl,0,le_rfl,rfl⟩
  by_cases e' : i = 1
  · subst i
    exact ⟨1,le_rfl,0,Nat.zero_le _,rfl⟩
  exact ⟨i,le_rfl,1,by omega,by simp [seed,e,e'];omega⟩

theorem seed_ready (A Q : ℕ) (hs : s ≤ 2^L) : ∃ X, Ready A L Q s X := by
  by_cases sm : s ≤ 1
  · have hu := unit_ready A L Q
    have hu' := hu.bound
    obtain ⟨D,hD,hd,ha⟩ := hu.stock
    refine ⟨1,hu.odd,?_,D,by omega,hd,ha.mono (Nat.zero_le _) (Subset.refl _)⟩
    exact Nat.one_lt_two_pow (by unfold room;omega)
  let D := (range s).image fun i => 2*i+1
  have hc : D.card = s := by
    unfold D
    rw [card_image_of_injOn,card_range]
    intro i _ j _ he
    change 2*i+1 = 2*j+1 at he
    omega
  have hj : seed s = 2*s-1 := by simp [seed,show s ≠ 0 by omega,show s ≠ 1 by omega]
  have lt : 2*s-1 < 2^(L+1) := by rw [pow_succ];omega
  have lab (i : ℕ) (hi : i ∈ D) : Odd i ∧ i ≤ 2*s-1 ∧ ∃ j ≤ s, seed j = i := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := mem_range.mp hj
    refine ⟨⟨j,rfl⟩,by omega,?_⟩
    by_cases hz : j = 0
    · exact ⟨0,Nat.zero_le _,by simp [hz,seed]⟩
    exact ⟨j+1,by omega,by simp [seed,hz];omega⟩
  refine ⟨2*s-1,by rw [Nat.odd_iff];omega,?_,D,by omega,?_,
    seed,s,seed_chain _,Nat.le_add_left _ _,hj,fun i hi => (lab i hi).2.2⟩
  · refine lt.trans_le (Nat.pow_le_pow_right (by decide) ?_)
    unfold room
    have := Nat.le_mul_of_pos_left (L+2*Q+8) (show 0 < s+4*(s/A) by omega)
    omega
  refine Shelf.lift (R:=L+1) ⟨fun i hi => (lab i hi).1,fun i hi => (lab i hi).2.1,?_⟩
    (Nat.le_add_right _ _)
  intro i hi j hj he
  unfold Nat.ModEq at he
  rwa [Nat.mod_eq_of_lt ((lab i hi).2.1.trans_lt lt),
    Nat.mod_eq_of_lt ((lab j hj).2.1.trans_lt lt)] at he

theorem room_le (ha : 16 ≤ A) (hs : 1 ≤ s) :
    capacity (room A L (Q/2) (s/A)) (suffix L (Q/2)) Q (s-s/A) ≤ room A L Q s := by
  have div : 16*((s/A)/A) ≤ s/A := (Nat.mul_le_mul_right _ ha).trans (Nat.mul_div_le _ _)
  have div' : 16*(s/A) ≤ s := (Nat.mul_le_mul_right _ ha).trans (Nat.mul_div_le _ _)
  have e : s-s/A ≠ 0 := by omega
  have h₁ := Nat.mul_le_mul_left (s-s/A)
    (show suffix L (Q/2)+Q+1+5 ≤ L+2*Q+8 by unfold suffix;omega)
  have h₂ := Nat.mul_le_mul_left (s/A+4*(s/A/A))
    (show L+2*(Q/2)+8 ≤ L+2*Q+8 by omega)
  have h₃ := Nat.mul_le_mul_right (L+2*Q+8)
    (show 3*(s/A+4*(s/A/A))+(s-s/A) ≤ s+4*(s/A) by omega)
  unfold capacity room
  rw [ite_eq_right e]
  have h₄ : 1 ≤ s-s/A := by omega
  linarith only [h₁,h₂,h₃,h₄]

theorem Phase.ready (ha : 16 ≤ A) (hs : 1 ≤ s) (h :
    Phase D (s/A) X (room A L (Q/2) (s/A)) (suffix L (Q/2)) Q (s-s/A) Y) :
    Ready A L Q s Y := by
  have div : 16*(s/A) ≤ s := (Nat.mul_le_mul_right _ ha).trans (Nat.mul_div_le _ _)
  obtain ⟨E,he,hsh,he'⟩ := h.fresh
  refine ⟨h.odd,h.hi.trans_le (Nat.pow_le_pow_right (by decide) (room_le ha hs)),
    E,by omega,hsh.lift (by unfold suffix;omega),he'.mono (by omega) (subset_union_right)⟩

end ChainLengths
