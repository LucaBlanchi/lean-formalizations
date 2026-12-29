module

public import Proofs.Families
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A phase chooses fresh pairs of source and gap greedily. A single
separation shift protects the preceding word once per phase. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {a b k d X Y Z V R Q H I x y g h i j s r N p : ℕ}
  {D E : Finset ℕ}

def Protect (V X Y : ℕ) := ∃ d t : ℕ, Y = 2^d*X + t ∧ 2^V*(t+2^V) ≤ 2^d

theorem Protect.first (hx : H < 2^V) (hg : 2*V+1 ≤ g) : Protect V X (2^g*X+H) := by
  refine ⟨g,H,rfl,?_⟩
  have ht := Nat.mul_le_mul_left (2^V) (show H+2^V ≤ 2^V*2 by omega)
  rw [← mul_assoc,← pow_add,← pow_succ,← two_mul] at ht
  exact ht.trans (Nat.pow_le_pow_right (by decide) hg)

theorem Protect.next (h : Protect V X Y) (hx : H < 2^V) (hg : 1 ≤ g) :
    Protect V X (2^g*Y+H) := by
  obtain ⟨d,t,rfl,he⟩ := h
  have b : H+2^V ≤ 2^g*2^V := by
    have := Nat.mul_le_mul_right (2^V) (Nat.pow_le_pow_right (by decide : 0 < 2) hg)
    rw [pow_one] at this
    omega
  refine ⟨g+d,2^g*t+H,by rw [pow_add];ring,?_⟩
  rw [pow_add,add_assoc]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left b (2^g*t))) ?_
  rw [← mul_add,mul_left_comm]
  exact Nat.mul_le_mul_left _ he

theorem Protect.prefix (h : Protect V X Y) (hx : Odd X) (hu : X < 2^V) :
    Prefix V X Y := by
  obtain ⟨d,t,he,ht⟩ := h
  exact ⟨hx,hu,d,t,he,lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_add_of_pos_right (by positivity)) (by positivity)) ht⟩

def bonus (V i : ℕ) := if i = 0 then 2*V+1 else 0

def capacity (V R Q i : ℕ) := V + i*(R+Q+1) + if i=0 then 0 else 2*V+1

structure Phase (D : Finset ℕ) (s X V R Q i Y : ℕ) : Prop where
  odd : Odd Y
  lo : X ≤ Y
  hi : Y < 2^capacity V R Q i
  safe : i = 0 ∧ Y = X ∨ Protect V X Y
  fresh : ∃ E, E.card = i ∧ Shelf E (R+Q) Y ∧ Available (s+i) Y (D ∪ E)

def Advance (D : Finset ℕ) (R Q V i Y Z : ℕ) := ∃ H ∈ D, ∃ g, R+bonus V i ≤ g ∧
  g < R+bonus V i+Q ∧ Z = 2^g*Y+H

theorem Phase.grow (h : Phase D s X V R Q i Y) (hd : Shelf D R X) (hr : 1 ≤ R)
    (hx : X < 2^V) :
    Many (D.card*Q-i) 1 fun Z => Advance D R Q V i Y Z ∧ Phase D s X V R Q (i+1) Z := by
  obtain ⟨E,he,hsh,ha⟩ := h.fresh
  have ex := hd.choices (Q:=Q) h.odd E (bonus V i)
    (fun h => by rw [he];by_contra he; simp [bonus,he] at h)
  rw [he] at ex
  apply ex.weaken (by simp) (by decide)
  rintro Z ⟨H,hh,g,hg,hg',rfl,hfresh⟩
  have hy : 1 ≤ g := by omega
  have odd := block_odd (x:=Y) hy (hd.odd _ hh)
  have hlo : Y ≤ 2^g*Y+H :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)
  have hH := (hd.le _ hh).trans_lt hx
  refine ⟨⟨H,hh,g,hg,hg',rfl⟩,odd,h.lo.trans hlo,?_,?_,?_⟩
  · have ub : 2^g*Y+H ≤ 2^(g+1)*Y := by
      have := (hd.le _ hh).trans (h.lo.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^g)))
      rw [pow_succ',mul_assoc]
      omega
    refine ub.trans_lt ((Nat.mul_lt_mul_of_pos_left h.hi (by positivity : 0 < 2^(g+1))).trans_le ?_)
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    simp only [capacity,bonus,Nat.succ_ne_zero,ite_false,Nat.succ_mul] at hg' ⊢
    split_ifs at hg' ⊢ <;> omega
  · right
    rcases h.safe with ⟨rfl,rfl⟩|hs
    · simp [bonus] at hg
      exact Protect.first hH (by omega)
    exact hs.next hH hy
  have hne : 2^g*Y+H ∉ E := fun q => hfresh (mem_image_of_mem _ q)
  refine ⟨insert (2^g*Y+H) E,by rw [card_insert_of_notMem hne,he],hsh.insert hlo odd hfresh,?_⟩
  rw [← add_assoc,union_insert]
  exact ha.block (odd_positive h.odd) (mem_union_left _ hh) _

theorem phases (h : Available s X D) (hd : Shelf D R X) (hr : 1 ≤ R)
    (hx : X < 2^V) (ho : Odd X) (hcap : k+p ≤ D.card*Q) :
    Many (k^p) 1 (Phase D s X V R Q p) := by
  induction p with
  | zero =>
    rw [pow_zero]
    exact Many.one ⟨ho,le_rfl,by simpa [capacity],.inl ⟨rfl,rfl⟩,∅,rfl,
      ⟨by simp,by simp,by simp⟩,by simpa⟩
  | succ p ih =>
    rw [pow_succ,show (1:ℕ) = 1*1 by decide]
    refine Many.branch (next:=fun Y Z => Advance D R Q V p Y Z ∧ Phase D s X V R Q (p+1) Z)
      (ih (by omega)) ?_ ?_ (fun _ _ _ a => a.2)
    · intro Y hy
      exact (hy.grow hd hr hx).weaken (by simp;omega) (by decide) (fun _ h => h)
    intro Y Z T hy hz ey ez
    obtain ⟨H,hh,g,hg,_,he⟩ := ey.1
    obtain ⟨I,hi,j,hj,_,he'⟩ := ez.1
    exact (hd.decode hz.odd hy.odd hh hi (by omega : R ≤ g) (by omega : R ≤ j)
      (he.symm.trans he')).1

end ChainLengths
