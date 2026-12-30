module

public import Proofs.Cost.Profiles

/-! The skeleton records only the exceptional operations. Between two
such operations every square preserves the normalized logarithm. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Finset

def rank (a : ℕ → ℕ) (i : ℕ) := (exceptional a i).card

variable {a b : ℕ → ℕ} {r i j k M : ℕ}

lemma rank_zero (a : ℕ → ℕ) : rank a 0 = 0 := by simp [rank,exceptional]

lemma rank_step (a : ℕ → ℕ) (i : ℕ) :
    rank a (i+1) = if a (i+1) = a i ^ 2 then rank a i else rank a i+1 := by
  have n : i ∉ (range i).filter (fun j => a (j+1) ≠ a j ^ 2) := by simp
  unfold rank exceptional
  rw [range_add_one,filter_insert]
  split <;> simp_all

lemma rank_mono (a : ℕ → ℕ) : Monotone (rank a) :=
  monotone_nat_of_le_succ (fun i => by rw [rank_step];split <;> omega)

def atRank (a : ℕ → ℕ) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, k ≤ rank a t then Nat.find h else 0

lemma atRank_zero (a : ℕ → ℕ) : atRank a 0 = 0 := by
  unfold atRank
  split
  · exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (Nat.zero_le _))
  rfl

lemma atRank_le (h : k ≤ rank a i) : atRank a k ≤ i := by
  unfold atRank;rw [dite_eq_left (show ∃ t, k ≤ rank a t from ⟨i,h⟩)]
  exact Nat.find_min' _ h

lemma atRank_succ (h : k < rank a r) :
    ∃ i < r, atRank a (k+1) = i+1 ∧ a (i+1) ≠ a i ^ 2 ∧ rank a i = k := by
  have ex : ∃ t, k+1 ≤ rank a t := ⟨r,h⟩
  have p := Nat.find_spec ex
  have q := Nat.find_min' ex h
  have ne : 0 < Nat.find ex := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,rank_zero] at p
    omega
  have d := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
  refine ⟨Nat.find ex-1,by omega,?_,?_⟩
  · rw [atRank,dite_eq_left ex,Nat.sub_add_cancel ne]
  have z := rank_step a (Nat.find ex-1)
  rw [Nat.sub_add_cancel ne] at z ⊢
  split at z
  · omega
  exact ⟨by assumption,by omega⟩

lemma rank_atRank (h : k ≤ rank a i) : rank a (atRank a k) = k := by
  cases k with
  | zero => rw [atRank_zero,rank_zero]
  | succ k =>
    obtain ⟨j,_,e,n,r⟩ := atRank_succ h
    rw [e,rank_step,ite_eq_right n,r]

def trace (a b : ℕ → ℕ) (k : ℕ) := scale b (atRank a k)

lemma trace_eq (sqb : ∀ i < r, a (i+1) = a i ^ 2 → b (i+1) = b i ^ 2)
    (hi : i ≤ r) : trace a b (rank a i) = scale b i := by
  have p := atRank_le (le_refl (rank a i))
  have s (j : ℕ) (l : atRank a (rank a i) ≤ j) (u : j ≤ i) :
      trace a b (rank a i) = scale b j := by
    induction j, l using Nat.le_induction with
    | base => rfl
    | succ j l ih =>
      have lo := rank_mono a l
      rw [rank_atRank le_rfl] at lo
      have up := rank_mono a u
      rw [rank_step] at up
      have eq : a (j+1) = a j ^ 2 := by split at up <;> first | assumption | omega
      rw [ih (by omega),scale,scale,sqb j (by omega) eq,lg_pow,pow_succ,Nat.cast_ofNat]
      field_simp
  exact s i p le_rfl

structure Word where
  left : ℕ → ℕ
  right : ℕ → ℕ
  mul : ℕ → Bool

def Plays (a : ℕ → ℕ) (r : ℕ) (w : Word) : Prop :=
  ∀ i < r, w.left i ≤ i ∧ w.right i ≤ i ∧
    a (i+1) = if w.mul i then a (w.left i)*a (w.right i) else a (w.left i)+a (w.right i)

lemma plays (ha : Chain a r) : ∃ w, Plays a r w := by
  have step (i : ℕ) : ∃ j k : ℕ, ∃ m : Bool, i < r → j ≤ i ∧ k ≤ i ∧
      a (i+1) = if m then a j * a k else a j + a k := by
    by_cases h : i < r
    · obtain ⟨j,hj,k,hk,e⟩ := ha.2 i h
      rcases e with l|l
      · exact ⟨j,k,false,fun _ => ⟨hj,hk,l⟩⟩
      exact ⟨j,k,true,fun _ => ⟨hj,hk,l⟩⟩
    exact ⟨0,0,false,fun e => (h e).elim⟩
  choose p q m hp using step
  exact ⟨⟨p,q,m⟩,hp⟩

def pos (a : ℕ → ℕ) (k : ℕ) := atRank a (k+1)-1

lemma pos_spec (h : k < rank a r) :
    pos a k < r ∧ atRank a (k+1) = pos a k+1 ∧ a (pos a k+1) ≠ a (pos a k)^2 ∧
      rank a (pos a k) = k := by
  obtain ⟨i,hi,e,n,p⟩ := atRank_succ h
  rw [show pos a k = i by rw [pos,e,Nat.add_sub_cancel]]
  exact ⟨hi,e,n,p⟩

abbrev Shape (M : ℕ) :=
  Fin (M+1) × (Fin M → Bool × Fin (M+1) × Fin (M+1))

def shape (M : ℕ) (a : ℕ → ℕ) (r : ℕ) (w : Word) : Shape M :=
  (⟨min (rank a r) M,by omega⟩,fun k =>
    (w.mul (pos a k),⟨min (rank a (w.left (pos a k))) M,by omega⟩,
      ⟨min (rank a (w.right (pos a k))) M,by omega⟩))

def labels (M : ℕ) := range M ×ˢ range 3

def param (a : ℕ → ℕ) (w : Word) (j : ℕ × ℕ) : ℕ :=
  let i := pos a j.1
  if j.2 = 0 then i+1-w.left i else if j.2 = 1 then i+1-w.right i else i+1

lemma shape_eq {s : ℕ} {w v : Word}
    (pw : Plays a r w) (pv : Plays b s v)
    (h : rank a r ≤ M) (l : rank b s ≤ M) (eq : shape M a r w = shape M b s v) :
    rank a r = rank b s ∧ ∀ k < rank a r,
      w.mul (pos a k) = v.mul (pos b k) ∧
      rank a (w.left (pos a k)) = rank b (v.left (pos b k)) ∧
      rank a (w.right (pos a k)) = rank b (v.right (pos b k)) := by
  have e := congrArg (fun z => z.1.val) eq
  simp only [shape,min_eq_left h,min_eq_left l] at e
  refine ⟨e,fun k hk => ?_⟩
  have a₀ := (pos_spec hk).1
  have b₀ := (pos_spec (show k < rank b s by omega)).1
  have u := pw _ a₀
  have z := pv _ b₀
  have f := congrFun (congrArg Prod.snd eq) ⟨k,by omega⟩
  obtain ⟨m,g⟩ := Prod.mk.inj f
  obtain ⟨x,y⟩ := Prod.mk.inj g
  refine ⟨m,?_,?_⟩
  · simpa only [min_eq_left ((rank_mono a (u.1.trans a₀.le)).trans h),
      min_eq_left ((rank_mono b (z.1.trans b₀.le)).trans l)] using congrArg Fin.val x
  simpa only [min_eq_left ((rank_mono a (u.2.1.trans a₀.le)).trans h),
    min_eq_left ((rank_mono b (z.2.1.trans b₀.le)).trans l)] using congrArg Fin.val y

end AMC.Cost
