module

public import Proofs.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A linear-cost power difference using the same stored powers. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {m n r s : ℕ} {S T : Set ℕ}


theorem length_zero : length 0 = 0 := by
  have hh : ¬∃ r, Reaches 0 r := by
    rintro ⟨_,_,h,he⟩;have := h.pos le_rfl;omega
  rw [length,dite_eq_right hh]

def Bag (r : ℕ) (S : Set ℕ) :=
  ∃ a, Chain a r ∧ ∀ x ∈ S, x=0 ∨ ∃ i≤r, a i=x

theorem Bag.sub (h : Bag r S) (ht : T ⊆ S) : Bag r T := by
  obtain ⟨a,ha,he⟩ := h;exact ⟨a,ha,fun x hx => he x (ht hx)⟩

theorem Bag.get (h : Bag r S) (hm : m∈S) : length m ≤ r := by
  obtain ⟨a,ha,he⟩ := h
  rcases he _ hm with h|⟨i,hi,e⟩
  · rw [h,length_zero];omega
  exact (Reaches.le (n:=m) (r:=i) ⟨a,ha.take hi,e⟩).trans hi

theorem Bag.new (h : Bag r S) (hm : m∈S) (hn : n∈S) (x : ℕ)
    (hx : x=m+n ∨ x=m*n) : Bag (r+1) (insert x S) := by
  obtain ⟨a,ha,he⟩ := h
  have stable (hu : x=0 ∨ x∈S) : Bag (r+1) (insert x S) := by
    obtain ⟨b,hb,hba,_⟩ := ha.append le_rfl le_rfl (n:=a r + a r) (Or.inl rfl)
    refine ⟨b,hb,?_⟩
    intro y hy
    have hh : y=0 ∨ y∈S := by rcases hy with rfl|hy; exact hu;exact Or.inr hy
    rcases hh with h|h
    · exact Or.inl h
    rcases he _ h with hz|⟨i,hi,h'⟩
    · exact Or.inl hz
    exact Or.inr ⟨i,by omega,(hba i hi).trans h'⟩
  rcases he _ hm with h|⟨i,hi,h'⟩
  · apply stable;rw [h,zero_add,zero_mul] at hx;rcases hx with rfl|rfl;exact .inr hn;exact .inl rfl
  rcases he _ hn with h|⟨j,hj,h''⟩
  · apply stable;rw [h,add_zero,mul_zero] at hx;rcases hx with rfl|rfl;exact .inr hm;exact .inl rfl
  obtain ⟨b,hb,hba,hx'⟩ := ha.append hi hj (n:=x) (by rwa [h',h''])
  refine ⟨b,hb,?_⟩
  intro y hy
  rcases hy with rfl|hy
  · exact Or.inr ⟨_,le_rfl,hx'⟩
  rcases he _ hy with hz|⟨l,hl,e⟩
  · exact Or.inl hz
  exact Or.inr ⟨l,by omega,(hba l hl).trans e⟩

theorem Bag.grow (h : Bag r S) (h₀ : 0 ∈ S) (h₁ : 2*m ∈ S) (h₂ : m^2-m ∈ S)
    (u : ℕ) : ∃ T, S ⊆ T ∧ Bag (r+3*u) T ∧ m^(2^u)-m ∈ T := by
  induction u with
  | zero => exact ⟨S,Set.Subset.rfl,by simpa,by simpa⟩
  | succ u ih =>
    obtain ⟨T,ht,hT,he⟩ := ih
    let x := m^(2^u)-m
    have hu := hT.new he (ht h₁) (x+2*m) (Or.inl rfl)
    have hv := hu.new (show x ∈ insert (x+2*m) T from .inr he)
      (show x+2*m ∈ insert (x+2*m) T from .inl rfl) (x*(x+2*m)) (Or.inr rfl)
    have hw := hv.new (Set.mem_insert _ _) (m:=x*(x+2*m))
      (show m^2-m ∈ insert (x*(x+2*m)) (insert (x+2*m) T) from .inr (.inr (ht h₂)))
      (x*(x+2*m)+(m^2-m)) (Or.inl rfl)
    rw [Nat.mul_succ,←Nat.add_assoc]
    refine ⟨_,fun _ h => .inr (.inr (.inr (ht h))),hw,Or.inl ?_⟩
    rw [pow_succ 2,pow_mul]
    have hm : m ≤ m^(2^u) := Nat.le_self_pow (by positivity) _
    apply Nat.sub_eq_of_eq_add
    unfold x
    zify [hm,show m ≤ m^2 from Nat.le_self_pow (by decide) _];ring

theorem Bag.small (k : ℕ) : Bag k (Set.Iic (k+1)) := by
  refine ⟨fun i => i+1,⟨rfl,fun i _ => ⟨i,le_rfl,0,by omega,Or.inl rfl⟩⟩,?_⟩
  intro x hx;change x≤k+1 at hx
  by_cases h : x=0
  · exact Or.inl h
  exact Or.inr ⟨x-1,by omega,by dsimp;omega⟩

end AMC.Simulation
