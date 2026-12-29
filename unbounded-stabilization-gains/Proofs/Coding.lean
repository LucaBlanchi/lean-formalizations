module

public import Proofs.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Elementary coding bounds. All finite choices are internal to Lean. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {i j k l B N M : ℕ} {S T : Finset ℕ} {f g : ℕ → ℕ}

def joinCode (B x y : ℕ) := x + B*y

theorem join_lt (h : i < B) (h' : j < M) : joinCode B i j < B*M := by
  have hh := Nat.mul_le_mul_left B h'
  rw [Nat.mul_succ] at hh
  unfold joinCode
  omega

theorem split_code (hi : i < B) (hj : j < B) (he : joinCode B i k = joinCode B j l) :
    i = j ∧ k = l := by
  unfold joinCode at he
  have eq := congrArg (· % B) he
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj] at eq
  subst j
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he)⟩

noncomputable def indexOf {α : Type} (V : Finset α) (x : α) : ℕ :=
  if h : x ∈ V then (V.equivFin ⟨x,h⟩).val else 0

theorem index_lt {α : Type} {V : Finset α} {x : α} (hx : x ∈ V) :
    indexOf V x < V.card := by
  rw [indexOf,dite_eq_left hx]
  exact Fin.isLt _

theorem index_inj {α : Type} {V : Finset α} {x y : α} (hx : x ∈ V) (hy : y ∈ V)
    (he : indexOf V x = indexOf V y) : x = y := by
  rw [indexOf,indexOf,dite_eq_left hx,dite_eq_left hy] at he
  exact congrArg Subtype.val (V.equivFin.injective (Fin.ext he))

noncomputable def setCode (B : ℕ) (S : Finset ℕ) : ℕ := indexOf (range B).powerset S

theorem set_lt (hs : S ⊆ range B) : setCode B S < 2^B := by
  simpa only [setCode,card_powerset,card_range] using index_lt (mem_powerset.mpr hs)

theorem set_inj (hs : S ⊆ range B) (ht : T ⊆ range B) (he : setCode B S = setCode B T) :
    S = T := index_inj (mem_powerset.mpr hs) (mem_powerset.mpr ht) he

noncomputable def slots (S : Finset ℕ) (B : ℕ) (f : ℕ → ℕ) : ℕ :=
  if h : ∀ i ∈ S, f i < B then
    (Fintype.equivFin (↥S → Fin B) fun i => ⟨f i, h i i.property⟩).val
  else 0

theorem slots_lt (hf : ∀ i ∈ S, f i < B) : slots S B f < B^S.card := by
  rw [slots,dite_eq_left hf]
  have e : Fintype.card (↥S → Fin B) = B^S.card := by simp
  exact lt_of_lt_of_eq (Fin.isLt _) e

theorem slots_inj (hf : ∀ i ∈ S, f i < B) (hg : ∀ i ∈ S, g i < B)
    (he : slots S B f = slots S B g) : ∀ i ∈ S, f i = g i := by
  rw [slots,slots,dite_eq_left hf,dite_eq_left hg] at he
  have hh := (Fintype.equivFin (↥S → Fin B)).injective (Fin.ext he)
  exact fun i hi => congrArg Fin.val (congrFun hh ⟨i,hi⟩)

def orderedCode (B : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range B, 2^(f i+i)

def SortedTo (f : ℕ → ℕ) (B : ℕ) : Prop := ∀ i j, i ≤ j → j < B → f i ≤ f j

theorem ordered_lt (hs : SortedTo f B) (hb : ∀ i < B, f i ≤ N) :
    orderedCode B f < 2^(N+B) := by
  induction B generalizing N with
  | zero => simp [orderedCode]
  | succ B ih =>
    have h := ih (N:=f B) (fun i j a b => hs i j a (by omega)) (fun i hi =>
      hs i B hi.le (by omega))
    rw [orderedCode,sum_range_succ]
    have le := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show f B + B + 1 ≤ N+(B+1) by have := hb B (by omega);omega)
    rw [pow_succ 2 (f B+B)] at le
    unfold orderedCode at h
    omega

theorem ordered_inj (hf : SortedTo f B) (hg : SortedTo g B)
    (he : orderedCode B f = orderedCode B g) : ∀ i < B, f i = g i := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hfs : SortedTo f B := fun i j a b => hf i j a (by omega)
    have hgs : SortedTo g B := fun i j a b => hg i j a (by omega)
    have hf' := ordered_lt hfs (fun i hi => hf i B hi.le (by omega))
    have hg' := ordered_lt hgs (fun i hi => hg i B hi.le (by omega))
    change orderedCode _ _ = orderedCode _ _ at he
    unfold orderedCode at he
    rw [sum_range_succ,sum_range_succ] at he
    unfold orderedCode at hf' hg'
    have h : f B = g B := by
      rcases lt_trichotomy (f B) (g B) with l|l|l
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show f B+B+1 ≤ g B+B by omega)
        rw [pow_succ] at this
        omega
      · exact l
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show g B+B+1 ≤ f B+B by omega)
      rw [pow_succ] at this
      omega
    rw [h] at he
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · exact ih hfs hgs (Nat.add_right_cancel he) i l
    exact h

def tally (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, f j

theorem tally_mono (f : ℕ → ℕ) : Monotone (tally f) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [tally,tally,sum_range_succ]
  omega

def unary (B : ℕ) (f : ℕ → ℕ) : ℕ := orderedCode (B+1) (tally f)

theorem unary_lt (h : ∑ i ∈ range B, f i ≤ N) : unary B f < 2^(N+(B+1)) :=
  ordered_lt (fun _ _ h _ => tally_mono _ h)
    (fun _ h' => (tally_mono _ (Nat.le_of_lt_succ h')).trans h)

theorem unary_inj (he : unary B f = unary B g) : ∀ i < B, f i = g i := by
  have h := ordered_inj (fun _ _ h _ => tally_mono _ h) (fun _ _ h _ => tally_mono _ h) he
  intro i hi
  have h' := h _ (show i+1 < B+1 by omega)
  rw [tally,tally,sum_range_succ,sum_range_succ] at h'
  exact Nat.add_left_cancel ((congrArg (· + f i) (h i (by omega))).symm.trans h')

end ChainLengths
