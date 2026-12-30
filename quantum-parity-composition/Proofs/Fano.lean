module

public import Proofs.AllSigns
public import Mathlib.Data.Fin.VecNotation

/-! A seven-line addressing function. There are six selector bits and
k fresh bits, all of which contribute to the output parity. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

/-- Each source bit is a constant or one target variable, possibly complemented. -/
def projects {A B : Type} (f : Cube A → Bool) (g : Cube B → Bool) :=
  ∃ (p : A → Option B) (b : A → Bool),∀ x,
    f (fun i => Bool.xor (b i) ((p i).elim false x)) = g x

set_option maxHeartbeats 2000000
namespace Fano

abbrev Select (k : ℕ) := (Fin 3 × Bool) ⊕ Fin k
abbrev Bits (k : ℕ) := Select k ⊕ Fin 7

def line : Fin 7 → Fin 3 → Fin 7 :=
  ![![0,1,2],![0,3,4],![0,5,6],![1,3,5],![1,4,6],![2,3,6],![2,4,5]]

def select {k : ℕ} (x : Cube (Select k)) (i : Fin 3) :=
  Bool.xor (x (.inl (i,true))) (x (.inl (i,false)))

def block (k : ℕ) (s : Cube (Fin 3) → Fin 7) (x : Cube (Bits k)) :=
  Bool.xor (parity _ (x ∘ Sum.inl)) (parity _ (x ∘ Sum.inr ∘ line (s (select (x ∘ Sum.inl)))))

theorem exists_index : ∃ s : Cube (Fin 3) → Fin 7,Function.Surjective s := by
  let e := Fintype.equivFin (Cube (Fin 3))
  have h : Fintype.card (Cube (Fin 3)) = 8 := by simp [Cube]
  refine ⟨fun x => ⟨(e x).val % 7,by omega⟩,fun i => ?_⟩
  refine ⟨e.symm ⟨i.val,by omega⟩,?_⟩
  simp [Nat.mod_eq_of_lt i.isLt]

theorem through : ∀ i j : Fin 7,∃ l a b,line l a = i ∧ line l b = j := by
  decide +kernel

theorem avoids : ∀ i j : Fin 7,∃ l,∀ a,line l a ≠ i ∧ line l a ≠ j := by
  decide +kernel

def onLine (l i : Fin 7) := decide (∃ j,line l j = i)

theorem odd_inter : ∀ l m : Fin 7,
    Bool.xor (onLine l (line m 0)) (Bool.xor (onLine l (line m 1)) (onLine l (line m 2))) = true := by
  decide +kernel

end Fano
end ParityComposition
