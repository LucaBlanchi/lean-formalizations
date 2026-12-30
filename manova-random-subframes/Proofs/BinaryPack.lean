module

public import Proofs.BinaryDouble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Binary
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n d r k : ℕ}

structure Pack (n : ℕ) (c : Fin k → Word) : Prop where
  sign : ∀ j, j<n → ∃ i, Sign (c i j) ∧ ∀ l, l≠i → c l j=0
  identity : ∀ (I : Type) [Fintype I] [DecidableEq I] (T : Mat I), T*Tᴴ=1 →
    ∑ i, wave T n (c i) * (wave T n (c i))ᴴ = (n:ℂ) • (1:Mat I)

def Packed (n k : ℕ) := ∃ c : Fin k → Word, Pack n c

theorem packed_zero (k : ℕ) : Packed 0 k := by
  refine ⟨0,fun j hj => by omega,?_⟩
  intro I _ _ T _
  simp [wave]

def prepend (m : ℕ) (a b : Word) (c : Fin k → Word) : Fin (k+2) → Word :=
  Fin.cons (α:=fun _ => Word) (splice m a 0)
    (Fin.cons (α:=fun _ => Word) (splice m b 0) (fun i => splice m 0 (c i)))

theorem Packed.add (h : Packed n k) (hm : Golay m) : Packed (m+n) (k+2) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨a,b,hd,he⟩ := hm
  let v := prepend m a b c
  have h0 : v 0 = splice m a 0 := by simp [v,prepend]
  have h1 : v 1 = splice m b 0 := by simp [v,prepend]
  have h2 (i : Fin k) : v i.succ.succ = splice m 0 (c i) := by simp [v,prepend]
  refine ⟨v,?_,?_⟩
  · intro j hj
    by_cases h : j<m
    · rcases hd j h with ⟨ha,hb⟩|⟨ha,hb⟩
      · refine ⟨0,by simpa [h0,splice,h],?_⟩
        intro l hl
        cases l using Fin.cases with
        | zero => contradiction
        | succ l =>
          cases l using Fin.cases <;> simp [h1,h2,splice,h,hb]
      refine ⟨Fin.succ 0,by simpa [h1,splice,h],?_⟩
      intro l hl
      cases l using Fin.cases with
      | zero => simp [h0,splice,h,ha]
      | succ l =>
        cases l using Fin.cases with
        | zero => contradiction
        | succ l => simp [h2,splice,h]
    obtain ⟨i,hi,hu⟩ := hc.sign (j-m) (by omega)
    refine ⟨i.succ.succ,by simpa [h2,splice,h],?_⟩
    intro l hl
    cases l using Fin.cases with
    | zero => simp [h0,splice,h]
    | succ l =>
      cases l using Fin.cases with
      | zero => simp [h1,splice,h]
      | succ l =>
        have hh : l ≠ i := fun e => hl (by rw [e])
        simpa [h2,splice,h] using hu l hh
  intro I _ _ T ht
  simp only [Fin.sum_univ_succ,Fin.succ_zero_eq_one,h0,h1,h2,wave_splice,wave_zero,Matrix.zero_mul,
    add_zero,zero_add,shift T ht]
  rw [←add_assoc,he I T ht,hc.identity I T ht,Nat.cast_add,add_smul]

end Binary

end ManovaMoments
