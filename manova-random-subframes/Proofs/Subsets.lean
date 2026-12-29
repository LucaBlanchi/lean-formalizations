module

public import Proofs.PairPay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def loss (f : Finset ι → ℝ) (S : Finset ι) (i : ι) := f S-f (S.erase i)

structure Controlled (w : ι → ℝ) (f : Finset ι → ℝ) : Prop where
  single (S : Finset ι) (i : ι) (hi : i∈S) : |loss f S i| ≤ w i
  pair (S : Finset ι) :
    (∑ j ∈ S, ∑ i ∈ S.erase j, |loss f (S.erase j) i - loss f S i|) ≤ 6 * ∑ i ∈ S, w i

theorem pair_controlled (B : Matrix κ ι ℂ) (f : Finset ι → ℝ) (d : Bits ι → ι → ℝ)
    (hd : ∀ S i, i ∈ S → loss f S i = d (bitsOf S) i)
    (hs : ∀ S i, i ∈ S → |d (bitsOf S) i| ≤ strength B i)
    (hp : ∀ S i j, i ∈ S → j ∈ S → i ≠ j →
      let b := bitsOf S
      |d (update b j false) i - d b i| * (hole B b j * hole B (update b j false) i)
        ≤ pairCost B b i j) :
    Controlled (strength B) f := by
  constructor
  · intro S i hi;rw [hd S i hi];exact hs _ _ hi
  intro S
  let c := pay B (bitsOf S)
  calc
    _ ≤ ∑ j ∈ S, ∑ i ∈ S.erase j, (c i j + c j i) := by
      refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
      obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
      rw [hd _ _ hi,hd _ _ hi',erase_bits]
      exact from_pair B _ _ _ (bits_mem hi') (bits_mem hj) hne (hp _ _ _ hi' hj hne)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      rw [pairs_swap S c]
      have h := sum_le_sum (s:=S) (fun i hi => pay_sum B S i hi)
      rw [←Finset.mul_sum] at h
      unfold c;linarith

def traceStat (B : Matrix κ ι ℂ) (S : Finset ι) := rt (1-W B (bitsOf S))
def logStat (B : Matrix κ ι ℂ) (S : Finset ι) := Real.log (ridge B (bitsOf S)).det.re

theorem trace_controlled (B : Matrix κ ι ℂ) : Controlled (strength B) (traceStat B) := by
  apply pair_controlled B _ (dropGain B)
  · intro S i hi
    rw [loss,traceStat,traceStat,erase_bits,rt_sub,rt_sub,←trace_drop B _ i (bits_mem hi)]
    ring
  · intro S i hi
    obtain ⟨ha,hb⟩ := drop_range B S i hi
    rw [abs_of_nonneg ha]
    exact hb.trans (strength_ge _ _)
  exact drop_bound B

theorem log_controlled (B : Matrix κ ι ℂ) : Controlled (strength B) (logStat B) := by
  apply pair_controlled B _ (fun b i => -Real.log (hole B b i))
  · intro S i hi
    rw [loss,logStat,logStat,erase_bits,log_drop B _ i (bits_mem hi)]
  · intro S i hi
    obtain ⟨ha,hb⟩ := log_hole_range B _ i (bits_mem hi)
    exact (abs_of_nonneg ha).le.trans hb
  intro S i j hi hj hne
  exact log_hole_bound B _ i j (bits_mem hi) (bits_mem hj) hne

end ManovaMoments
