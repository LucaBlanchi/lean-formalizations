module

public import Proofs.NoisePairs
public import Proofs.NoiseBenchmark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

def second (f : Finset ι → ℝ) (S : Finset ι) (i l : ι) :=
  f (insert i (insert l S)) + f S - (f (insert i S) + f (insert l S))

omit [DecidableEq κ] in
theorem log_ratio (hf : Regular F k) (hk : k ≤ Fintype.card ι) (hs : S.card+2 ≤ k)
    {i l : ι} (hi : i ∈ univ \ S) (hl : l ∈ univ \ insert i S) :
    0 < ratio F S i l ∧ log (ratio F S i l) = second (volume F) S i l := by
  have hi' := (mem_sdiff.mp hi).2
  obtain ⟨hl',hu⟩ := not_or.mp (mt mem_insert.mpr (mem_sdiff.mp hl).2)
  have h1 := hf.minor hk (show S.card ≤ k by omega)
  have h2 := hf.minor hk (show (insert i S).card ≤ k by rw [card_insert_of_notMem hi'];omega)
  have h3 := hf.minor hk (show (insert l S).card ≤ k by rw [card_insert_of_notMem hu];omega)
  have h4 := hf.minor hk (show (insert i (insert l S)).card ≤ k by
    rw [card_insert_of_notMem (by simp [Ne.symm hl',hi']),card_insert_of_notMem hu];omega)
  unfold ratio second volume
  rw [log_div (by positivity) (by positivity),log_mul h4.ne' h1.ne',log_mul h2.ne' h3.ne']
  exact ⟨by positivity,rfl⟩

theorem local_log (hf : Regular F k) (hk : k ≤ Fintype.card κ) (hn : Fintype.card κ ≤ Fintype.card ι)
    (hs : S.card=j) (hj : j+2 ≤ k) :
    let M := (Fintype.card κ:ℝ)
    let N := (Fintype.card ι:ℝ)
    pairs S (second (volume F) S) ≤ (N-j)*(N-j-1)*(b M N j-b M N (j+1)) := by
  let M := (Fintype.card κ:ℝ)
  let N := (Fintype.card ι:ℝ)
  let z := rval M N j
  have h1 : M ≤ N := by unfold M N;exact_mod_cast hn
  have h2 : (j:ℝ)+1<M := by unfold M;exact_mod_cast (show j+1 < Fintype.card κ by omega)
  have hm : 0 < M := by unfold M;exact_mod_cast (show 0<Fintype.card κ by omega)
  have hz : 0<z := rval_pos h2 h1
  have ht (i l : ι) (hi : i∈univ \ S) (hl : l∈univ \ insert i S) :
      second (volume F) S i l ≤ (log z - 1) + ratio F S i l / z := by
    have hh := log_ratio hf (hk.trans hn) (by omega) hi hl
    have hu := log_le_sub_one_of_pos (div_pos hh.1 hz)
    rw [log_div hh.1.ne' hz.ne',hh.2] at hu
    linarith
  have hu : pairs S (second (volume F) S) ≤
      pairs S (fun _ _ => log z - 1) + pairs S (ratio F S)/z := by
    unfold pairs
    rw [Finset.sum_div,←sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [Finset.sum_div,←sum_add_distrib]
    exact sum_le_sum fun l hl => ht i l hi hl
  rw [pairs_const _ hs (by omega),show log z = _ from rval_log hm h2 h1] at hu
  have hv := pairs_ratio hf (hk.trans hn) (show S.card<k by omega) hk
  dsimp only at hv
  rw [hs,←rval_mul h2 h1] at hv
  have hh : pairs S (ratio F S)/z ≤ (N-j)*(N-j-1) := (div_le_iff₀ hz).mpr hv
  dsimp only [N,M] at hh ⊢
  linarith


end Noise

end ManovaMoments
