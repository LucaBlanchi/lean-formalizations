module

public import Proofs.NoiseLocal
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

omit [DecidableEq ι] in
theorem ave_add (f g : Finset ι → ℝ) :
    ave (fun S => f S+g S) j = ave f j + ave g j := by
  rw [ave,ave,ave,sum_add_distrib,add_div]

theorem sum_second (f : Finset ι → ℝ) (hs : S.card=j) (hj : j+1 ≤ Fintype.card ι) :
    let N := (Fintype.card ι:ℝ)-j
    pairs S (second f S) =
      move (move f) S + N*(N-1)*f S - 2*(N-1)*move f S := by
  let N := (Fintype.card ι:ℝ)-j
  have he : pairs S (fun i l => f (insert i (insert l S))) = move (move f) S := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    rw [insert_comm]
  have hh : pairs S (fun i _ => f (insert i S)) = (N-1)*move f S := by
    rw [move,Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,
      card_insert_of_notMem (mem_sdiff.mp hi).2,hs,Nat.cast_sub hj,Nat.cast_succ]
    unfold N;ring
  have hv := (pairs_swap S (fun i _ => f (insert i S))).symm.trans hh
  have ht := pairs_const (f S) hs hj
  unfold pairs at he hh hv ht ⊢
  simp only [second,sum_add_distrib,sum_sub_distrib]
  rw [he,hh,hv,ht]
  unfold N;ring

theorem mean_second (f : Finset ι → ℝ) (hj : j+2 ≤ Fintype.card ι) :
    let N := (Fintype.card ι:ℝ)-j
    ave (fun S => pairs S (second f S)) j =
      N*(N-1)*(ave f (j+2)+ave f j-2*ave f (j+1)) := by
  let N := (Fintype.card ι:ℝ)-j
  have hh : ave (fun S => pairs S (second f S)) j =
      ave (fun S => move (move f) S + N*(N-1)*f S - 2*(N-1)*move f S) j :=
    ave_congr fun _ hs => sum_second f hs (by omega)
  rw [hh,ave_sub,ave_add,ave_mul,ave_mul,ave_move _ (by omega),ave_move _ (by omega),
    ave_move _ (by omega),Nat.cast_succ]
  unfold N;ring

def L (F : Matrix κ ι ℂ) (j : ℕ) := ave (volume F) j - ave (volume F) (j+1)

theorem monotone (hf : Regular F k) (hk : k ≤ Fintype.card κ) (hn : Fintype.card κ ≤ Fintype.card ι)
    (hj : j+2 ≤ k) :
    L F j - b (Fintype.card κ) (Fintype.card ι) j ≤
      L F (j+1) - b (Fintype.card κ) (Fintype.card ι) (j+1:ℕ) := by
  have hh := ave_le (f:=fun S => pairs S (second (volume F) S))
    (g:=fun _ => _) fun S hs => local_log hf hk hn hs hj
  rw [ave_const (by omega),mean_second _ (by omega)] at hh
  have h1 : (j:ℝ)+1 < Fintype.card ι := by exact_mod_cast (show j+1<Fintype.card ι by omega)
  have he := le_of_mul_le_mul_left hh
    (mul_pos (by linarith : 0 < (Fintype.card ι:ℝ)-j) (by linarith))
  rw [Nat.cast_succ,L,L]
  linarith


end Noise

end ManovaMoments
