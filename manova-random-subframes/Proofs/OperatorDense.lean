module

public import Proofs.OperatorShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}

omit [DecidableEq ι] in
theorem two_point (f : ℝ → ℝ) (ht : 0 < t) (h1 : PosSemidef B) (h2 : PosSemidef (t • A-B)) :
    ∃ c, Packet f A B c := by
  have h := (Packet.atom f ht.le (h1.smul (inv_nonneg.mpr ht.le))).add
    (Packet.atom f (le_refl 0) (h2.smul (inv_nonneg.mpr ht.le)))
  rw [zero_smul,add_zero,smul_inv_smul₀ ht.ne',←smul_add,add_sub_cancel,inv_smul_smul₀ ht.ne'] at h
  exact ⟨_,h⟩

theorem reach (hA : A.IsHermitian) (hB : B.IsHermitian) (hx : ∀ i, 0<x i) (f : ℝ → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ c, Packet f (A+r • 1) (B+r • diagonal x) c := by
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_all.mpr fun i => eventually_gt_atTop (x i))).exists
  have hh : (t • A-B).IsHermitian := by
    rw [IsHermitian,conjTranspose_sub,conjTranspose_smul,star_trivial,hA.eq,hB.eq]
  have hv := shift hh (x:=fun i => t-x i) (fun i => sub_pos.mpr (ht' i))
  obtain ⟨r,hr,h1,h2⟩ := ((eventually_ge_atTop (0:ℝ)).and ((shift hB hx).and hv)).exists
  refine ⟨r,hr,two_point f ht h1 ?_⟩
  have he : diagonal (fun i => t-x i) = t • 1 - diagonal x := by
    rw [←diagonal_one,←diagonal_smul,diagonal_sub];simp
  rw [he] at h2
  convert h2 using 1
  module

theorem dense (hx : ∀ i, 0 < x i) (f : ℝ → ℝ) (z : Space ι) :
    ∃ w : (vertical ι).domain, (w:Space ι)+z ∈ cone x f := by
  obtain ⟨r,hr,c,h⟩ := reach (sym_hermitian z.1) (sym_hermitian z.2.1) hx f
  refine ⟨⟨(0,0,c-z.2.2-r*(∑ i, f (x i))), (vertical_mem _).mpr ⟨rfl,rfl⟩⟩,r,hr,?_⟩
  simp only [Prod.fst_add,Prod.snd_add,zero_add]
  ring_nf
  exact h

end Operator

end ManovaMoments
