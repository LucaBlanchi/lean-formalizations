module

public import Proofs.OperatorPacket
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

abbrev Space (ι : Type) := Matrix ι ι ℝ × Matrix ι ι ℝ × ℝ

def sym (A : Matrix ι ι ℝ) := (2:ℝ)⁻¹ • (A+Aᴴ)

omit [Fintype ι] [DecidableEq ι] in
theorem sym_self (hA : A.IsHermitian) : sym A = A := by
  rw [sym,hA.eq,←two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

omit [Fintype ι] [DecidableEq ι] in
theorem sym_add (A B : Matrix ι ι ℝ) : sym (A+B) = sym A+sym B := by
  unfold sym;rw [conjTranspose_add];module

omit [Fintype ι] [DecidableEq ι] in
theorem sym_smul (t : ℝ) (A : Matrix ι ι ℝ) : sym (t • A) = t • sym A := by
  unfold sym;rw [conjTranspose_smul,star_trivial];module

def cone (x : ι → ℝ) (f : ℝ → ℝ) : PointedCone ℝ (Space ι) where
  carrier := {z | ∃ r : ℝ, 0 ≤ r ∧ Packet f
    (sym z.1 + r • 1) (sym z.2.1 + r • diagonal x) (z.2.2 + r*(∑ i, f (x i)))}
  zero_mem' := by
    refine ⟨0,le_rfl,?_⟩
    simpa [sym] using (Packet.zero (f:=f) (ι:=ι))
  smul_mem' := by
    rintro ⟨t,ht⟩ z ⟨r,hr,h⟩
    refine ⟨t*r,mul_nonneg ht hr,?_⟩
    change Packet f (sym (t • z.1)+(t*r) • 1) (sym (t • z.2.1)+(t*r) • diagonal x)
      (t*z.2.2+(t*r)*(∑ i, f (x i)))
    simpa only [smul_add,smul_smul,mul_add,mul_assoc,sym_smul] using h.smul ht
  add_mem' := by
    rintro z w ⟨r,hr,h⟩ ⟨t,ht,h'⟩
    refine ⟨r+t,add_nonneg hr ht,?_⟩
    simpa only [Prod.fst_add,Prod.snd_add,sym_add,add_smul,add_mul,add_add_add_comm] using h.add h'

def vertical (ι : Type) : Space ι →ₗ.[ℝ] ℝ :=
  (LinearMap.snd ℝ _ ℝ |>.comp (LinearMap.snd ℝ _ _)).toPMap
    (LinearMap.ker (LinearMap.prod (LinearMap.fst ℝ _ _)
      ((LinearMap.fst ℝ _ ℝ).comp (LinearMap.snd ℝ _ _))))

omit [Fintype ι] [DecidableEq ι] in
theorem vertical_mem (z : Space ι) : z ∈ (vertical ι).domain ↔ z.1=0 ∧ z.2.1=0 := by
  simp [vertical,LinearMap.mem_ker]

end Operator

end ManovaMoments
