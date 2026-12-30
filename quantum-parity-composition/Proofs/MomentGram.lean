module

public import Proofs.Fourier
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-! Gram factorization and positive quadratic forms. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Moment
open Finset
open scoped Classical

variable {X Y W : Type} [Fintype X] [Fintype W]

abbrev Kernel (X : Type) := X → X → ℝ
abbrev Form (X : Type) := Kernel X →ₗ[ℝ] ℝ
def ray (u : Vec X) : Kernel X := fun x y => u x * u y

def gram (u : X → Vec W) : Kernel X := fun x y => inner (u x) (u y)

def psd (H : Kernel X) := (∀ x y,H x y = H y x) ∧
  ∀ v : Vec X,0 ≤ ∑ x,∑ y,v x * H x y * v y

theorem gram_psd (u : X → Vec W) : psd (gram u) := by
  constructor
  · intro x y;exact sum_congr rfl fun _ _ => mul_comm _ _
  intro v
  have he : ∑ x,∑ y,v x * gram u x y * v y =
      ∑ i,(∑ x, v x*u x i)*(∑ x,v x*u x i) := by
    simp only [gram,inner,mul_sum,sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
  rw [he];exact sum_nonneg fun _ _ => mul_self_nonneg _

open scoped MatrixOrder in
theorem factor {H : Kernel X} (h : psd H) : ∃ u : X → Vec X, gram u = H := by
  let M := Matrix.of H
  have hp : M.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j;simp [M,h.1 j i]
    intro v
    simpa [dotProduct,Matrix.mulVec,M,mul_sum,mul_assoc] using h.2 v
  let N := CFC.sqrt M
  have he : N.conjTranspose * N = M := by
    rw [show N.conjTranspose = N from (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian]
    exact CFC.sqrt_mul_sqrt_self M hp.nonneg
  refine ⟨fun x i => N i x,?_⟩
  ext x y
  simpa [Matrix.mul_apply,gram,inner,M] using congrArg (fun K : Matrix X X ℝ => K x y) he

omit [Fintype X] in
theorem gram_sum (u : X → Vec W) : gram u = ∑ i, ray (fun x => u x i) := by
  ext x y;simp [gram,inner,ray,Finset.sum_apply]

omit [Fintype X] in
theorem gram_eval (P : Form X) (u : X → Vec W) :
    P (gram u) = ∑ i,P (ray (fun x => u x i)) := by rw [gram_sum,map_sum]

theorem psd.add {H K : Kernel X} (h : psd H) (k : psd K) : psd (H+K) := by
  refine ⟨fun x y => congrArg₂ (·+·) (h.1 x y) (k.1 x y),fun v => ?_⟩
  simpa [mul_add,add_mul,sum_add_distrib] using add_nonneg (h.2 v) (k.2 v)

theorem psd.scale {H : Kernel X} (h : psd H) {a : ℝ} (ha : 0 ≤ a) : psd (a • H) := by
  refine ⟨fun x y => congrArg (a*·) (h.1 x y),fun v => ?_⟩
  simpa [mul_sum,mul_left_comm _ a,mul_assoc] using mul_nonneg ha (h.2 v)

theorem psd_combo (u v : X → Vec X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ w : X → Vec X,gram w = a • gram u + b • gram v :=
  factor (((gram_psd u).scale ha).add ((gram_psd v).scale hb))

theorem inner_entry (v : Vec W) (i : W) : v i*v i ≤ inner v v :=
  single_le_sum (f:=fun j => v j * v j) (fun _ _ => mul_self_nonneg _) (mem_univ i)

omit [Fintype X] in
theorem gram_zero : gram (0 : X → Vec W) = 0 := by ext;simp [gram,inner]

end ParityComposition.Moment
