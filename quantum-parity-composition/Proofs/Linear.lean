module

public import Proofs.Definitions
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Orthogonal projections on finite real coordinate spaces. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W I : Type} [Fintype W]

@[simp] theorem sign_true : sign true = -1 := rfl
@[simp] theorem sign_false : sign false = 1 := rfl
@[simp] theorem sign_mul (x : Bool) : sign x*sign x = 1 := by cases x <;>norm_num
@[simp] theorem sign_abs (x : Bool) : |sign x|=1 := by cases x <;>simp
theorem sign_xor (x y : Bool) : sign (Bool.xor x y) = sign x*sign y := by
  cases x <;> cases y <;> norm_num

def dot (W : Type) [Fintype W] : LinearMap.BilinForm ℝ (Vec W) :=
  LinearMap.mk₂ ℝ inner
    (by intro a b c;simp [inner,add_mul,sum_add_distrib])
    (by intro c a b;simp [inner,mul_assoc,mul_sum])
    (by intro a b c;simp [inner,mul_add,sum_add_distrib])
    (by intro c a b;simp [inner,mul_left_comm,mul_sum])

theorem symm (u v : Vec W) : inner u v = inner v u :=
  sum_congr rfl fun _ _ => mul_comm _ _

@[simp] theorem add_left (u v w : Vec W) : inner (u+v) w = inner u w + inner v w :=
  congrArg (· w) (map_add (dot W) u v)
@[simp] theorem add_right (u v w : Vec W) : inner u (v+w) = inner u v + inner u w :=
  map_add (dot W u) _ _
@[simp] theorem sub_left (u v w : Vec W) : inner (u-v) w = inner u w - inner v w :=
  congrArg (· w) (map_sub (dot W) u v)
@[simp] theorem sub_right (u v w : Vec W) : inner u (v-w) = inner u v - inner u w :=
  map_sub (dot W u) _ _
@[simp] theorem zero_left (u : Vec W) : inner 0 u = 0 := by simp [inner]
@[simp] theorem zero_right (u : Vec W) : inner u 0 = 0 := by simp [inner]
@[simp] theorem scale_left (c : ℝ) (u v : Vec W) : inner (c • u) v = c*inner u v :=
  congrArg (· v) (map_smul (dot W) c u)
@[simp] theorem scale_right (c : ℝ) (u v : Vec W) : inner u (c • v) = c*inner u v :=
  map_smul (dot W u) _ _

theorem sum_right (s : Finset I) (u : Vec W) (v : I → Vec W) :
    inner u (∑ i ∈ s, v i) = ∑ i ∈ s, inner u (v i) := map_sum (dot W u) _ _
theorem sum_left (s : Finset I) (u : I → Vec W) (v : Vec W) :
    inner (∑ i ∈ s, u i) v = ∑ i ∈ s, inner (u i) v := by
  rw [symm,sum_right]
  exact sum_congr rfl fun _ _ => symm _ _

theorem pos (u : Vec W) : 0 ≤ inner u u := sum_nonneg fun _ _ => mul_self_nonneg _

theorem definite {u : Vec W} (h : inner u u = 0) : u=0 := by
  ext i
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp h i (mem_univ i))

theorem ext_inner {u v : Vec W} (h : ∀ w, inner u w = inner v w) : u=v :=
  sub_eq_zero.mp (definite (by rw [sub_left,h,sub_self]))

def basis (i : W) : Vec W := fun j => if j=i then 1 else 0

@[simp] theorem basis_left (i : W) (u : Vec W) : inner (basis i) u = u i := by simp [inner,basis]
@[simp] theorem basis_right (i : W) (u : Vec W) : inner u (basis i) = u i := by rw [symm,basis_left]
@[simp] theorem basis_norm (i : W) : inner (basis i) (basis i) = 1 := by rw [basis_left];simp [basis]

theorem Gate.bijective (G : Gate W) : Function.Bijective G.act := by
  have inj : Function.Injective G.act := by
    intro x y he
    exact ext_inner fun v => by rw [← G.preserve,← G.preserve y v,he]
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

def Gate.reverse (G : Gate W) : Gate W where
  act := (LinearEquiv.ofBijective G.act G.bijective).symm.toLinearMap
  preserve x y := by
    let e := LinearEquiv.ofBijective G.act G.bijective
    change inner (e.symm x) (e.symm y) = _
    rw [← G.preserve]
    change inner (e (e.symm x)) (e (e.symm y)) = _
    simp

@[simp] theorem Gate.reversed (G : Gate W) (v : Vec W) : G.reverse.act (G.act v) = v :=
  (LinearEquiv.ofBijective G.act G.bijective).symm_apply_apply _
@[simp] theorem Gate.forward (G : Gate W) (v : Vec W) : G.act (G.reverse.act v) = v :=
  (LinearEquiv.ofBijective G.act G.bijective).apply_symm_apply _

theorem Gate.adjoint (G : Gate W) (u v : Vec W) :
    inner (G.act u) v = inner u (G.reverse.act v) := by
  rw [← G.preserve u (G.reverse.act v),G.forward]

theorem orthogonal (S : Submodule ℝ (Vec W)) : IsCompl S ((dot W).orthogonal S) := by
  have h : (dot W).IsRefl := by intro x y h;exact (symm y x).trans h
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint h).mpr
  exact Submodule.disjoint_def.mpr fun x hx hy => definite
    (LinearMap.BilinForm.mem_orthogonal_iff.mp hy x hx)

def proj (S : Submodule ℝ (Vec W)) := S.projection _ (orthogonal S)

theorem proj_mem (S : Submodule ℝ (Vec W)) (v : Vec W) : proj S v ∈ S :=
  (S.projectionOnto _ (orthogonal S) v).property

theorem proj_fixed {S : Submodule ℝ (Vec W)} {v : Vec W} (h : v ∈ S) : proj S v = v :=
  Submodule.projection_apply_of_mem_left (orthogonal S) h

theorem proj_test {S : Submodule ℝ (Vec W)} {u : Vec W} (h : u ∈ S) (v : Vec W) :
    inner u (proj S v) = inner u v := by
  have he : inner u (v-proj S v) = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.mp (Submodule.sub_projection_mem (orthogonal S) v) u h
  rw [sub_right] at he
  exact (sub_eq_zero.mp he).symm

theorem proj_adj (S : Submodule ℝ (Vec W)) (u v : Vec W) :
    inner (proj S u) v = inner u (proj S v) := by
  rw [← proj_test (proj_mem _ _) v,symm,proj_test (proj_mem _ _),symm]

theorem proj_nested {S T : Submodule ℝ (Vec W)} (h : S ≤ T) (v : Vec W) :
    proj S (proj T v) = proj S v := by
  apply ext_inner
  intro u
  rw [proj_adj,proj_adj S v,symm,proj_test (h (proj_mem _ _)),symm]

end ParityComposition
