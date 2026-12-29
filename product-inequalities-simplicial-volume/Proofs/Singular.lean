module

public import Proofs.Faces
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

open Equiv Finset Convexity
namespace ProductVolume
noncomputable section

namespace Chain

variable {A B : Type*}

def bind (f : A → Chain B) : Chain A →ₗ[ℝ] Chain B :=
  Finsupp.linearCombination ℝ f

@[simp] theorem bind_basis (f : A → Chain B) (a : A) : bind f (basis a) = f a := by
  change Finsupp.linearCombination ℝ f (Finsupp.single a 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

theorem lin_ext {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : Chain A →ₗ[ℝ] E}
    (h : ∀ a, f (basis a) = g (basis a)) : f = g := by
  apply Finsupp.lhom_ext
  intro a c
  have he : Finsupp.single a c = (c • basis a : Chain A) := by
    change Finsupp.single a c = c • Finsupp.single a (1:ℝ)
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [he]
  change f (c • basis a) = g (c • basis a)
  rw [map_smul,map_smul,h]

theorem linear_induction {A : Type*} (P : Chain A → Prop) (hz : P 0)
    (hs : ∀ x y, P x → P y → P (x + y))
    (hm : ∀ (c : ℝ) x, P x → P (c • x))
    (hb : ∀ a : A, P (basis a)) (x : Chain A) : P x := by
  classical
  have he : x = ∑ a ∈ Finsupp.support x, Finsupp.toFun x a • basis a := by
    change (x : A →₀ ℝ) = ∑ a ∈ Finsupp.support x, Finsupp.toFun x a • Finsupp.single a (1:ℝ)
    simp only [Finsupp.smul_single, smul_eq_mul,mul_one]
    exact (Finsupp.sum_single x).symm
  conv => arg 1; rw [he]
  generalize Finsupp.support x = S
  induction S using Finset.induction_on with
  | empty => simpa using hz
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact hs _ _ (hm _ _ (hb _)) ih

end Chain

namespace Singular

universe u v
/-- Simplices with pullback by all maps of vertices. The index counts vertices,
so a simplex in degree d has d+1 vertices. -/
structure Family where
  obj : ℕ → Type u
  res : ∀ {m n}, obj n → (Fin m → Fin n) → obj m
  identity : ∀ {n} (x : obj n), res x id = x
  compose : ∀ {k m n} (x : obj n) (f : Fin m → Fin n) (g : Fin k → Fin m),
    res (res x f) g = res x (f ∘ g)

abbrev standard (V : Type u) : Family where
  obj n := Fin n → V
  res x f := x ∘ f
  identity _ := rfl
  compose _ _ _ := rfl

/-- All continuous singular simplices of a topological space. -/
abbrev singular (X : Type u) [TopologicalSpace X] : Family where
  obj n := C(StdSimplex ℝ (Fin n), X)
  res x f := ⟨fun y => x (y.map f), x.continuous.comp (StdSimplex.continuous_map ℝ f)⟩
  identity x := by ext y; simp
  compose x f g := by ext y; simp [StdSimplex.map_comp]

abbrev C (K : Family) (n : ℕ) := Chain (K.obj n)
abbrev Co (K : Family) (n : ℕ) := C K n →ₗ[ℝ] ℝ

open Chain
variable {K : Family.{u}} {m n : ℕ}

/-- Signed deletion boundary, including the augmentation in arity one. -/
def bd (K : Family) (n : ℕ) : C K (n+1) →ₗ[ℝ] C K n :=
  bind (fun x => ∑ i : Fin (n+1), (-1:ℝ)^i.val • basis (K.res x i.succAbove))

@[simp] theorem bd_basis (x : K.obj (n+1)) :
    bd K n (basis x) = ∑ i : Fin (n+1), (-1:ℝ)^i.val • basis (K.res x i.succAbove) :=
  bind_basis _ _

theorem bd_bd (x : C K (n+2)) : bd K n (bd K (n+1) x) = 0 := by
  have h : (bd K n).comp (bd K (n+1)) = 0 := by
    apply lin_ext
    intro y
    rw [LinearMap.comp_apply,bd_basis,map_sum]
    simp only [map_smul,bd_basis,Finset.smul_sum,LinearMap.zero_apply,K.compose]
    exact cancel_faces (n := n) (fun a => basis (K.res y a))
  exact DFunLike.congr_fun h x

/-- The quotient seminorm on cycles, written on representatives. -/
def volume (K : Family) (n : ℕ) (x : C K n) : ℝ :=
  ‖(LinearMap.range (bd K n)).mkQ x‖

def Closed (h : Co K n) : Prop := ∀ x, h (bd K n x) = 0

def BoundedBy (h : Co K n) (c : ℝ) : Prop := ∀ x, |h (basis x)| ≤ c

theorem norming (x : C K n) : ∃ h : Co K n,
    Closed h ∧ BoundedBy h 1 ∧ h x = volume K n x := by
  let W := LinearMap.range (bd K n)
  obtain ⟨d,h,e⟩ := exists_dual_vector'' ℝ (W.mkQ x)
  refine ⟨d.toLinearMap.comp W.mkQ, ?_, ?_, e⟩
  · intro y
    change d (W.mkQ (bd K n y)) = 0
    rw [show W.mkQ (bd K n y) = 0 from (Submodule.Quotient.mk_eq_zero W).mpr ⟨_,rfl⟩, map_zero]
  · intro y
    change |d (W.mkQ (basis y))| ≤ 1
    rw [← Real.norm_eq_abs]
    refine (d.le_opNorm _).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_)
    rw [one_mul]
    exact (Submodule.Quotient.norm_mk_le W (basis y)).trans_eq (norm_basis y)

end Singular
end
end ProductVolume
