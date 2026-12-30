module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
abbrev Chain (G : Type*) := G →₀ ℝ
abbrev Dual (G : Type*) := Chain G →ₗ[ℝ] ℝ
variable {G H : Type*} [Group G] [Group H]

def atom (x : G) : Chain G := Finsupp.single x 1

def push (i : G →* H) : Chain G →ₗ[ℝ] Chain H := Finsupp.lmapDomain ℝ ℝ i

@[simp] theorem push_atom (i : G →* H) (x : G) : push i (atom x) = atom (i x) :=
  Finsupp.mapDomain_single

/-- Homogeneous quasimorphisms of defect at most d, as functionals on finite chains. -/
structure QM (d : ℝ) (q : Dual G) : Prop where
  power : ∀ (x : G) (n : ℤ), q (atom (x ^ n)) = n * q (atom x)
  conj : ∀ (g x : G), q (atom (g*x*g⁻¹)) = q (atom x)
  defect : ∀ (x y : G), |q (atom x) + q (atom y) - q (atom (x*y))| ≤ d

def Cost (d : ℝ) (x : Chain G) (b : ℝ) := ∀ f : Dual G, QM d f → |f x| ≤ b

/-- The extension property on real chains, with no change in defect. -/
def Preserves (i : G →* H) :=
  ∀ d : ℝ, 0 ≤ d → ∀ q : Dual G, QM d q → ∃ p : Dual H, QM d p ∧ p.comp (push i) = q

variable {d : ℝ} {q : Dual G}

omit [Group G] in
theorem dual_ext {p q : Dual G} (h : ∀ x : G, p (atom x) = q (atom x)) : p = q := by
  ext x
  exact h x

theorem push_comp {K : Type*} [Group K] (i : G →* H) (j : H →* K) :
    push (j.comp i) = (push j).comp (push i) := by
  ext x y
  simp [push,Finsupp.lmapDomain_apply]

theorem QM.zero (hd : 0 ≤ d) : QM d (0 : Dual G) := by
  constructor <;> intros <;> simp [hd]

theorem QM.neg (hq : QM d q) : QM d (-q) := by
  constructor
  · intro x n
    simp [hq.power]
  · intro g x
    simp [hq.conj]
  · intro x y
    have := abs_le.mp (hq.defect x y)
    simp only [LinearMap.neg_apply,abs_le]
    constructor <;> linarith

theorem QM.pull {p : Dual H} (hp : QM d p) (i : G →* H) : QM d (p.comp (push i)) := by
  constructor
  · intro x n
    simp [hp.power]
  · intro g x
    simp [hp.conj]
  · intro x y
    simpa using hp.defect (i x) (i y)

theorem QM.one (hq : QM d q) : q (atom 1) = 0 := by
  simpa using hq.power 1 0

theorem QM.accepts (h : ∀ x b, Cost d x b → |q x| ≤ b) : QM d q := by
  constructor
  · intro x n
    have e := h (atom (x ^ n) - (n:ℝ) • atom x) 0 (by
      intro f hf; simp [hf.power])
    simpa [sub_eq_zero] using abs_nonpos_iff.mp e
  · intro g x
    have e := h (atom (g*x*g⁻¹) - atom x) 0 (by
      intro f hf; simp [hf.conj])
    simpa [sub_eq_zero] using abs_nonpos_iff.mp e
  · intro x y
    simpa using h (atom x + atom y - atom (x*y)) d (by
      intro f hf; simpa using hf.defect x y)

variable {B K : Type*} [Group B] [Group K]

def Gluing (l : B →* G) (r : B →* H) (i : G →* K) (j : H →* K) :=
  ∀ d : ℝ, 0 ≤ d → ∀ (p : Dual G) (q : Dual H), QM d p → QM d q →
    p.comp (push l) = q.comp (push r) →
    ∃ u : Dual K, QM d u ∧ u.comp (push i) = p ∧ u.comp (push j) = q

end DiagonalAmalgam
