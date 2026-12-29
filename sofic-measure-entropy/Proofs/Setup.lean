module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Finset

abbrev F := ZMod 2
abbrev Bits (A : Type) := A → F
abbrev Form (A : Type) := Module.Dual F (Bits A)

variable {A X Y B W : Type}

def reads (I : Finset A) {T : Type} (f : Bits A → T) : Prop :=
  ∀ x x' : Bits A, (∀ i ∈ I, x i = x' i) → f x = f x'

def nonzero [Fintype A] (x : Bits A) : Finset A := univ.filter (fun i => x i ≠ 0)

/-- Dual distance at least d for the quotient of the two codes. -/
def dualDistance (D Z : Submodule F (Bits A)) (d : ℕ) : Prop :=
  ∀ (I : Finset A), I.card < d → ∀ u : Form A, reads I u →
    (∀ x ∈ D, u x = 0) → ∀ x ∈ Z, u x = 0

def pairing [Fintype A] : Bits A →ₗ[F] Form A :=
  { toFun := fun v =>
      { toFun := fun z => ∑ i, v i * z i
        map_add' := by intros; simp [mul_add,sum_add_distrib]
        map_smul' := by intros; simp [mul_left_comm,Finset.mul_sum] }
    map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_assoc,Finset.mul_sum] }

/-- In §2 X indexes the first code, W its checks, Y the second code,
and B the coefficients of the third. The form T is curried in order b,y,x. -/
structure System (X Y B W : Type) where
  H : Bits X →ₗ[F] Bits W
  Z : Submodule F (Bits Y)
  U : Submodule F (Bits Y)
  L : Submodule F (Bits B)
  V : Submodule F (Bits B)
  T : Bits B →ₗ[F] Bits Y →ₗ[F] Form X
  star : Bits B

variable [Fintype X] [Fintype W]

/-- At fixed x, the monomials meeting its support determine all
coordinates of y,b read by the contraction. -/
def Sparse (S : System X Y B W) (Δ : ℕ) : Prop :=
  ∀ x : Bits X, ∃ (I : Finset Y) (J : Finset B),
    I.card ≤ Δ * (nonzero x).card ∧ J.card ≤ Δ * (nonzero x).card ∧
    (∀ b, reads I (fun y => S.T b y x)) ∧ (∀ y, reads J (fun b => S.T b y x))

structure Bounds (S : System X Y B W) (C Δ d : ℕ) : Prop where
  second : S.U ≤ S.Z
  third : S.V ≤ S.L
  cocycle : S.star ∈ S.L
  fill : ∀ a ∈ LinearMap.range S.H, ∃ x, S.H x = a ∧
    (nonzero x).card ≤ C * (nonzero a).card
  distance₂ : dualDistance S.U S.Z d
  distance₃ : dualDistance S.V S.L d
  descend₂ : ∀ b ∈ S.L, ∀ y ∈ S.U, ∀ x, S.H x = 0 → S.T b y x = 0
  descend₃ : ∀ b ∈ S.V, ∀ y ∈ S.Z, ∀ x, S.H x = 0 → S.T b y x = 0
  sparse : Sparse S Δ

namespace System

variable (S : System X Y B W)

def check (b : Bits B) : S.Z × Bits W →ₗ[F] Form X :=
  (S.T b).comp (S.Z.subtype.comp (LinearMap.fst F _ _)) -
    (S.H.dualMap.comp pairing).comp (LinearMap.snd F _ _)

def solutions (b : Bits B) := LinearMap.ker (S.check b)

omit [Fintype X] in
lemma mem_solutions (b : Bits B) (a : S.Z × Bits W) :
    a ∈ S.solutions b ↔ S.T b a.1.val = S.H.dualMap (pairing a.2) := by
  rw [solutions,LinearMap.mem_ker,check,LinearMap.sub_apply,sub_eq_zero]
  rfl

end System

end SoficEntropy
