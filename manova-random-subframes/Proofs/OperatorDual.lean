module

public import Proofs.OperatorCone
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

structure Witness (f : ℝ → ℝ) (x : ι → ℝ) (l m : Matrix ι ι ℝ →ₗ[ℝ] ℝ) : Prop where
  atom : ∀ t : ℝ, 0 ≤ t → ∀ A : Matrix ι ι ℝ, PosSemidef A →
    0 ≤ l A + t*m A + f t*(∑ i, ∑ j, A i j)
  tight : l 1 + m (diagonal x) + (∑ i, f (x i)) ≤ 0

theorem witness (g : Space ι →ₗ[ℝ] ℝ)
    (hv : ∀ z : (vertical ι).domain, g z = vertical ι z)
    (hp : ∀ z ∈ cone x f, 0 ≤ g z) :
    ∃ l m, Witness f x l m := by
  let l := g.comp (LinearMap.inl ℝ _ _)
  let m := g.comp ((LinearMap.inr ℝ _ _).comp (LinearMap.inl ℝ _ _))
  have hg (A B : Matrix ι ι ℝ) (c : ℝ) : g (A,B,c) = l A + m B + c := by
    have hh : g (0,0,c) = c := hv ⟨(0,0,c),(vertical_mem _).mpr ⟨rfl,rfl⟩⟩
    change _ = g (A,0,0) + g (0,B,0) + c
    rw [←hh,←map_add,←map_add]; simp [hh]
  refine ⟨l,m,?_,?_⟩
  · intro t ht A hA
    have hh : (A,t • A,f t*total A) ∈ cone x f := by
      refine ⟨0,le_rfl,?_⟩
      simp only [zero_smul,add_zero,zero_mul,sym_self hA.1,sym_smul]
      exact Packet.atom f ht hA
    have he := hp _ hh
    rw [hg,map_smul,smul_eq_mul] at he
    exact he
  have hh : (-(1:Matrix ι ι ℝ),-diagonal x,-∑ i, f (x i)) ∈ cone x f := by
    refine ⟨1,zero_le_one,?_⟩
    have hs : (-diagonal x).IsHermitian := by simp [Matrix.IsHermitian]
    have ht : (-(1:Matrix ι ι ℝ)).IsHermitian := by simp [Matrix.IsHermitian]
    simp only [sym_self hs,sym_self ht,one_smul,one_mul,neg_add_cancel]
    exact Packet.zero
  have he := hp _ hh
  rw [hg,map_neg,map_neg] at he
  linarith

end Operator

end ManovaMoments
