module

public import Proofs.OperatorEnvelope
public import Proofs.OperatorExpand
public import Proofs.OperatorRiesz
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

theorem shifted (h : Supports f x A B) (i : ι) {η : ℝ} (hη : 0 < η) :
    PosDef (regular i A η) ∧ PosDef (regular i B η) := by
  have hh : PosDef (η • (1:Matrix ι ι ℝ)) := PosDef.one.smul hη
  exact ⟨hh.posSemidef_add (h.restrict i).1,hh.posSemidef_add (h.restrict i).2⟩

theorem Midpoint.grid (hf : Midpoint f) (i : ι) (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) :
    ∃ g : ℝ → ℝ, Simple g ∧ (∀ t, 0 ≤ t → g t ≤ f t) ∧ ∀ j, f (x j)-η*(1+x j) ≤ g (x j) := by
  obtain ⟨A,B,h⟩ := hf.support hx
  obtain ⟨hA,hB⟩ := shifted h i hη
  obtain ⟨P,Q,a,b,hpq,_,ha,hb,hd,he⟩ := simultaneous hA hB
  obtain ⟨g,hg,hg'⟩ := envelope (A i i) (B i i) a b (direction i A P) (direction i B P) ha hb
  have hh (t) (v) : objective (A i i) (B i i) a b (direction i A P) (direction i B P) t v =
      form A (position i (P *ᵥ v)) + t*form B (position i (P *ᵥ v)) +
      η*(1+t)*form 1 (P *ᵥ v) := by
    rw [objective,←expand i h.left hd,←expand i h.right he];ring
  refine ⟨g,hg,?_,?_⟩
  · intro t ht
    obtain ⟨v,hv⟩ := (hg' t ht).2
    rw [hh] at hv
    have hu := h.bound t ht (position i (P *ᵥ v))
    rw [position_sum,one_pow,mul_one] at hu
    have hn : 0 ≤ form 1 (P *ᵥ v) := by
      rw [form,one_mulVec,dotProduct]
      exact sum_nonneg fun _ _ => mul_self_nonneg _
    linarith only [hv,hu,mul_nonneg (by positivity : 0 ≤ η*(1+t)) hn]
  intro j
  have hv := (hg' (x j) (hx j).le).1 (Q *ᵥ coord j)
  rw [hh,mulVec_mulVec,hpq,one_mulVec,position_coord,form_coord,form_coord,form_coord,
    Matrix.one_apply_eq] at hv
  linarith only [hv,h.exact_at j]

end Operator

end ManovaMoments
