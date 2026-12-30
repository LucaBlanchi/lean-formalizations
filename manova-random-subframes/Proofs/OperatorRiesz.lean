module

public import Proofs.OperatorSupport
public import Proofs.OperatorDense
public import Proofs.OperatorJensen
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

theorem Midpoint.support (hf : Midpoint f) (hx : ∀ i, 0 < x i) :
    ∃ A B, Supports f x A B := by
  have hn : ∀ z : (vertical ι).domain, (z:Space ι) ∈ cone x f → 0 ≤ vertical ι z := by
    rintro ⟨⟨A,B,c⟩,hz⟩ ⟨r,hr,h⟩
    obtain ⟨ha,hb⟩ := (vertical_mem _).mp hz
    change A=0 at ha
    change B=0 at hb
    change 0 ≤ c
    subst A B
    apply hf.rescale hr (x:=x)
    simpa [sym] using h
  obtain ⟨g,hg,hp⟩ := riesz_extension (cone x f) (vertical ι) hn (dense hx f)
  obtain ⟨l,m,h⟩ := witness g hg hp
  exact ⟨_,_,h.support hx⟩

end Operator

end ManovaMoments
