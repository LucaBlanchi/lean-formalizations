module

public import Proofs.TreeSum

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Finset
open scoped Classical
noncomputable section

variable {E : Type} [Group E] {n : ℕ} {f : C E n}

section
variable {ι : Type}

def move (a : Multiple ι E) : Equiv.Perm (Vertex ι E) :=
  Equiv.sigmaCongrRight (fun _ => MulAction.toPerm a)

theorem move_vertex (a : Multiple ι E) (v : Vertex ι E) :
    move a v = vertex v.1 (a * repr v) := by
  conv => lhs;rw [← vertex_repr v]
  rfl

end

theorem inv_tree (hi : invariant f) : invariant (treeSum f) := by
  intro g t
  unfold treeSum
  symm
  apply finsum_eq_of_bijective (move g) (move g).bijective
  intro v
  rw [move_vertex]
  obtain ⟨a,ha⟩ := vertex_view v.1 (g * repr v)
  have he : view (vertex v.1 (g*repr v)) ∘ (fun k => g*t k) =
      fun k => a * (view v ∘ t) k := by
    funext k
    rw [Function.comp_apply,ha,mul_inv_rev,mul_assoc,inv_mul_cancel_left];rfl
  rw [he,hi]
  rfl

theorem edge_constant {v : Vertex Bool E} {i : Bool} (hne : v ≠ vertex i 1) (x : E) :
    view v (inc i x) = view v 1 := by
  obtain ⟨w,hw,he⟩ := strip_word (repr v) i
  have hn : w.prod ≠ 1 ∨ v.1 ≠ i := by
    by_cases h : v.1 ≠ i
    · exact .inr h
    push Not at h
    left
    intro hh
    rw [hh,mul_one] at he
    have e : (↑(repr v) : Double E ⧸ (inc i).range) = ↑(1:Double E) := by
      rw [eq_comm,QuotientGroup.eq,inv_one,one_mul]
      exact ⟨_,he.symm⟩
    exact hne ((vertex_repr v).symm.trans (by rw [h];exact congrArg (Sigma.mk i) e))
  unfold view
  rw [mul_one]
  conv => rhs; rw [he,point_back w i _ hw _ hn]
  conv => lhs; rw [he,mul_inv_rev,← map_inv,mul_assoc,← map_mul]
  have e := point_back w i _ hw (((proj i (repr v))⁻¹ * x)⁻¹) hn
  rw [mul_inv_rev,← map_inv,inv_inv] at e
  exact e

theorem tree_linear (hn : 3 ≤ n) {g : C E n} (ha : alt f) (hb : alt g)
    (r : ℝ) : treeSum (r • f + g) = r • treeSum f + treeSum g := by
  funext t
  have h (u : C E n) (hu : alt u) :
      Function.HasFiniteSupport (fun v => orientation v.1 * u (view v ∘ t)) :=
    (finite_views hn t).subset fun _ hv => hu.no_repeat _ (right_ne_zero_of_mul hv)
  have h' : Function.HasFiniteSupport
      (fun v => r * (orientation v.1 * f (view v ∘ t))) :=
    (finite_views hn t).subset fun _ hv => ha.no_repeat _ (right_ne_zero_of_mul (right_ne_zero_of_mul hv))
  simp only [treeSum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_finsum]
  rw [← finsum_add_distrib h' (h g hb)]
  exact finsum_congr fun _ => by ring

end
end ZeroSeminorm.Diagonal
