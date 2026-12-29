module

public import Proofs.Cut
public import Proofs.Pairing

@[expose] public section

open scoped Simplicial
open Finset Matrix

namespace JSJLocal

variable {X : SSet} {p r : ℕ} [Fact p.Prime] {I : Type*}

theorem delta_edge {R : Type*} [CommRing R] (u : X _⦋1⦌ → R) (x : X _⦋2⦌) :
    δ R u x = u (face 0 x) - u (face 1 x) + u (face 2 x) := by
  simp [δ, sum_range_succ, sub_eq_add_neg]

theorem three_dimensional {s : Finset I} {x : I → X _⦋3⦌} {c : I → ZMod p}
    (hc : Cycle s c x) (Y : Fin r → X _⦋2⦌ → ℤ) (z : Fin r → X _⦋1⦌ → ZMod p)
    (hy : ∀ i, ∃ a : X _⦋1⦌ → ℤ, ∀ b, δ ℤ a b = p * Y i b)
    (hz : ∀ j, Closed (ZMod p) (z j)) (hr : 0 < r)
    (hoff : ∀ i j, i ≠ j →
      ∑ u ∈ s, c u * ((Y i (front 2 (x u)) : ZMod p) * z j (back 1 (x u))) = 0)
    (hon : ∀ i,
      ∑ u ∈ s, c u * ((Y i (front 2 (x u)) : ZMod p) * z i (back 1 (x u))) ≠ 0) :
    p ^ r < 2 ^ s.card := by
  classical
  have hs : s.Nonempty := by
    by_contra hn
    have H := hon ⟨0, hr⟩
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at H
    exact H rfl
  let : Nonempty s := hs.to_subtype
  let e := fun i : s × Fin 3 => face i.2.val (front 2 (x i.1.val))
  let F := Set.range e
  let : Fintype F := (Set.finite_range e).fintype
  let edges := fun i j => (⟨e (i,j), Set.mem_range_self _⟩ : F)
  let Y' := fun i (t : s) => Y i (front 2 (x t.val))
  let test : (s → ℤ) →+ (Fin r → ZMod p) := {
    toFun := fun v j => ∑ i : s, c i.val * ((v i : ZMod p) * z j (back 1 (x i.val)))
    map_zero' := by ext; simp
    map_add' := by intros; funext; simp [add_mul, mul_add, sum_add_distrib]
  }
  have E (i j : Fin r) : test (Y' i) j =
      ∑ u ∈ s, c u * ((Y i (front 2 (x u)) : ZMod p) * z j (back 1 (x u))) := by
    change (∑ u : s, _) = _
    rw [univ_eq_attach]
    exact sum_attach s (fun u => c u * ((Y i (front 2 (x u)) : ZMod p) * z j (back 1 (x u))))
  rw [← Fintype.card_coe]
  refine triangle_bound edges Y' test ?_ ?_ (fun i j h => (E i j).trans (hoff i j h))
    (fun i => (E i i).symm ▸ hon i)
  · intro j
    obtain ⟨a, ha⟩ := hy j
    refine ⟨fun f => a f.val, ?_⟩
    funext i
    change (triangles edges *ᵥ (fun f => a f.val)) i = (p : ℤ) * Y' j i
    rw [triangles_eval, ← show δ ℤ a (front 2 (x i.val)) = p * Y' j i from ha _,
      delta_edge]
    rfl
  · rintro _ ⟨u, rfl⟩
    let a : X _⦋1⦌ → ZMod p := fun f => if h : f ∈ F then (u ⟨f,h⟩ : ZMod p) else 0
    have hu (i : s) (j : Fin 3) : a (face j.val (front 2 (x i.val))) = u (edges i j) := by
      have hh : face j.val (front 2 (x i.val)) ∈ F := Set.mem_range_self (f := e) (i,j)
      exact dite_eq_left hh
    funext j
    have H := vanish (a := a) hc (hz j)
    rw [← sum_attach] at H
    change (∑ i : s, c i.val * (((triangles edges *ᵥ u) i : ZMod p) * z j (back 1 (x i.val)))) = 0
    rw [univ_eq_attach]
    apply Eq.trans _ H
    apply sum_congr rfl
    intro i _
    rw [triangles_eval, Int.cast_add, Int.cast_sub, delta_edge,
      ← hu i 0, ← hu i 1, ← hu i 2]
    rfl

end JSJLocal
