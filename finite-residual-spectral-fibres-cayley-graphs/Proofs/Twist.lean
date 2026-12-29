module
public import Proofs.Kernels
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset

open Area
variable {r s : Bits} {n N : ℕ}

theorem stokes {x y : Grid n} (hx : x.1 = y.1) (h : x.1 = 0 → x.2 = y.2) :
    shape x = shape y := by
  by_cases e : x.1 = 0
  · rw [Prod.ext hx (h e)]
  rw [shape_zero e,shape_zero (hx ▸ e : y.1 ≠ 0)]

theorem move_test (r s : Bits) (h : n < N) (w : P) :
    readZ s n (shear (exponent r s N) (test w)) = readZ r n (test w) := by
  let k := exponent r s N
  have he : (k : ZMod (period n)) = (u s (slot n):ZMod (period n))-u r (slot n) := by
    have hu (z : Bits) : (u z N:ZMod (period n)) = u z (slot n) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub,dvd_sub_comm]
      exact coherent z h
    simp [k,exponent,hu]
  rw [shearTest,response,response]
  have hx : bar n (shear (exponent r s N) w) =
      ((i w:ZMod (period n)),(j w:ZMod (period n))+i w*(k:ZMod (period n))) := by
    simp [bar,k,(transform (exponent r s N) w).1,(transform (exponent r s N) w).2]
  rw [hx,he]
  congr 1
  · refine stokes (by rfl) ?_
    simp only [pt,bar,Prod.fst_add,Prod.snd_add,Int.cast_mul]
    intro hi
    rw [eq_neg_of_add_eq_zero_right hi];ring
  refine stokes (by rfl) ?_
  simp only [pt,bar,Prod.fst_sub,Prod.snd_sub,Int.cast_mul]
  intro hi
  rw [←sub_eq_zero.mp hi];ring

theorem two_induct {C : P → Prop} (gen : ∀ z w, C (cj z (test w))) (e : C 1)
    (mul : ∀ x y, x ∈ D₂ → y ∈ D₂ → C x → C y → C (x*y))
    (inv : ∀ x, x ∈ D₂ → C x → C x⁻¹) {w : P} (hw : w ∈ D₂) : C w := by
  rw [gen_two] at hw mul inv
  induction hw using Subgroup.closure_induction with
  | one => exact e
  | mem _ h => obtain ⟨z,_,⟨u,rfl⟩,rfl⟩ := h;exact gen z u
  | mul x y hx hy a b => exact mul _ _ hx hy a b
  | inv x hx a => exact inv _ hx a

theorem two_map (f : P →* P) {w : P} (hw : w ∈ D₂) : f w ∈ D₂ :=
  map_derivedSeries_le_derivedSeries f 2 ⟨w,hw,rfl⟩

theorem move (r s : Bits) (h : n < N) {w : P} (hw : w ∈ D₂) :
    readZ s n (shear (exponent r s N) w) = readZ r n w := by
  let f := shear (exponent r s N)
  refine two_induct (C:=fun w => readZ s n (f w) = readZ r n w) ?_ ?_ ?_ ?_ hw
  · intro z w
    rw [show f (cj z (test w)) = cj (f z) (f (test w)) by simp [cj],
      read_cj s n (two_map f (test_mem w)),read_cj r n (test_mem w)]
    exact move_test _ _ h _
  · unfold readZ;rw [map_one,map_one,map_one]
  · intro x y hx _ a b
    rw [map_mul,read_mul s n (two_map f hx),read_mul r n hx,a,b]
  intro x hx a
  rw [map_inv,read_inv s n (two_map f hx),read_inv r n hx,a]

end FiniteResidual
