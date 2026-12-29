module
public import Proofs.Hierarchy.Intertwine
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical WordTests
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra
variable {a b : K} {s r n : ℕ}

open Module

theorem phase_mean {L : Dual F K} (h : L ≠ 0) (w : Words s r)
    (u v : Fin r → K) (S : K ≃ₗ[F] K)
    (hs : ∀ i, S (u i) = v i ∧ S (a * u i) = b * v i) :
    avg (fun x : Fin s → Box a => phase L (lift r (FreeGroup.lift x) w) u) =
    avg (fun x : Fin s → Box b => phase L (lift r (FreeGroup.lift x) w) v) := by
  obtain ⟨T,ht⟩ := contragredient h S
  obtain ⟨R,h0,hr⟩ := refinement T
  apply avg_equiv (Equiv.piCongrRight fun _ => transport a b T R)
  intro x
  let y := transport a b T R ∘ x
  let f := lift r (FreeGroup.lift x) w
  let g := lift r (FreeGroup.lift y) w
  have he (i : Fin r) : Tracks L (v i) T R (f i) (g i) := by
    refine track_lift (a := a) (b := b) h0 hr ?_ x (w i)
    intro z
    have e := ht (a*u i) z
    rw [(hs i).2] at e
    rw [← (hs i).1, ht, (hs i).1, mul_left_comm (v i) b,← mul_assoc b,e]
    ring_nf
  change phase L f u = phase L g v
  have hc : (∀ i, (g i).x = 0 ∧ (g i).s = 0) ↔ ∀ i, (f i).x = 0 ∧ (f i).s = 0 := by
    apply forall_congr'
    intro i
    rw [(he i).1,(he i).2.1,map_eq_zero_iff T T.injective]
  unfold phase
  by_cases h : ∀ i, (f i).x = 0 ∧ (f i).s = 0
  · rw [ite_eq_left h,ite_eq_left (hc.mpr h)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [(he i).2.2,(h i).1,h0,add_zero,← (hs i).1,ht]
  rw [ite_eq_right h,ite_eq_right (mt hc.mp h)]

theorem undetected (ha : r < (minpoly F a).natDegree) (hb : r < (minpoly F b).natDegree)
    (w : Words s r) : prob (Box a) w = prob (Box b) w := by
  obtain ⟨L,hL⟩ := some_functional K
  have formula (c : K) : prob (Box c) w = avg (fun y : Fin r → K =>
      avg fun x : Fin s → Box c => phase L (lift r (FreeGroup.lift x) w) y) := by
    rw [← avg_comm]
    exact avg_congr fun _ => inversion hL _
  rw [formula,formula]
  obtain ⟨e,he⟩ := match_vectors (J := Fin r) a b (by simpa) (by simpa)
  apply avg_equiv e
  intro u
  obtain ⟨S,hs⟩ := he u
  exact phase_mean hL w u (e u) S hs

end TwoProfiles
