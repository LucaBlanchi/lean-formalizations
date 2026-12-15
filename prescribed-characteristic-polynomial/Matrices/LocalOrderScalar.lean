module

public import Matrices.LocalOrderPencil

@[expose] public section

namespace Matrices.LocalOrder

open Module LinearMap Finset

variable {K V ι : Type} [Field K] [IsAlgClosed K] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V]

theorem scalar_sum (M B : ι → End K V)
    (hm : ∀ i j x,M i (B j x) = B j (M i x))
    (hb : ∀ i j x,B i (B j x) = B j (B i x))
    (s : Finset ι) (D : End K V)
    (hd : ∀ i ∈ s,∀ x,D (B i x) = B i (D x))
    (h : Function.Bijective (D + ∑ i ∈ s,(M i).comp (B i))) :
    ∃ t : ι → K,Function.Bijective (D + ∑ i ∈ s,t i • M i) := by
  classical
  induction s using Finset.induction_on generalizing D with
  | empty => exact ⟨0,by simpa using h⟩
  | @insert i s hi ih =>
    let E := D + ∑ j ∈ s,(M j).comp (B j)
    have he (x) : E (B i x) = B i (E x) := by
      simp only [E,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.comp_apply,map_add,map_sum,
        hd i (mem_insert_self i s)]
      congr 1
      exact sum_congr rfl fun j _ => by rw [hb j i,hm]
    rw [sum_insert hi,add_comm ((M i).comp (B i)),← add_assoc] at h
    obtain ⟨z,hz⟩ := scalar_pencil E (M i) (B i) he (hm i i) h
    have hh := ih (D + z • M i) (fun j hj x => by
      simp only [LinearMap.add_apply,LinearMap.smul_apply,hd j (mem_insert_of_mem hj),
        hm i j,map_add,map_smul]) (by
        unfold E at hz
        rwa [add_right_comm] at hz)
    obtain ⟨t,ht⟩ := hh
    refine ⟨Function.update t i z,?_⟩
    rw [sum_insert hi,Function.update_self,← add_assoc,
      sum_congr (s₁ := s) (s₂ := s) (f := fun j => Function.update t i z j • M j)
        (g := fun j => t j • M j) rfl (fun j hj => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)])]
    exact ht

end Matrices.LocalOrder
