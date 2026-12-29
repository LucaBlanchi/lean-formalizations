module

public import Proofs.Torsion

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {R : Type v} [CommRing R] {m n d : ℕ}

theorem measured_le (N : RingSeminorm R) (A : X.Subcomplex) (α : homology R A m)
    (c : Chains R X m) (h : (relations R A m).mkQ c = α.val) :
    measuredVolume N A α ≤ chainMass N A c := by
  refine csInf_le ⟨0, ?_⟩ ⟨c, mem_homology_cycle A c α h, h, rfl⟩
  rintro _ ⟨y, _, _, rfl⟩
  exact sum_nonneg fun _ _ => apply_nonneg _ _

/-- After summing all coincident faces and discarding the subcomplex, the
relative norm is still bounded by the termwise product estimate. -/
theorem cap_mass (N : RingSeminorm R) (A : X.Subcomplex) (c : Chains R X m)
    (a : cocycles R X d) (β : homology R A (m-d)) (h : cap A c d a = β.val) :
    measuredVolume N A β ≤ ∑ x ∈ relativeSupport A c, N (c x) * N (a.val (front d x)) := by
  classical
  let v := fun j : c.support => c j * a.val (front d j.val)
  let y := fun j : c.support => back (m-d) j.val
  let z := ∑ j : c.support, Finsupp.single (y j) (v j)
  have hz : (relations R A (m-d)).mkQ z = β.val := by
    refine Eq.trans ?_ h
    unfold z
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    change (relations R A (m-d)).mkQ (Finsupp.single (y j) (v j)) = v j • classOf R A (y j)
    rw [classOf, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine (measured_le N A β z hz).trans ?_
  let S := relativeSupport A z
  have hx (x : X _⦋m-d⦌) : N (z x) ≤ ∑ j : c.support, if y j = x then N (v j) else 0 := by
    unfold z
    rw [Finsupp.finsetSum_apply]
    refine (le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans ?_
    apply sum_le_sum
    intro j _
    rw [Finsupp.single_apply]
    split <;> simp
  refine (sum_le_sum (s := S) (fun x _ => hx x)).trans ?_
  rw [sum_comm]
  conv_rhs => rw [relativeSupport, sum_filter, ← sum_attach, attach_eq_univ]
  refine sum_le_sum fun j _ => ?_
  rw [sum_ite_eq]
  by_cases hj : y j ∈ S
  · have hh : j.val ∉ A.obj _ := fun ha => (mem_filter.mp hj).2
      (A.map (segment (m-d) m (m-(m-d))).op ha)
    rw [ite_eq_left hj, ite_eq_left hh]
    exact map_mul_le_mul N _ _
  · rw [ite_eq_right hj]
    split
    · exact mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
    · exact le_rfl

theorem torsion_mass (N : RingSeminorm R) (hN : N 1 = 1) (A : X.Subcomplex)
    (α : homology R A m) (h : 2 ≤ m) (a : cocycles ℤ X 2) (ha : Torsion a)
    (b : cocycles R X 2) (hb : ∀ x, b.val x = (a.val x : R))
    (β : homology R A (m-2)) (hf : cap A (representative A α) 2 b = β.val) :
    2 * measuredVolume N A β ≤ measuredVolume N A α := by
  refine le_csInf ⟨_, representative A α, (represents A α).1, (represents A α).2, rfl⟩ ?_
  rintro _ ⟨c, hc, hh, rfl⟩
  rw [← cap_congr A c _ (hh.trans (represents A α).2.symm) 2 h] at hf
  obtain ⟨a', hz, he⟩ := cast_binary a ha b hb
  have heq := LinearMap.mem_ker.mp (cap_kills_exacts A c hc 2 h hz)
  rw [map_sub, sub_eq_zero, hf] at heq
  obtain ⟨a'', ht, hv'⟩ := subtract_constant A c hc 2 (by decide) (by decide) h a' 1
  rw [two_mul]
  refine (add_le_add (cap_mass N A c a' β heq.symm)
    (cap_mass N A c a'' β (ht.trans heq.symm))).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [hv']
  rcases he (front 2 x) with h' | h' <;> simp [h', hN, map_neg_eq_map]

end
end CapVolume
