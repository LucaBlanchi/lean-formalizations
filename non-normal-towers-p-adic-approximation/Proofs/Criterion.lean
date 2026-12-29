module

public import Proofs.Escaping

/-! The converse also yields summability of the orbit sizes without a
virtual pro-p assumption if the tests hold. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Filter Topology

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  {p : ℕ} [Fact p.Prime] {H : ℕ → Subgroup E}

theorem criterion_proof (fg : DenseFG E) (ho : ∀ i, Open (H i)) :
    OrbitApprox p H ↔ TransitiveTest p H := by
  refine ⟨?_,test_suffices ho⟩
  intro a m
  by_contra fails
  obtain ⟨i,L,mi,ml,lo,bad,off⟩ := escaping fg a m fails
  have admiss : Admissible L := by
    refine ⟨lo,fun K ko => (Set.finite_Iic K.index).subset ?_⟩
    exact fun j hj => (ml.id_le j).trans (fixed_index_le ko hj)
  obtain ⟨x,sum,ht⟩ := a ℕ L admiss
  have ht' := ht.comp mi.tendsto_atTop
  have hs := sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  obtain ⟨j,h₁,h₂⟩ := ((residue_limit m ht').and (residue_limit m hs)).exists
  have eq : PadicInt.toZModPow m (∑' k, (points (H (i j)) (L k) : ℤ_[p])) =
      PadicInt.toZModPow m (∑ k ∈ Finset.range (j+1), ((L k).index : ℤ_[p])) :=
    h₁.trans h₂.symm
  have last : ∀ k ∉ Finset.range (j+1), (points (H (i j)) (L k) : ℤ_[p]) = 0 := by
    intro k hk
    have e : j < k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    have no : ¬(fixed (cosets (L k)) (H (i j))).Nonempty :=
      fun hb => (off _ _ e).1.not_ge (fixed_index_le (ho _) hb)
    rw [points,Set.not_nonempty_iff_eq_empty.mp no,Set.ncard_empty,Nat.cast_zero]
  rw [tsum_eq_sum last,map_sum,map_sum,Finset.sum_range_succ,Finset.sum_range_succ] at eq
  have prefix_eq : (∑ k ∈ Finset.range j, PadicInt.toZModPow (p:=p) m (points (H (i j)) (L k))) =
      ∑ k ∈ Finset.range j, PadicInt.toZModPow (p:=p) m ((L k).index) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
    exact (off _ _ (Finset.mem_range.mp hk)).2
  rw [prefix_eq,add_right_inj,map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff] at eq
  exact bad j eq

end NonNormalTower
