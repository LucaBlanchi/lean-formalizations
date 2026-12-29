module

public import Proofs.DenseFinal

/-! No chosen normal chain is needed for the approximation criterion.
For a profinite E, virtual pro-p means that some open subgroup has
p-group image in each finite continuous quotient. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Filter

variable {E : Type} [Group E] [TopologicalSpace E] {p : ℕ}

def Virtual (p : ℕ) (E : Type) [Group E] [TopologicalSpace E] :=
  (∀ g : E, g ≠ 1 → ∃ L : Subgroup E, Open L ∧ L.Normal ∧ g ∉ L) ∧
  ∃ P : Subgroup E, Open P ∧ ∀ L : Subgroup E, Open L → ∀ _ : L.Normal,
    IsPGroup p (P.map (QuotientGroup.mk' L))

variable [IsTopologicalGroup E] [CompactSpace E]

theorem virtual_basis_proof (ve : Virtual p E) (fg : DenseFG E) :
    ∃ N : ℕ → Subgroup E, VirtualBasis p N := by
  let S (i : ℕ) := {L : Subgroup E | Open L ∧ L.Normal ∧ L.index ≤ i}
  let T (i : ℕ) := sInf (S i)
  have dn : Descending T := by
    refine ⟨fun i j he => sInf_le_sInf (fun L h => ⟨h.1,h.2.1,h.2.2.trans he⟩),
      fun i => ?_,fun g h => ?_⟩
    · have fin : (S i).Finite := (finite_bounded fg i).subset (fun L h => ⟨h.1,h.2.2⟩)
      unfold Open T
      rw [Subgroup.coe_sInf]
      exact fin.isOpen_biInter fun L h => h.1
    · by_contra ng
      obtain ⟨L,lo,ln,nin⟩ := ve.1 g ng
      exact nin ((Subgroup.mem_sInf.mp (h L.index)) L ⟨lo,ln,le_rfl⟩)
  have norm (i : ℕ) : (T i).Normal := by
    refine ⟨fun g hg x => Subgroup.mem_sInf.mpr fun L h => ?_⟩
    exact h.2.1.conj_mem _ (Subgroup.mem_sInf.mp hg L h) _
  obtain ⟨P,op,pro⟩ := ve.2
  obtain ⟨d,hd⟩ := (dn.eventually_sub op).exists
  refine ⟨fun i => T (d+i),⟨?_,fun i => norm _,?_⟩⟩
  · exact ⟨fun i j e => dn.1 (Nat.add_le_add_left e d),fun _ => dn.2.1 _,
      fun g h => dn.2.2 g (fun i => dn.1 (Nat.le_add_left i d) (h i))⟩
  · intro j
    have := norm (d+j)
    exact (pro _ (dn.2.1 (d+j)) (norm _)).of_injective
      (Subgroup.inclusion (Subgroup.map_mono hd)) (Subgroup.inclusion_injective _)

variable [hp : Fact p.Prime]

theorem normal_test_proof (ve : Virtual p E) (fg : DenseFG E) (T : ℕ → Subgroup E)
    (d : Descending T) (n : ∀ i, (T i).Normal) : TransitiveTest p T := by
  obtain ⟨N,v⟩ := virtual_basis_proof ve fg
  intro m
  have small := (finite_bounded fg ((N 0).index * p^m)).eventually_all.mpr
    (fun L h => d.eventually_sub h.1)
  filter_upwards [small] with i hi
  intro L lo
  have := n i
  rw [normal_points]
  split_ifs with h
  · exact Nat.ModEq.refl _
  have large := lt_of_not_ge (fun h' => h (hi L ⟨lo,h'⟩))
  exact Nat.modEq_zero_iff_dvd.mpr (v.bound m L lo large) |>.symm

end NonNormalTower
