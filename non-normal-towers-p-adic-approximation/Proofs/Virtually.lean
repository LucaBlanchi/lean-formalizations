module

public import Proofs.AllFinite
public import Proofs.UniformCompact
public import Mathlib.GroupTheory.PGroup

/-! A normal neighbourhood basis beginning inside an open pro-p group.
No normal approximation theorem is needed. The basis itself passes the
transitive tests by a uniform bound on the prime-to-p part of indices. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Filter Topology

variable {E : Type} [Group E] [TopologicalSpace E] {p : ℕ} [hp : Fact p.Prime]
   {N H : ℕ → Subgroup E}

structure VirtualBasis (p : ℕ) (N : ℕ → Subgroup E) : Prop where
  tower : Descending N
  normal : ∀ i, (N i).Normal
  pro : ∀ i, letI := normal i
             IsPGroup p ((N 0).map (QuotientGroup.mk' (N i)))

variable [IsTopologicalGroup E] [CompactSpace E]

lemma VirtualBasis.image (v : VirtualBasis p N) (i : ℕ) [(N i).Normal]
    {K : Subgroup E} (k : K ≤ N 0) : ∃ t, Nat.card (K.map (QuotientGroup.mk' (N i))) = p^t := by
  have := (v.tower.2.1 i).index
  exact IsPGroup.iff_card.mp ((v.pro i).of_injective
    (Subgroup.inclusion (Subgroup.map_mono k)) (Subgroup.inclusion_injective _))

lemma VirtualBasis.index (v : VirtualBasis p N) (i : ℕ) :
    ∃ t, (N i).index = (N 0).index * p^t := by
  have := v.normal i
  obtain ⟨t,ht⟩ := v.image i le_rfl
  refine ⟨t,?_⟩
  let π := QuotientGroup.mk' (N i)
  have he : π.ker = N i := QuotientGroup.ker_mk' _
  have hs : π.range = ⊤ := MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
  have hh := ((N 0).map π).index_mul_card
  rw [Subgroup.index_map,he,sup_eq_left.mpr (v.tower.1 (Nat.zero_le i)),hs,
    Subgroup.index_top,mul_one,ht] at hh
  exact hh.symm

lemma VirtualBasis.bound (v : VirtualBasis p N) (m : ℕ) (L : Subgroup E) (lo : Open L)
    (large : (N 0).index * p^m < L.index) : p^m ∣ L.index := by
  obtain ⟨i,hi⟩ := (v.tower.eventually_sub lo).exists
  obtain ⟨t,ht⟩ := v.index i
  obtain ⟨a,b,ha,hb,h⟩ := Nat.dvd_mul.mp (ht ▸ Subgroup.index_dvd_of_le hi :
    L.index ∣ (N 0).index * p^t)
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp.out).mp hb
  rw [←h] at large ⊢
  have := (v.tower.2.1 0).index
  by_cases le : m ≤ j
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ le) _
  exact False.elim (large.not_ge (Nat.mul_le_mul
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (N 0).index_ne_zero_of_finite) ha)
    (Nat.pow_le_pow_right hp.out.pos (le_of_not_ge le))))

omit [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] in
lemma normal_points (K L : Subgroup E) [K.Normal] :
    points K L = if K ≤ L then L.index else 0 := by
  have iff (y : E ⧸ L) : y ∈ fixed (cosets L) K ↔ K ≤ L := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    constructor
    · intro hy g hg
      have hh := hy _ (Subgroup.Normal.conj_mem (inferInstance : K.Normal) g hg x)
      change (↑(x*g*x⁻¹*x) : E ⧸ L) = ↑x at hh
      rw [inv_mul_cancel_right,eq_comm,QuotientGroup.eq,inv_mul_cancel_left] at hh
      exact hh
    · intro hk g hg
      change (↑(g*x) : E ⧸ L) = ↑x
      rw [eq_comm,QuotientGroup.eq,←mul_assoc]
      exact hk (by simpa using
        (Subgroup.Normal.conj_mem (inferInstance : K.Normal) g hg x⁻¹))
  unfold points
  split_ifs with h
  · rw [show fixed (cosets L) K = Set.univ from Set.eq_univ_of_forall (fun y => (iff y).mpr h),
      Set.ncard_univ,Subgroup.index_eq_card]
  · have he : fixed (cosets L) K = ∅ := Set.not_nonempty_iff_eq_empty.mp
      (fun ⟨y,hy⟩ => h ((iff y).mp hy))
    rw [he,Set.ncard_empty]

lemma VirtualBasis.tests (v : VirtualBasis p N) (fg : DenseFG E) :
    TransitiveTest p N := by
  intro m
  have small := (finite_bounded fg ((N 0).index * p^m)).eventually_all.mpr
    (fun L h => v.tower.eventually_sub h.1)
  filter_upwards [small] with i hi
  intro L lo
  have := v.normal i
  rw [normal_points]
  split_ifs with h
  · exact Nat.ModEq.refl _
  have large := lt_of_not_ge (fun h' => h (hi L ⟨lo,h'⟩))
  exact Nat.modEq_zero_iff_dvd.mpr (v.bound m L lo large) |>.symm

end NonNormalTower
