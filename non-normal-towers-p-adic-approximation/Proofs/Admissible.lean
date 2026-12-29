module

public import Proofs.SmallOpen
public import Proofs.UniformLimit

/-! A discrete action is presented as a disjoint union of its transitive
actions. Repeated stabilizers are permitted. All sums use the unordered
summation filter, even when the index type is countable. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Filter Topology

variable {E I : Type} [Group E] [TopologicalSpace E] {p : ℕ} [hp : Fact p.Prime]

def points (H L : Subgroup E) := (fixed (cosets L) H).ncard

def Admissible (L : I → Subgroup E) :=
  (∀ i, Open (L i)) ∧ ∀ H, Open H → {i | (fixed (cosets (L i)) H).Nonempty}.Finite

def TransitiveTest (p : ℕ) (H : ℕ → Subgroup E) :=
  ∀ m : ℕ, ∀ᶠ n in atTop, ∀ L, Open L → points (H n) L ≡ L.index [MOD p^m]

def OrbitApprox (p : ℕ) [Fact p.Prime] (H : ℕ → Subgroup E) :=
  ∀ (I : Type) (L : I → Subgroup E), Admissible L → ∃ x : ℤ_[p],
    HasSum (fun i => ((L i).index : ℤ_[p])) x ∧
    Tendsto (fun n => ∑' i, (points (H n) (L i) : ℤ_[p])) atTop (𝓝 x)

lemma residue_limit {α : Type*} {l : Filter α} {f : α → ℤ_[p]} {x : ℤ_[p]} (m : ℕ)
    (ht : Tendsto f l (𝓝 x)) :
    ∀ᶠ i in l, PadicInt.toZModPow m (f i) = PadicInt.toZModPow m x := by
  have pos : 0 < (p:ℝ)^(-(m:ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
  exact (Metric.tendsto_nhds.mp ht _ pos).mono fun i hi => (precision_iff m _ _).mpr hi.le

lemma Admissible.support_sum {L : I → Subgroup E} (a : Admissible L)
    {H : Subgroup E} (ho : Open H) :
    ∀ᶠ s : Finset I in atTop, (∑' i, (points H (L i) : ℤ_[p])) = ∑ i ∈ s, (points H (L i) : ℤ_[p]) := by
  have hs := a.2 H ho
  filter_upwards [eventually_ge_atTop hs.toFinset] with s h
  apply tsum_eq_sum
  intro i hi
  have he : ¬ (fixed (cosets (L i)) H).Nonempty := fun hb => hi (h (hs.mem_toFinset.mpr hb))
  rw [points,Set.not_nonempty_iff_eq_empty.mp he,Set.ncard_empty,Nat.cast_zero]

lemma Admissible.partial {L : I → Subgroup E} (a : Admissible L)
    {H : Subgroup E} (ho : Open H) (m : ℕ)
    (test : ∀ M, Open M → points H M ≡ M.index [MOD p^m]) :
    ∀ᶠ s : Finset I in atTop,
      PadicInt.toZModPow m (∑ i ∈ s, ((L i).index : ℤ_[p])) =
      PadicInt.toZModPow m (∑' i, (points H (L i) : ℤ_[p])) := by
  filter_upwards [a.support_sum (p:=p) ho] with s h
  rw [h,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
    exact (test _ (a.1 i)).symm

lemma test_suffices {H : ℕ → Subgroup E} (ho : ∀ n, Open (H n))
    (test : TransitiveTest p H) : OrbitApprox p H := by
  intro I L a
  let f := fun n => ∑' i, (points (H n) (L i) : ℤ_[p])
  have hc : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨n,hn⟩ := eventually_atTop.mp (test m)
    refine ⟨n,fun i hi j hj => lt_of_le_of_lt ((precision_iff m _ _).mp ?_) hm⟩
    obtain ⟨s,h,h'⟩ := ((a.partial (ho i) m (hn _ hi)).and
      (a.partial (ho j) m (hn _ hj))).exists
    exact h.symm.trans h'
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,?_,hx⟩
  change Tendsto (fun s : Finset I => ∑ i ∈ s, ((L i).index : ℤ_[p])) atTop (𝓝 x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨n,hn,h'⟩ := ((test m).and (residue_limit m hx)).exists
  exact (a.partial (ho n) m hn).mono fun s he =>
    lt_of_le_of_lt ((precision_iff m _ _).mp (he.trans h')) hm

end NonNormalTower
