module

public import Proofs.Virtually

/-! Cauchy criterion for the cohomological application of §3. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Filter Topology

variable {E : Type} [Group E] [TopologicalSpace E] {p : ℕ} [hp : Fact p.Prime]
   {N H : ℕ → Subgroup E}

def TestLimit (p : ℕ) [Fact p.Prime] (b : Subgroup E → ℕ) :=
  ∃ x : ℤ_[p], ∀ T : ℕ → Subgroup E, (∀ i, Open (T i)) → TransitiveTest p T →
    Tendsto (fun i => (b (T i) : ℤ_[p])) atTop (𝓝 x)

variable [IsTopologicalGroup E] [CompactSpace E]

lemma from_transitive (v : VirtualBasis p N) (fg : DenseFG E) (b : Subgroup E → ℕ)
    (cmp : ∀ m : ℕ, ∃ d : ℕ, ∀ H : Subgroup E, H ≤ N 0 →
      (∀ L, Open L → points H L ≡ L.index [MOD p^d]) →
      ∀ i, N i ≤ H → b H ≡ b (N i) [MOD p^m]) :
    TestLimit p b := by
  have cmp' (T : ℕ → Subgroup E) (op : ∀ i, Open (T i)) (test : TransitiveTest p T) (m : ℕ) :
      ∀ᶠ n in atTop, ∀ᶠ i in atTop, b (T n) ≡ b (N i) [MOD p^m] := by
    obtain ⟨d,hd⟩ := cmp m
    have := v.normal 0
    filter_upwards [test d,test.small _ (v.tower.2.1 0)] with n te sub
    exact (v.tower.eventually_sub (op n)).mono (hd _ sub te)
  let a := fun i => (b (N i) : ℤ_[p])
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨d,hd⟩ := eventually_atTop.mp (cmp' N v.tower.2.1 (v.tests fg) m)
    refine ⟨d,fun i hi j hj => ?_⟩
    obtain ⟨k,hi',hj'⟩ := ((hd i hi).and (hd j hj)).exists
    exact lt_of_le_of_lt ((congr_dist _ _ m).mp (hi'.trans hj'.symm)) hm
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,?_⟩
  intro T op te
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p hε
  filter_upwards [cmp' T op te m] with i hi
  refine lt_of_le_of_lt (le_of_tendsto (tendsto_const_nhds.dist hx) ?_) hm
  exact hi.mono fun _ hk => (congr_dist _ _ m).mp hk

end NonNormalTower
