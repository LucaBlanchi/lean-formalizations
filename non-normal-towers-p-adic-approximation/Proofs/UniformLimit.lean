module

public import Proofs.Limits
public import Proofs.Cyclic

/-! A finite-stage congruence gives a unique limit on all cofinal families,
with no nesting constraint on the subgroups being tested. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Filter Topology

variable {U : Type} [Group U] {p : ℕ} [Fact p.Prime] {D : ℕ → Subgroup U}

def DepthOpen (D : ℕ → Subgroup U) (H : Subgroup U) := ∃ i, D i ≤ H

def Approximates (p : ℕ) [Fact p.Prime] (D : ℕ → Subgroup U) (b : Subgroup U → ℕ)
    (rate : ℕ → ℕ) :=
  ∃ x : ℤ_[p], (∀ d m, p^m ∣ rate d → ∀ H, DepthOpen D H → H ≤ D d →
    (p:ℤ_[p])^m ∣ (b H : ℤ_[p])-x) ∧
    ∀ H : ℕ → Subgroup U, (∀ i, DepthOpen D (H i)) → (∀ d, ∀ᶠ i in atTop, H i ≤ D d) →
      Tendsto (fun i => (b (H i) : ℤ_[p])) atTop (𝓝 x)

lemma congr_dist (n m k : ℕ) :
    n ≡ m [MOD p^k] ↔ dist (n:ℤ_[p]) (m:ℤ_[p]) ≤ (p:ℝ)^(-(k : ℤ)) := by
  rw [←precision_iff,map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]

lemma continuous_limit (D : ℕ → Subgroup U) (shr : Antitone D)
    (b : Subgroup U → ℕ) (rate : ℕ → ℕ) (unbounded : ∀ m, ∃ d, p^m ∣ rate d)
    (cmp : ∀ d H K, DepthOpen D H → DepthOpen D K → H ≤ D d → K ≤ D d →
      b H ≡ b K [MOD rate d]) :
    Approximates p D b rate := by
  let a := fun i => (b (D i) : ℤ_[p])
  have op (i : ℕ) : DepthOpen D (D i) := ⟨i,le_rfl⟩
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨d,hd⟩ := unbounded m
    exact ⟨d,fun i hi j hj => lt_of_le_of_lt ((congr_dist _ _ m).mp
      ((cmp d _ _ (op i) (op j) (shr hi) (shr hj)).of_dvd hd)) hm⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  have near (d m : ℕ) (div : p^m ∣ rate d) (H : Subgroup U)
      (ho : DepthOpen D H) (sub : H ≤ D d) :
      dist (b H : ℤ_[p]) x ≤ (p:ℝ)^(-(m:ℤ)) := by
    apply le_of_tendsto (tendsto_const_nhds.dist hx)
    filter_upwards [eventually_ge_atTop d] with i hi
    exact (congr_dist _ _ m).mp ((cmp d _ _ ho (op i) sub (shr hi)).of_dvd div)
  refine ⟨x,?_,?_⟩
  · intro d m div H ho sub
    rw [←Ideal.mem_span_singleton,←PadicInt.norm_le_pow_iff_mem_span_pow,←dist_eq_norm]
    exact near d m div H ho sub
  · intro H ho deep
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨d,hd⟩ := unbounded m
    exact (deep d).mono fun i hi => lt_of_le_of_lt (near d m hd (H i) (ho i) hi) hm

end NonNormalTower
