module

public import Proofs.Lifting

@[expose] public noncomputable section

namespace NonNormalTower

open Filter Topology

theorem productTopology (p : ℕ) :
    IsTopologicalGroup ((N : Test p (GroupAt p)) → DiscreteQuotient N) := inferInstance

abbrev G (p : ℕ) := Completion p (GroupAt p)

def bTwo (p : ℕ) (H : Subgroup (G p)) := freeRank p (H.comap (embedding p (GroupAt p)))

def tTwo (p : ℕ) (H : Subgroup (G p)) := awayOrder p (H.comap (embedding p (GroupAt p)))

theorem normal_completion (p : ℕ) [Fact p.Prime] (N : ℕ → Subgroup (G p))
    (h : Descending N) (hn : ∀ i, (N i).Normal) :
    Tendsto (fun i => (bTwo p (N i) : ℤ_[p])) atTop (𝓝 0) ∧
    Tendsto (fun i => (tTwo p (N i) : ℤ_[p])) atTop (𝓝 1) :=
  normal_discrete _ (fun i => pulls_basic (h.2.1 i) (hn i)) (pulls_cofinal h)

theorem varying_completion (p : ℕ) [Fact p.Prime] (x y : ℕ → ℤ_[p])
    (hy : ∀ i, PrincipalUnit (y i)) :
    ∃ N H : ℕ → Subgroup (G p), CompletedTower p N H ∧ ∀ i,
      PadicInt.toZModPow (i+1) (bTwo p (H i) : ℤ_[p]) = PadicInt.toZModPow (i+1) (x i) ∧
      PadicInt.toZModPow (i+1) (tTwo p (H i) : ℤ_[p]) = PadicInt.toZModPow (i+1) (y i) := by
  obtain ⟨N,H,ht,h⟩ := varying_discrete p x y hy
  obtain ⟨V,U,hu,-,he⟩ := lift_tower ht
  exact ⟨V,U,hu,fun i => by rw [bTwo,tTwo,he]; exact h i⟩

theorem limits_completion (p : ℕ) [Fact p.Prime] (x y : ℤ_[p]) :
    ((∃ H : ℕ → Subgroup (G p), Descending H ∧
      Tendsto (fun i => (bTwo p (H i) : ℤ_[p])) atTop (𝓝 x) ∧
      Tendsto (fun i => (tTwo p (H i) : ℤ_[p])) atTop (𝓝 y)) ↔ PrincipalUnit y) ∧
    (PrincipalUnit y → ∃ N H : ℕ → Subgroup (G p), CompletedTower p N H ∧
      Tendsto (fun i => (bTwo p (H i) : ℤ_[p])) atTop (𝓝 x) ∧
      Tendsto (fun i => (tTwo p (H i) : ℤ_[p])) atTop (𝓝 y)) := by
  have he (hy : PrincipalUnit y) := varying_completion p (fun _ => x) (fun _ => y) (fun _ => hy)
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨H,ha,-,ht⟩
    exact principal_limit (fun i => by
      have hh := pulls (ha.2.1 i)
      rw [tTwo, torsion_proof hh]
      exact T_principal _ hh) ht
  · intro hy
    obtain ⟨N,H,ha,h⟩ := he hy
    exact ⟨H,ha.2.1,reaches fun i => (h i).1,reaches fun i => (h i).2⟩
  · intro hy
    obtain ⟨N,H,ha,h⟩ := he hy
    exact ⟨N,H,ha,reaches fun i => (h i).1,reaches fun i => (h i).2⟩

end NonNormalTower
