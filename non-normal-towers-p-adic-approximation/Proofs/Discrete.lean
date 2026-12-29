module

public import Proofs.TopDegree

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

lemma normal_discrete (N : ℕ → Subgroup (GroupAt p)) (hn : ∀ i, Basic p (N i))
    (hc : Cofinal p N) :
    Tendsto (fun i => (freeRank p (N i) : ℤ_[p])) atTop (𝓝 0) ∧
    Tendsto (fun i => (awayOrder p (N i) : ℤ_[p])) atTop (𝓝 1) := by
  have he (i : ℕ) : IsOpenP p (N i) := ⟨_,hn i,le_rfl⟩
  simpa only [fun i => rank_proof (he i),fun i => torsion_proof (he i)] using
    (show Tendsto (fun i => (Btwo (N i) : ℤ_[p])) atTop (𝓝 0) ∧
      Tendsto (fun i => (Ttwo (heights p) (N i) : ℤ_[p])) atTop (𝓝 1)
      from normal_proof (height_onto p) N hn hc)

lemma varying_discrete (p : ℕ) [Fact p.Prime] (x y : ℕ → ℤ_[p])
    (hy : ∀ i, PrincipalUnit (y i)) :
    ∃ N H : ℕ → Subgroup (GroupAt p), Tower p N H ∧ ∀ i,
      PadicInt.toZModPow (i+1) (freeRank p (H i) : ℤ_[p]) = PadicInt.toZModPow (i+1) (x i) ∧
      PadicInt.toZModPow (i+1) (awayOrder p (H i) : ℤ_[p]) = PadicInt.toZModPow (i+1) (y i) := by
  have := finite_factors p
  obtain ⟨N,H,ht,h⟩ := varying_proof (height_onto p) x y hy
  refine ⟨N,H,ht,fun i => ?_⟩
  have he := (ht.2.2.2 i).2.1
  rw [rank_proof he, torsion_proof he]
  exact h i

lemma limits_discrete (p : ℕ) [Fact p.Prime] (x y : ℤ_[p]) :
    (∃ N H : ℕ → Subgroup (GroupAt p), Tower p N H ∧
      Tendsto (fun i => (freeRank p (H i) : ℤ_[p])) atTop (𝓝 x) ∧
      Tendsto (fun i => (awayOrder p (H i) : ℤ_[p])) atTop (𝓝 y)) ↔ PrincipalUnit y := by
  constructor
  · rintro ⟨N,H,ha,-,ht⟩
    exact principal_limit (fun i => by
      have hh := (ha.2.2.2 i).2.1
      rw [torsion_proof hh]
      exact T_principal _ hh) ht
  · intro hy
    obtain ⟨N,H,ha,h⟩ := varying_discrete p (fun _ => x) (fun _ => y) (fun _ => hy)
    exact ⟨N,H,ha,reaches fun i => (h i).1,reaches fun i => (h i).2⟩

end NonNormalTower
