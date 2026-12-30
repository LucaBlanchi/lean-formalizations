module

public import Proofs.LocalizedResult

/-! Theorem 2 with exactly the two coefficient rings of the statement. -/
@[expose] public noncomputable section
attribute [local instance] NonNormalTower.productTopology

namespace NonNormalTower

open Classical Filter Topology

def Joint (p : ℕ) [Fact p.Prime] (H : ℕ → Subgroup (G p)) (x y : ℤ_[p]) :=
  Tendsto (fun i => (bettiQ p (H i) : ℤ_[p])) atTop (𝓝 x) ∧
  Tendsto (fun i => (torsionLocalized p (H i) : ℤ_[p])) atTop (𝓝 y)

lemma joint_iff {p : ℕ} [Fact p.Prime] {H : ℕ → Subgroup (G p)} (h : Descending H)
    (x y : ℤ_[p]) :
    Joint p H x y ↔
      Tendsto (fun i => (b p (H i) : ℤ_[p])) atTop (𝓝 x) ∧
      Tendsto (fun i => (T p (H i) : ℤ_[p])) atTop (𝓝 y) := by
  simp only [Joint,fun i => (invariants_proof (h.2.1 i)).1,
    fun i => (invariants_proof (h.2.1 i)).2]

lemma CompletedTower.no_fixed {p : ℕ} {E : Type} [Group E] [TopologicalSpace E]
    {N H : ℕ → Subgroup E} (h : CompletedTower p N H) (g : E) (hg : g ≠ 1) :
    ∀ᶠ i in atTop, ∀ z, cosets (H i) g z ≠ z := by
  obtain ⟨n,hn⟩ := not_forall.mp (fun h' => hg (h.1.2.2 g h'))
  filter_upwards [eventually_ge_atTop n] with i hi
  intro z hz
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
  change (↑(g*x) : E ⧸ H i) = ↑x at hz
  rw [eq_comm,QuotientGroup.eq] at hz
  apply hn
  apply h.1.1 hi
  simpa using (h.2.2 i).1.conj_mem _ ((h.2.2 i).2.1 hz) x

theorem joint_proof (p : ℕ) [Fact p.Prime] :
    Residual p (GroupAt p) ∧ Function.Injective (embedding p (GroupAt p)) ∧
    (∀ N : ℕ → Subgroup (G p), Descending N → (∀ i, (N i).Normal) → Joint p N 0 1) ∧
    ∀ x y : ℤ_[p],
      ((∃ H : ℕ → Subgroup (G p), Descending H ∧ Joint p H x y) ↔ PrincipalUnit y) ∧
      (PrincipalUnit y → ∃ N H : ℕ → Subgroup (G p), CompletedTower p N H ∧ Joint p H x y ∧
        ∀ g : G p, g ≠ 1 → ∀ᶠ i in atTop, ∀ z, cosets (H i) g z ≠ z) := by
  have res := residual_proof p
  refine ⟨res.1,res.2,fun N h hn => (joint_iff h _ _).mpr (normal_final p N h hn),?_⟩
  intro x y
  obtain ⟨spec,att⟩ := limits_final p x y
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨H,hd,lim⟩
    exact spec.mp ⟨H,hd,(joint_iff hd _ _).mp lim⟩
  · intro unit
    obtain ⟨H,hd,lim⟩ := spec.mpr unit
    exact ⟨H,hd,(joint_iff hd _ _).mpr lim⟩
  · intro unit
    obtain ⟨N,H,ht,lim⟩ := att unit
    exact ⟨N,H,ht,(joint_iff ht.2.1 _ _).mpr lim,ht.no_fixed⟩

end NonNormalTower
