module

public import Proofs.Incidence
public import Proofs.Prescription
public import Proofs.Units

@[expose] public noncomputable section
attribute [local instance] NonNormalTower.productTopology

namespace NonNormalTower

open Filter Topology Mapping

/-- All two-cells in the presentation cover split by wedge factor. There
are no three-cells. The group is the product of the integral cokernels. -/
abbrev Htwo (p : ℕ) (H : Subgroup (G p)) :=
  ∀ i : Roles p,
    let K := H.comap (embedding p (GroupAt p))
    ((GroupAt p ⧸ K → ℤ) ⧸ (differential (A := magnitude p i) (actionAt K i)).range)

def b (p : ℕ) (H : Subgroup (G p)) := Module.finrank ℤ (Htwo p H)

def T (p : ℕ) (H : Subgroup (G p)) := Nat.card (Away p (Htwo p H))

variable {p : ℕ} [Fact p.Prime] {U : Subgroup (G p)}

def Htwo_equiv (hu : Open U) :
    Wedge p (U.comap (embedding p (GroupAt p))) ≃+ Htwo p U := by
  have := open_index (pulls hu)
  exact AddEquiv.piCongrRight fun i =>
    incidenceEquiv (A := magnitude p i) (actionAt (U.comap (embedding p (GroupAt p))) i)

lemma b_eq (hu : Open U) : b p U = bTwo p U := (Htwo_equiv hu).toIntLinearEquiv.finrank_eq.symm

lemma T_eq (hu : Open U) : T p U = tTwo p U := (Nat.card_congr (awayEquiv p (Htwo_equiv hu))).symm

theorem normal_final (p : ℕ) [Fact p.Prime] (N : ℕ → Subgroup (G p))
    (h : Descending N) (hn : ∀ i, (N i).Normal) :
    Tendsto (fun i => (b p (N i) : ℤ_[p])) atTop (𝓝 0) ∧
    Tendsto (fun i => (T p (N i) : ℤ_[p])) atTop (𝓝 1) := by
  simp only [fun i => b_eq (h.2.1 i),fun i => T_eq (h.2.1 i)]
  exact normal_completion p N h hn

theorem varying_final (p : ℕ) [Fact p.Prime] (x y : ℕ → ℤ_[p])
    (hy : ∀ i, PrincipalUnit (y i)) :
    ∃ N H : ℕ → Subgroup (G p), CompletedTower p N H ∧ ∀ i,
      PadicInt.toZModPow (i+1) (b p (H i) : ℤ_[p]) = PadicInt.toZModPow (i+1) (x i) ∧
      PadicInt.toZModPow (i+1) (T p (H i) : ℤ_[p]) = PadicInt.toZModPow (i+1) (y i) := by
  obtain ⟨N,H,ht,h⟩ := varying_completion p x y hy
  exact ⟨N,H,ht,fun i => by
    have hu := ht.2.1.2.1 i
    rw [b_eq hu,T_eq hu]; exact h i⟩

theorem limits_final (p : ℕ) [Fact p.Prime] (x y : ℤ_[p]) :
    ((∃ H : ℕ → Subgroup (G p), Descending H ∧
      Tendsto (fun i => (b p (H i) : ℤ_[p])) atTop (𝓝 x) ∧
      Tendsto (fun i => (T p (H i) : ℤ_[p])) atTop (𝓝 y)) ↔ PrincipalUnit y) ∧
    (PrincipalUnit y → ∃ N H : ℕ → Subgroup (G p), CompletedTower p N H ∧
      Tendsto (fun i => (b p (H i) : ℤ_[p])) atTop (𝓝 x) ∧
      Tendsto (fun i => (T p (H i) : ℤ_[p])) atTop (𝓝 y)) := by
  have h := limits_completion p x y
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨H,ha,hb,ht⟩
    simp only [fun i => b_eq (ha.2.1 i),fun i => T_eq (ha.2.1 i)] at hb ht
    exact h.1.mp ⟨H,ha,hb,ht⟩
  · intro hy
    obtain ⟨H,ha,hb,ht⟩ := h.1.mpr hy
    exact ⟨H,ha,by simpa only [fun i => b_eq (ha.2.1 i)],
      by simpa only [fun i => T_eq (ha.2.1 i)]⟩
  · intro hy
    obtain ⟨N,H,ha,hb,ht⟩ := h.2 hy
    exact ⟨N,H,ha,by simpa only [fun i => b_eq (ha.2.1.2.1 i)],
      by simpa only [fun i => T_eq (ha.2.1.2.1 i)]⟩

end NonNormalTower
