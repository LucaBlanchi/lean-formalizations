module

public import Proofs.Roles

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Monoid Filter Topology

variable {p n : ℕ} [hp : Fact p.Prime] {B : Roles p → Type} [∀ i, Group (B i)]

lemma principal_product {X : Type} [Fintype X] (f : X → ℕ) (h : ∀ x, f x ≡ 1 [MOD p]) :
    (∏ x, f x) ≡ 1 [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_prod,Nat.cast_one]
  apply Finset.prod_eq_one
  intro x _
  rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  exact h x

lemma T_principal (φ : ∀ i, Height (B i)) {H : Subgroup (CoprodI B)} (hh : IsOpenP p H) :
    PrincipalUnit (Ttwo φ H : ℤ_[p]) := by
  have he := open_index hh
  rw [principal_nat,Ttwo,cost,cost,dite_eq_left he,dite_eq_left he]
  apply combine_principal
  all_goals
    unfold contribution
    exact @principal_product _ _ _ (Fintype.ofFinite _) _ (fun u => principal p _ _)

lemma Beq {N : Subgroup (CoprodI B)} [N.Normal] (hn : Basic p N)
    {φ : ∀ i, Height (B i)} (hφ : ∀ i, Function.Surjective (φ i))
    (hc : N ≤ (coordinate p n φ).ker) :
    PadicInt.toZModPow n (Btwo N : ℤ_[p]) = PadicInt.toZModPow n 0 := by
  have := nontrivialRoles p
  rw [map_natCast,map_zero,ZMod.natCast_eq_zero_iff]
  exact many hφ hn hc none

lemma Teq {N : Subgroup (CoprodI B)} [N.Normal] (hn : Basic p N)
    {φ : ∀ i, Height (B i)} (hφ : ∀ i, Function.Surjective (φ i))
    (hc : N ≤ (coordinate p n φ).ker) :
    PadicInt.toZModPow n (Ttwo φ N : ℤ_[p]) = PadicInt.toZModPow n 1 := by
  have := nontrivialRoles p
  have hf (i : Roles p) (b : Bool) : cost p φ N i b ≡ 1 [MOD p^n] := by
    rw [cost_normal N hn]
    have h := power_adjust (principal p b (level p (φ i) (factor N i)))
      (Nat.modEq_zero_iff_dvd.mpr (many hφ hn hc i))
    rwa [pow_zero] at h
  have h := combine_mod (hf (primaryRole p) false) (hf (secondaryRole p) true) p
  rw [map_natCast,map_one]
  rw [← ZMod.natCast_eq_natCast_iff] at h
  simpa [Ttwo, combine] using h

def Cofinal (p : ℕ) {Γ : Type} [Group Γ] (H : ℕ → Subgroup Γ) :=
  ∀ N, Basic p N → ∀ᶠ i in atTop, H i ≤ N

lemma reaches_eventually {f : ℕ → ℤ_[p]} {x : ℤ_[p]}
    (h : ∀ n, ∀ᶠ i in atTop, PadicInt.toZModPow n (f i) = PadicInt.toZModPow n x) :
    Tendsto f atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  exact (h n).mono fun _ he => ((precision_iff n _ _).mp he).trans_lt hn

theorem normal_proof {φ : ∀ i, Height (B i)} (hφ : ∀ i, Function.Surjective (φ i))
    (N : ℕ → Subgroup (CoprodI B)) (hn : ∀ i, Basic p (N i)) (hc : Cofinal p N) :
    Tendsto (fun i => (Btwo (N i) : ℤ_[p])) atTop (𝓝 0) ∧
    Tendsto (fun i => (Ttwo φ (N i) : ℤ_[p])) atTop (𝓝 1) := by
  have : ∀ i, (N i).Normal := fun i => (hn i).1
  constructor
  · exact reaches_eventually fun n =>
      (hc _ (coordinate_kernel p n φ)).mono fun i hi => Beq (hn i) hφ hi
  · exact reaches_eventually fun n =>
      (hc _ (coordinate_kernel p n φ)).mono fun i hi => Teq (hn i) hφ hi

end NonNormalTower
