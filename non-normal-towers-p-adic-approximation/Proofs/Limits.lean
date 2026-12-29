module

public import Proofs.Finite

@[expose] public noncomputable section

namespace NonNormalTower

open Filter Topology

variable {p n : ℕ} [hp : Fact p.Prime]

def PrincipalUnit (y : ℤ_[p]) := (p : ℤ_[p]) ∣ y-1

lemma precision_iff (n : ℕ) (u v : ℤ_[p]) :
    PadicInt.toZModPow n u = PadicInt.toZModPow n v ↔
      dist u v ≤ (p : ℝ)^(-(n : ℤ)) := by
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]

lemma principal_iff (y : ℤ_[p]) :
    PrincipalUnit y ↔ PadicInt.toZModPow 1 y = PadicInt.toZModPow 1 1 := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton, pow_one, PrincipalUnit]

lemma principal_nat (m : ℕ) : PrincipalUnit (m : ℤ_[p]) ↔ m ≡ 1 [MOD p] := by
  rw [principal_iff, map_natCast, map_one, ← Nat.cast_one (R := ZMod (p^1)),
    ZMod.natCast_eq_natCast_iff, pow_one]

lemma principal_limit {f : ℕ → ℤ_[p]} {y : ℤ_[p]}
    (hf : ∀ i, PrincipalUnit (f i)) (h : Tendsto f atTop (𝓝 y)) : PrincipalUnit y := by
  rw [principal_iff, precision_iff]
  exact le_of_tendsto (h.dist tendsto_const_nhds) (Eventually.of_forall fun i =>
    (precision_iff 1 _ _).mp ((principal_iff _).mp (hf i)))

lemma reaches {f : ℕ → ℤ_[p]} {x : ℤ_[p]}
    (h : ∀ i, PadicInt.toZModPow (i+1) (f i) = PadicInt.toZModPow (i+1) x) :
    Tendsto f atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨n, fun i hi => lt_of_le_of_lt ((precision_iff n _ _).mp ?_) hn⟩
  rw [← PadicInt.cast_toZModPow n (i+1) (by omega), h, PadicInt.cast_toZModPow n (i+1) (by omega)]

lemma principal_val {y : ℤ_[p]} (hy : PrincipalUnit y) (hn : 1 ≤ n) :
    (PadicInt.toZModPow n y).val ≡ 1 [MOD p] := by
  rw [← principal_nat, principal_iff, ← PadicInt.cast_toZModPow 1 n hn,
    map_natCast, ZMod.natCast_zmod_val, PadicInt.cast_toZModPow 1 n hn]
  exact (principal_iff y).mp hy

theorem finite_pair (s : Stage) (hs : Deep p (n+1) s) (x y : ℤ_[p]) (hy : PrincipalUnit y) :
    ∃ r : Cut, Small p (n+1) r ∧
      PadicInt.toZModPow (n+1) (betti p s r : ℤ_[p]) = PadicInt.toZModPow (n+1) x ∧
      PadicInt.toZModPow (n+1) (torsion p s r : ℤ_[p]) = PadicInt.toZModPow (n+1) y := by
  obtain ⟨r, hr, h₁, h₂⟩ := finite_choice s hs (PadicInt.toZModPow (n+1) x).val _
    (principal_val hy (Nat.succ_pos n))
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h₁ h₂
  exact ⟨r, hr, by rw [map_natCast, h₁], by rw [map_natCast, h₂]⟩

theorem simultaneous (s : ℕ → Stage) (hs : ∀ i, Deep p (i+1) (s i)) (x y : ℤ_[p]) :
    (∃ r : ℕ → Cut, (∀ i, Small p (i+1) (r i)) ∧
      Tendsto (fun i => (betti p (s i) (r i) : ℤ_[p])) atTop (𝓝 x) ∧
      Tendsto (fun i => (torsion p (s i) (r i) : ℤ_[p])) atTop (𝓝 y)) ↔ PrincipalUnit y := by
  constructor
  · rintro ⟨r, -, -, ht⟩
    exact principal_limit (fun i => (principal_nat _).mpr (torsion_principal p _ _)) ht
  · intro hy
    choose r hr hb ht using fun i => finite_pair (s i) (hs i) x y hy
    exact ⟨r, hr, reaches hb, reaches ht⟩

end NonNormalTower
