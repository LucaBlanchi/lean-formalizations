module

public import AiMath.QuantumAddressedExpectedNorm
public import AiMath.QuantumAddressedAdaptive
public import AiMath.QuantumAddressedSampling

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff

/-- Empirical character estimates control every multiplier, including the
address derivatives that vanish exactly. -/
theorem addressed_sample_discrepancy {m k : ℕ} (v : Cube m → Cube k)
    (hv : Function.Injective v) (p ε : ℝ) (hε : 0 ≤ ε)
    (hfourier : ∀ S : Finset (Fin k), |(∑ a, walsh S (v a))/Fintype.card (Cube m) -
      (1-2*p)^S.card| ≤ ε) (z : Cube (m+k)) :
    |realAutocorrelation (addressedTotalSign (fun a => cubeSubsetEquiv k (v a))) z -
      addressedExpectedMultiplier m k p z| ≤ ε := by
  obtain ⟨⟨za,zy⟩,rfl⟩ := (addressedCubeEquiv m k).surjective z
  have hinj : Function.Injective (fun a => cubeSubsetEquiv k (v a)) :=
    (cubeSubsetEquiv k).injective.comp hv
  rw [addressed_autocorrelation _ hinj]
  simp only [addressedExpectedMultiplier,Equiv.symm_apply_apply]
  split_ifs with hza
  · have hh := hfourier (cubeSubsetEquiv k zy)
    have he (a) : walsh (cubeSubsetEquiv k (v a)) zy = walsh (cubeSubsetEquiv k zy) (v a) := by
      simpa using walsh_pairing_symmetric (cubeSubsetEquiv k (v a)) (cubeSubsetEquiv k zy)
    simp_rw [he]
    have hc : (Fintype.card (Cube m):ℝ) = (2:ℝ)^m := by simp [Cube]
    rw [hc,div_eq_mul_inv,mul_comm] at hh
    exact hh
  · simpa using hε

/-- Every nonconstant expected multiplier is at most 1−2p. -/
theorem addressed_expected_gap {m k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp2 : p ≤ 1/2)
    (z : Cube (m+k)) (hz : z ≠ fun _ => false) :
    addressedExpectedMultiplier m k p z ≤ 1-2*p := by
  obtain ⟨⟨a,y⟩,rfl⟩ := (addressedCubeEquiv m k).surjective z
  simp only [addressedExpectedMultiplier,Equiv.symm_apply_apply]
  split_ifs with ha
  · have hy : y ≠ fun _ => false := by
      intro hy
      apply hz
      subst a
      subst y
      funext i
      refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [addressedCubeEquiv,Fin.appendEquiv]
    have hc : (cubeSubsetEquiv k y).card ≠ 0 := by
      intro h
      have he : cubeSubsetEquiv k y = cubeSubsetEquiv k (fun _ => false) := by
        simpa [cubeSubsetEquiv] using Finset.card_eq_zero.mp h
      exact hy ((cubeSubsetEquiv k).injective he)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hc
    rw [hj,pow_succ]
    have hh : (1-2*p)^j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  · linarith

/-- A good sampled address table supplies the exact finite hypotheses
needed by the spectral limit theorem. -/
theorem addressed_finite_bounds {m k q : ℕ} {p ε : ℝ}
    (v : Cube m → Cube k) (hv : Function.Injective v)
    (hp : 0 ≤ p) (hp2 : p ≤ 1/2) (hε : 0 ≤ ε) (hεp : ε ≤ p)
    (hfourier : ∀ S : Finset (Fin k), |(∑ a, walsh S (v a))/Fintype.card (Cube m) -
      (1-2*p)^S.card| ≤ ε) :
    (∀ z : Cube (m+k), z ≠ (fun _ => false) →
      realAutocorrelation (fun x => bitSign (addressedFunction (fun a => cubeSubsetEquiv k (v a)) x)) z ≤ 1-p) ∧
    spectralTailMass (fun x => bitSign (addressedFunction (fun a => cubeSubsetEquiv k (v a)) x)) q ≤
      Fintype.card (MissingFourier (m+k) q) *
        (2*((missingFraction (m+k) q)^p+ε^2)) := by
  let table := fun a => cubeSubsetEquiv k (v a)
  let F := addressedTotalSign table
  have hf : (fun x => bitSign (addressedFunction table x)) = F := by
    funext x
    exact (addressedTotalSign_eq_bitSign table x).symm
  rw [hf]
  have hd := addressed_sample_discrepancy v hv p ε hε hfourier
  constructor
  · intro z hz
    have hh := (abs_le.mp (hd z)).2
    have he := addressed_expected_gap hp hp2 z hz
    dsimp [F,table] at *
    linarith
  · have hb := addressed_tail_bound (m+k) q F (addressedExpectedMultiplier m k p) ε hε hd
    rw [← addressed_expected_diagonalization] at hb
    have hn := addressed_expected_missing_bound (m:=m) (k:=k) (q:=q) hp hp2
    nlinarith

#print axioms addressed_finite_bounds
end AiMath.Quantum
