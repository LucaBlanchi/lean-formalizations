module

public import AiMath.QuantumAddressedFamily
public import AiMath.QuantumAddressedChoose
public import AiMath.QuantumAddressedSelection
public import AiMath.QuantumAddressedNoiseAsymptotic

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Filter Topology

noncomputable def addressedSafeAddressBits (n : ℕ) := min (addressedAddressBits n) n
noncomputable def addressedSafeDataBits (n : ℕ) := n-addressedSafeAddressBits n

theorem addressed_safe_dimension (n : ℕ) : addressedSafeAddressBits n+addressedSafeDataBits n=n := by
  dsimp [addressedSafeAddressBits,addressedSafeDataBits]
  omega

/-- Actual addressed functions, at every small-tail query budget. The
finite tables, spectral estimates and physical algorithms are all proved
here; no construction or concentration premise remains. -/
theorem addressed_family_exists (q : ℕ → ℕ)
    (hq : ∀ᶠ n in atTop,q n<n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    ∃ (v : (n : ℕ) → Cube (addressedSafeAddressBits n) → Cube (addressedSafeDataBits n))
      (f : (n : ℕ) → Cube n → Bool),
      (∀ n, f n = addressedTransport (addressed_safe_dimension n) (v n)) ∧
      (Tendsto (fun n => parallelAverageError n (q n) (f n)/(missingFraction n (q n)/2))
        atTop (𝓝 1) ∧
       Tendsto (fun n => parallelError n (q n) (f n)/(missingFraction n (q n)/2))
        atTop (𝓝 1)) ∧
      ∀ᶠ n in atTop, Function.Injective (v n) ∧
        (∀ a, (cubeSubsetEquiv (addressedSafeDataBits n) (v n a)).card ≤ addressedQueryCap n (q n)) ∧
        PaperLib.QueryComplexity.ReadoutComputableInMod 2 (f n)
          (addressedAddressBits n+addressedQueryCap n (q n)) ∧
        quantumError n (addressedAddressBits n+addressedQueryCap n (q n)) (f n) = 0 := by
  let m := addressedSafeAddressBits
  let k := addressedSafeDataBits
  let p := fun n => addressedInclusion (addressedLogTail n (q n))
  let ε : ℕ → ℝ := fun n => 1/(n:ℝ)^3
  let r := fun n => addressedQueryCap n (q n)
  have hparams := addressed_parameters_eventually q hq hg
  have hp : ∀ᶠ n in atTop, 0 < m n ∧ 0 < p n ∧ p n ≤ 1/2 ∧
      0 ≤ ε n ∧ ε n ≤ p n := by
    filter_upwards [hparams] with n hn
    have hm : m n = addressedAddressBits n := min_eq_left hn.address_le
    refine ⟨by rw [hm]; exact hn.address_pos,hn.inclusion_pos,by linarith [hn.inclusion_le],by positivity,
      hn.accuracy_le⟩
  have hex : ∀ᶠ n in atTop, ∃ v : Cube (m n) → Cube (k n), Function.Injective v ∧
      (∀ a, (cubeSubsetEquiv (k n) (v a)).card ≤ r n) ∧
      ∀ S : Finset (Fin (k n)), |(∑ a, walsh S (v a))/Fintype.card (Cube (m n))-
        (1-2*p n)^S.card| ≤ ε n := by
    filter_upwards [hparams] with n hn
    have ht : ∃ v : Cube (addressedAddressBits n) → Cube (addressedDataBits n),
        Function.Injective v ∧
        (∀ a, (cubeSubsetEquiv (addressedDataBits n) (v a)).card ≤ addressedQueryCap n (q n)) ∧
        ∀ S : Finset (Fin (addressedDataBits n)),
          |(∑ a, walsh S (v a))/Fintype.card (Cube (addressedAddressBits n))-
            (1-2*addressedInclusion (addressedLogTail n (q n)))^S.card| ≤ 1/(n:ℝ)^3 := by
      obtain ⟨v,hv,hs,hf⟩ := addressed_tables_exist n (q n) hn
      refine ⟨v,hv,?_,fun S => (hf S).le⟩
      intro a
      have hh := (hs a).le.trans (Nat.le_ceil
        (3*(addressedDataBits n:ℝ)*addressedInclusion (addressedLogTail n (q n))+20*Real.log (n:ℝ)))
      rw [← addressed_card_count] at hh
      change (cubeSubsetEquiv (addressedDataBits n) (v a)).card ≤ ⌈3*(addressedDataBits n:ℝ)*
        addressedInclusion (addressedLogTail n (q n))+20*Real.log (n:ℝ)⌉₊
      exact_mod_cast hh
    have hm : m n = addressedAddressBits n := min_eq_left hn.address_le
    have hk : k n = addressedDataBits n := by
      change n-addressedSafeAddressBits n = n-addressedAddressBits n
      rw [show addressedSafeAddressBits n = addressedAddressBits n from hm]
    dsimp only [p,ε,r]
    rw [hm,hk]
    exact ht
  obtain ⟨v,f,hf,hl,he⟩ := addressed_family_from_tables m k q r p ε addressed_safe_dimension
    hq hg (addressed_noise_ratio_tendsto q hq hg) hp hex
  refine ⟨v,f,hf,hl,?_⟩
  filter_upwards [hparams,he] with n hn ht
  have hm : m n = addressedAddressBits n := min_eq_left hn.address_le
  exact ⟨ht.1,ht.2.1,by simpa only [hm] using ht.2.2.1,
    by simpa only [hm] using ht.2.2.2⟩

#print axioms addressed_family_exists
end AiMath.Quantum
