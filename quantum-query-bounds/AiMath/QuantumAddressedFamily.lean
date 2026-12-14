module

public import AiMath.QuantumAddressedFinite
public import AiMath.QuantumAddressedNoiseCriterion

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Filter Topology
attribute [local instance] Classical.propDecidable

noncomputable def addressedTransport {m k n : ℕ} (hd : m+k=n)
    (v : Cube m → Cube k) : Cube n → Bool :=
  hd ▸ addressedFunction (fun a => cubeSubsetEquiv k (v a))

private theorem transport_bounds {m k n q : ℕ} (hd : m+k=n) {p ε : ℝ}
    (v : Cube m → Cube k) (hv : Function.Injective v)
    (hp : 0 ≤ p) (hp2 : p ≤ 1/2) (hε : 0 ≤ ε) (hεp : ε ≤ p)
    (hfourier : ∀ S : Finset (Fin k), |(∑ a, walsh S (v a))/Fintype.card (Cube m) -
      (1-2*p)^S.card| ≤ ε) :
    (∀ z : Cube n, z ≠ (fun _ => false) →
      realAutocorrelation (fun x => bitSign (addressedTransport hd v x)) z ≤ 1-p) ∧
    spectralTailMass (fun x => bitSign (addressedTransport hd v x)) q ≤
      Fintype.card (MissingFourier n q) * (2*((missingFraction n q)^p+ε^2)) := by
  subst n
  simpa only [addressedTransport] using addressed_finite_bounds v hv hp hp2 hε hεp hfourier

private theorem transport_exact {m k n r : ℕ} (hd : m+k=n) (hm : 0<m)
    (v : Cube m → Cube k) (hr : ∀ a, (cubeSubsetEquiv k (v a)).card ≤ r) :
    quantumError n (m+r) (addressedTransport hd v) = 0 := by
  subst n
  exact addressed_quantumError_eq_zero hm _ hr

private theorem transport_readout {m k n r : ℕ} (hd : m+k=n) (hm : 0<m)
    (v : Cube m → Cube k) (hr : ∀ a, (cubeSubsetEquiv k (v a)).card ≤ r) :
    PaperLib.QueryComplexity.ReadoutComputableInMod 2 (addressedTransport hd v) (m+r) := by
  subst n
  exact addressed_readout hm _ hr

/-- Select compatible finite tables and join the physical exact adaptive
algorithm to both parallel asymptotics. Existence hypotheses concern only
finite tables and are discharged independently by the sampling estimates. -/
theorem addressed_family_from_tables (m k q r : ℕ → ℕ) (p ε : ℕ → ℝ)
    (hd : ∀ n, m n+k n=n)
    (hq : ∀ᶠ n in atTop, q n < n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0))
    (hratio : Tendsto (fun n =>
      (missingFraction n (q n)^(p n)+(ε n)^2)/(p n)) atTop (𝓝 0))
    (hparams : ∀ᶠ n in atTop, 0 < m n ∧ 0 < p n ∧ p n ≤ 1/2 ∧
      0 ≤ ε n ∧ ε n ≤ p n)
    (hex : ∀ᶠ n in atTop, ∃ v : Cube (m n) → Cube (k n), Function.Injective v ∧
      (∀ a, (cubeSubsetEquiv (k n) (v a)).card ≤ r n) ∧
      ∀ S : Finset (Fin (k n)), |(∑ a, walsh S (v a))/Fintype.card (Cube (m n)) -
        (1-2*p n)^S.card| ≤ ε n) :
    ∃ (v : (n : ℕ) → Cube (m n) → Cube (k n)) (f : (n : ℕ) → Cube n → Bool),
      (∀ n, f n = addressedTransport (hd n) (v n)) ∧
      (Tendsto (fun n => parallelAverageError n (q n) (f n)/(missingFraction n (q n)/2))
        atTop (𝓝 1) ∧
       Tendsto (fun n => parallelError n (q n) (f n)/(missingFraction n (q n)/2))
        atTop (𝓝 1)) ∧
      ∀ᶠ n in atTop, Function.Injective (v n) ∧
        (∀ a, (cubeSubsetEquiv (k n) (v n a)).card ≤ r n) ∧
        PaperLib.QueryComplexity.ReadoutComputableInMod 2 (f n) (m n+r n) ∧
        quantumError n (m n+r n) (f n) = 0 := by
  let good := fun n (v : Cube (m n) → Cube (k n)) => Function.Injective v ∧
    (∀ a, (cubeSubsetEquiv (k n) (v a)).card ≤ r n) ∧
    ∀ S : Finset (Fin (k n)), |(∑ a, walsh S (v a))/Fintype.card (Cube (m n)) -
      (1-2*p n)^S.card| ≤ ε n
  let v : (n : ℕ) → Cube (m n) → Cube (k n) := fun n =>
    if h : ∃ v, good n v then Classical.choose h else fun _ _ => false
  let f := fun n => addressedTransport (hd n) (v n)
  have hv : ∀ᶠ n in atTop, good n (v n) := by
    filter_upwards [hex] with n hn
    dsimp only [v]
    rw [dite_eq_left hn]
    exact Classical.choose_spec hn
  refine ⟨v,f,fun _ => rfl,?_,?_⟩
  · apply addressed_noise_limit f q p ε hq hg hratio
    filter_upwards [hparams,hv] with n hn ht
    have hb := transport_bounds (q:=q n) (hd n) (v n) ht.1 hn.2.1.le hn.2.2.1
      hn.2.2.2.1 hn.2.2.2.2 ht.2.2
    exact ⟨hn.2.1,by linarith [hn.2.2.1],hb.1,hb.2⟩
  · filter_upwards [hparams,hv] with n hn ht
    exact ⟨ht.1,ht.2.1,transport_readout (hd n) hn.1 (v n) ht.2.1,
      transport_exact (hd n) hn.1 (v n) ht.2.1⟩

#print axioms addressed_family_from_tables
end AiMath.Quantum
