module

public import Proofs

@[expose] public noncomputable section

namespace PadicBetti

open Classical Finset Filter
open scoped Topology

/-- §3. A digit comparison and a test for divisibility by the characteristic. -/
theorem compression_tests {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {T p q : ℕ} {η : K} {h a P L : Module.End K V}
    (c : ℕ) [CharP K c] (hp : 1 < p) (hq : 0 < q)
    (hη : IsPrimitiveRoot η (p*q)) (d : Relations T η h a P) (hL : (a-1)*L=1)
    {x : V} (hx : P x = x) (hn : x ≠ 0) (k j : ℕ) {r : ℕ} (hr : 0 < r) (hr' : r < T) :
    (((S a P L (k*T+r))^q) ((S a P L 0 ^ (q*j)) x) =
        (S a P L 1 ^ (q*(j+1))) x ↔ k ≡ j [MOD p]) ∧
    (R a P L (k*T+r) (S a P L 0 x) = R a P L 0 (S a P L (k*T+r) x) ↔ c ∣ T-r) := by
  exact on_character c hp hq hη d hL hx hn k j hr hr'

/-- §§3–5. The arithmetic prescription for arbitrary weight progression
with a common offset. -/
theorem increment_prescription {p : ℕ} [Fact p.Prime]
    (S : Set ℕ) (z : ℤ) (s b D : ℕ) (hD : 0 < D)
    (c : ℤ) (hc : c ≠ 0) :
    ∃ (w u v B : ℤ_[p]) (y : ℕ → ℤ_[p]),
      residue w 1 = 1 ∧ residue u 1 = 1 ∧ residue v 1 = 1 ∧
      (∀ q : ℕ, GoodChar p q →
        Tendsto (fun n => B + increments s b D c w u v q n) atTop (𝓝 (y q))) ∧
      Outcome p S z y := by
  exact characteristic_limit S z s b D hD c hc

/-- Finite-level dimension with the auxiliary variables included.
The final two terms count the cutoff wire and the test wires. -/
theorem finite_nullity {p : ℕ} [hp : Fact p.Prime] (M j : ℕ) (hM : 4 ≤ M)
    (hj : j < p) (c : Bool) (w u v : ℤ_[p]) (hw : residue w 1=1)
    (hu : residue u 1=1) (hv : residue v 1=1) (q : ℕ) (hq : GoodChar p q)
    (K : Type) [Field K] [CharP K q] :
    (∃ X : Submodule K (Affine.Raw j c K w u v M),
      ∀ r, r ∈ X ↔ Affine.valid j c K w u v M r) ∧
    Affine.nullity j c K w u v M =
      (∑ n ∈ range (M+1), if 4 < n ∧ digitAt w (n-2) = j ∧
        (c=true → q ∣ p^(n-2) - residue u (n-2) ∧ q ∣ p^(n-2) - residue v (n-2))
        then (p^n).totient else 0) +
      (p^M * p^4 + Fintype.card (Affine.Ports (Affine.plan j c w u v M)) * p^M) := by
  have : NeZero (p : K) := ⟨Weyl.characteristic_ne K hp.out hq⟩
  have : NeZero (p : AlgebraicClosure K) :=
    ⟨Weyl.characteristic_ne (AlgebraicClosure K) hp.out hq⟩
  refine ⟨⟨Affine.compiled j c K w u v M,fun _ => Iff.rfl⟩,?_⟩
  rw [Affine.precise hM,Affine.descent (AlgebraicClosure K),Affine.dimension j c hj q hw hu hv]
  simp only [Affine.passed, Affine.success]
  apply congrArg (· + _)
  apply sum_congr rfl
  intro i hi
  have irrel (P : Prop) (d e : Decidable P) (x y : ℕ) :
      @ite ℕ P d x y = @ite ℕ P e x y := by rw [Subsingleton.elim d e]
  exact irrel _ _ _ _ _

/-- §§3–5, affine case. Every common limit for the same finite systems. -/
theorem common_affine_tower {p : ℕ} [Fact p.Prime]
    (z : ℤ_[p]) :
    ∃ (r : ℕ) (b : ℤ_[p]), r < p^4 ∧ residue b 1=1 ∧
      ∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [CharP K q],
        Tendsto (fun n => 1 + (Affine.total K r b 1 1 1 (n+4) : ℤ_[p])) atTop (𝓝 z) := by
  exact Affine.common_tower z

/-- §§3–5, affine case. Prescribed integral characteristics and simultaneous
algebraic independence elsewhere. The leading 1 is the Euler shift. -/
theorem simultaneous_affine_tower {p : ℕ} [Fact p.Prime]
    (S : Set ℕ) (z : ℤ) :
    ∃ (r : ℕ) (b w u v : ℤ_[p]) (y : ℕ → ℤ_[p]), r < p^4 ∧
      residue b 1=1 ∧ residue w 1=1 ∧ residue u 1=1 ∧ residue v 1=1 ∧
      (∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [CharP K q],
        Tendsto (fun n => 1 + (Affine.total K r b w u v (n+4) : ℤ_[p])) atTop (𝓝 (y q))) ∧
      Outcome p S z y := by
  exact Affine.prescribe_tower S z

/-- Theorem 1 for the compact two-dimensional affine group, including
the C′(1/6) presentation and independence of the open normal chain. -/
theorem affine_betti_realization (p : ℕ) [Fact p.Prime] :
    ∃ (A I D : Type) (_ : Fintype A) (_ : Fintype I) (_ : Group D) (_ : TopologicalSpace D)
      (w : I → List (A × Bool)), Covers.Sixth w ∧ Covers.AffineModel p D ∧
      let Γ := PresentedGroup (Set.range fun i => FreeGroup.mk (w i))
      (∀ α : ℤ_[p], Covers.Across Γ D (fun _ => α)) ∧
      (∀ (S : Set ℕ) (z : ℤ), ∃ y : ℕ → ℤ_[p], Outcome p S z y ∧ Covers.Across Γ D y) := by
  exact Covers.affine_case p

/-- Variant of Theorem 2 with several relators. The source is fully residually free.
The target is the product of the affine model and an open subgroup of SL₂(ℤₚ). -/
theorem embedded_betti_realization (p : ℕ) [Fact p.Prime] :
    ∃ (A I D : Type) (_ : Fintype A) (_ : Fintype I) (_ : Group D) (_ : TopologicalSpace D)
      (w : I → FreeGroup A) (L : Subgroup (Power.Two ℤ_[p])),
      IsOpen (L : Set (Power.Two ℤ_[p])) ∧ Covers.AffineModel p D ∧ Power.ProTarget p (D × L) ∧
      let Γ := PresentedGroup (Set.range w)
      Power.Separates Γ ∧ (∀ α : ℤ_[p], Power.InjectiveAcross Γ (D × L) (fun _ => α)) ∧
      (∀ (S : Set ℕ) (z : ℤ), ∃ y : ℕ → ℤ_[p], Outcome p S z y ∧
        Power.InjectiveAcross Γ (D × L) y) := by
  exact Power.five p

/-- The arithmetic and embedding assertions of Theorem 2 with a single defining word. -/
theorem one_relator_realization (p : ℕ) [Fact p.Prime] :
    ∃ (A D : Type) (_ : Fintype A) (_ : Group D) (_ : TopologicalSpace D)
      (w : FreeGroup A) (L : Subgroup (Power.Two ℤ_[p])),
      IsOpen (L : Set (Power.Two ℤ_[p])) ∧ Covers.AffineModel p D ∧ Power.ProTarget p (D × L) ∧
      let Γ := PresentedGroup {w}
      Power.Separates Γ ∧ (∀ α : ℤ_[p], Power.InjectiveAcross Γ (D × L) (fun _ => α)) ∧
      (∀ (S : Set ℕ) (z : ℤ), ∃ y : ℕ → ℤ_[p], Outcome p S z y ∧
        Power.InjectiveAcross Γ (D × L) y) := by
  exact Single.conclusion p

end PadicBetti
