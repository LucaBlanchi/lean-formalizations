module
public import Proofs

@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal Manifold ContDiff
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem separation [CompactSpace G] {h : G} (ne : h ≠ 1) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E),
      FiniteDimensional ℝ E ∧
      ∃ ρ : G → E → E, Continuous (fun p : G × E => ρ p.1 p.2) ∧
        (∀ x, ρ 1 x = x) ∧ (∀ g k x, ρ (g*k) x = ρ g (ρ k x)) ∧
        (∀ g x, ‖ρ g x‖ = ‖x‖) ∧ (∀ g x y, ρ g (x+y) = ρ g x + ρ g y) ∧
        (∀ g (r : ℝ) x, ρ g (r • x) = r • ρ g x) ∧ ∃ x, ρ h x ≠ x := by
  exact peter ne

theorem hilbertFifth (n : ℕ) [ChartedSpace (Fin n → ℝ) G] : HasLie G := by
  exact hilbert n

/-- The output smooth atlas has the original dimension. -/
theorem hilbertDimension (n : ℕ) [ChartedSpace (Fin n → ℝ) G] :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : ChartedSpace E G),
      Module.finrank ℝ E = n ∧ LieGroup 𝓘(ℝ,E) ∞ G := by
  exact exact_rank n

variable [LocallyCompactSpace G] {U : Set G}

theorem cyclic (u : Window U) {ε : ℝ} (p : 0 < ε) :
    ∃ V ∈ 𝓝 (1:G), ∀ (Q : Set G) (w : G → ℝ) (a : ℝ), Cut U Q w a →
      ∃ f : G → ℝ, Control U V Q w a ε f := by
  exact smooth u p

theorem triangle (u : Window U) (s : Isolated U) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : List G, c*norm U l.prod ≤ cost (norm U) l := by
  exact escape u s

theorem finiteTrapping (u : Window U) (m : ℕ) (hm : 0 < m) :
    ∃ V ∈ 𝓝 (1:G), V⁻¹ = V ∧ ∀ Q : Set G, 1 ∈ Q → (∀ q ∈ Q, q⁻¹ ∈ Q) →
      (∀ q ∈ Q, ∀ i : ℕ, q^i ∈ V) → ∀ n : ℕ, 0 < n → Q^n ⊆ U → Q^(m*n) ⊆ U^3 := by
  exact finite_trap u m hm

theorem subgroupTrapping (u : U ∈ 𝓝 (1:G)) :
    ∃ V : Set G, Window V ∧ IsCompact ((Subgroup.closure (cage V)).topologicalClosure : Set G) ∧
      ((Subgroup.closure (cage V)).topologicalClosure : Set G) ⊆ U := by
  exact trapping u

theorem nssQuotient (u : U ∈ 𝓝 (1:G)) :
    ∃ D : Subgroup G, IsOpen (D : Set G) ∧ ∃ N : Subgroup D, ∃ _ : N.Normal,
      IsCompact (N : Set D) ∧ (N.map D.subtype : Set G) ⊆ U ∧
      ∃ V ∈ 𝓝 (1 : D ⧸ N), ∀ x : D ⧸ N, (∀ n : ℤ, x^n ∈ V) → x = 1 := by
  exact quotient u

theorem noSmallLie (h : NSS G) : HasLie G := by
  exact nss_lie h

theorem gleasonYamabe (u : U ∈ 𝓝 (1:G)) :
    ∃ D : Subgroup G, IsOpen (D : Set G) ∧ ∃ N : Subgroup D, ∃ _ : N.Normal,
      IsCompact (N : Set D) ∧ (N.map D.subtype : Set G) ⊆ U ∧ HasLie (D ⧸ N) := by
  exact yamabe u

end Gleason
