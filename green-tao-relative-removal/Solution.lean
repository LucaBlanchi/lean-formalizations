module
public import Proofs

@[expose] public section
open MeasureTheory MeasurableSpace Set Filter
namespace SimplexRemoval
section
variable {Ω I J : Type*} {m : MeasurableSpace Ω}
variable {μ ν : Measure[m] Ω} [IsProbabilityMeasure μ]
variable {F : Finset J → MeasurableSpace Ω}

theorem positive_intersection [Fintype I] (e : I → Finset J) (mono : Monotone F)
    (bound : ∀ S, F S ≤ m)
    (indep : ∀ S, (∃ i, S ⊆ e i) → Relative μ (F S) (others F S) (lower F S))
    (dom : ∀ i, LocalAC μ ν (F (e i))) :
    Positive μ ν (fun i => F (e i)) := by
  exact positive e mono bound indep dom

end

section
open Finset
variable {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] [DecidableEq Y]

theorem dichotomy [Nonempty I] (π : I → X → Y) (S : Finset X) (c : I → Y → ℝ)
    (hc : ∀ i y, 0 ≤ c i y) {ε : ℝ} (hε : 0 < ε) :
    (∃ B : I → Finset Y, (∀ x ∈ S, ∃ i, π i x ∈ B i) ∧ (∑ i, ∑ y ∈ B i, c i y) < ε) ∨
    (∃ q : X → ℝ, (∀ x, 0 ≤ q x) ∧ (∀ x ∉ S, q x = 0) ∧ (∑ x, q x) = 1 ∧
        ∀ i y, load π q i y ≤ (Fintype.card I : ℝ) / ε * c i y) := by
  exact pack_or_cover π S c hc hε

end

namespace AP
open Finset
open scoped BigOperators
variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R] [Fintype R] [DecidableEq R]

theorem hyperplane {c : J → R} {i j : J} (hc : c j = c i + 1)
    {ν f : R → ℝ} (hf : ∀ a, 0 ≤ f a) (hν : ∀ a, f a ≤ ν a)
    {A : Set R} (ha : ∀ a, f a ≠ 0 → a ∈ A) {δ : ℝ}
    (hδ : 0 < δ) (hav : δ ≤ 𝔼 a, f a) :
    (∀ x, 0 ≤ density c f x) ∧ (𝔼 x, density c f x) = 1 ∧
    OnFaces c A (density c f) ∧ Marginals c ν (1/δ) (density c f) := by
  exact probability hc hf hν ha hδ hav

theorem transfer {c : J → R} {i j : J} (hc : c j = c i + 1)
    {ν f : R → ℝ} (hf : ∀ a, 0 ≤ f a) (hν : ∀ a, f a ≤ ν a)
    {δ γ : ℝ} (hδ : 0 < δ) (hav : δ ≤ 𝔼 a, f a) (ht : (𝔼 a, ν a) ≤ 2)
    (remove : Removal c ν (1/(δ/2)) γ) :
    (δ/4)^Fintype.card J * γ ≤ 𝔼 a, 𝔼 d, ∏ k, f (a + c k * d) := by
  exact transfer_ap hc hf hν hδ hav ht remove

theorem nonconstant {c : J → R} {i j : J} (hc : c j = c i + 1)
    {ν f : R → ℝ} (hf : ∀ a, 0 ≤ f a) (hν : ∀ a, f a ≤ ν a)
    {δ γ : ℝ} (hδ : 0 < δ) (hav : δ ≤ 𝔼 a, f a) (ht : (𝔼 a, ν a) ≤ 2)
    (remove : Removal c ν (1/(δ/2)) γ)
    (diag : (𝔼 a, f a ^ Fintype.card J / Fintype.card R) < (δ/4)^Fintype.card J * γ) :
    ∃ a d, d ≠ (0 : R) ∧ ∀ k, 0 < f (a + c k * d) := by
  exact progressions hc hf hν hδ hav ht remove diag

end AP
noncomputable section
namespace Box
open Finset Function Topology
open scoped BigOperators
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X]

end Box
namespace Stone
open Box
open scoped BigOperators
variable {J : Type} [Fintype J] [DecidableEq J]

theorem two_measures (J : Type) [Fintype J] [DecidableEq J] {M : ℝ} (p : 0 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Y : Type) [Fintype Y] [Nonempty Y] (m A : Family J Y)
      (q : (J → Y) → ℝ), Near m ε → Supported m A q M → ε ≤ simplex m A := by
  exact uniform J p

theorem simplex_removal (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] {η : ℝ} (p : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Y : Type) [Fintype Y] [Nonempty Y] (m A : Family J Y),
      Near m ε → (∀ i, Face i (A i)) → (∀ i, Bit (A i)) → simplex m A < ε →
      ∃ B : Family J Y, (∀ i, Face i (B i)) ∧ (∀ i, Bit (B i)) ∧ (∀ i x, B i x ≤ A i x) ∧
        (∀ x, (∀ i, A i x = 1) → ∃ i, B i x = 1) ∧ (∑ i, 𝔼 x, m i x * B i x) < η := by
  exact removal J p

end Stone
namespace AP
open Box Finset
open scoped BigOperators
variable {J : Type} [Fintype J] [DecidableEq J]

theorem majorant_progressions {X : ℕ → Type} [∀ n, CommRing (X n)] [∀ n, Fintype (X n)]
    {c : ∀ n, J → X n} {i j : J} (hc : ∀ n, c n j = c n i + 1)
    {ν : ∀ n, X n → ℝ} (l : LinearForms atTop (fun n k x => ν n (form (c n) k x)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ f : X n → ℝ,
      (∀ a, 0 ≤ f a) → (∀ a, f a ≤ ν n a) → δ ≤ 𝔼 a, f a →
        ε ≤ (𝔼 a, 𝔼 d, ∏ k, f (a + c n k * d)) ∧
        ((𝔼 a, f a ^ Fintype.card J / Fintype.card (X n)) < ε →
          ∃ a d, d ≠ (0 : X n) ∧ ∀ k, 0 < f (a + c n k * d)) := by
  exact relative_szemeredi hc l hδ

end AP
namespace Sieve

theorem green_tao {B : Set ℕ} (h : ∀ n ∈ B, Nat.Prime n)
    (b : 0 < limsup (fun y : ℕ => ((B ∩ Set.Icc 1 y).ncard:ℝ) / y.primeCounting) atTop)
    (k : ℕ) :
    ∃ a s : ℕ, 0 < s ∧ ∀ i < k, a+i*s ∈ B := by
  exact prime_theorem h b k

theorem szemeredi {δ : ℝ} (p : 0 < δ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 n → δ*n ≤ B.card →
      ∃ a s : ℕ, 0 < s ∧ ∀ i < k, a+i*s ∈ B := by
  exact finite_szemeredi p k

end Sieve
end
end SimplexRemoval
