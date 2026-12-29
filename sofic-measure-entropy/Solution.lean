module

public import Proofs

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Finset Filter Topology MeasureTheory
open scoped ENNReal

section

variable {X Y B W : Type} [Fintype X] [Fintype Y] [Fintype B] [Fintype W]

theorem matching_marginals (S : System X Y B W) (C Δ d : ℕ)
    (hU : S.U ≤ S.Z) (hV : S.V ≤ S.L) (hs : S.star ∈ S.L)
    (fill : ∀ a ∈ LinearMap.range S.H, ∃ x, S.H x = a ∧
      (nonzero x).card ≤ C * (nonzero a).card)
    (d₂ : distance S.U S.Z d) (d₃ : distance S.V S.L d)
    (h₂ : ∀ b ∈ S.L, ∀ y ∈ S.U, ∀ x, S.H x = 0 → S.T b y x = 0)
    (h₃ : ∀ b ∈ S.V, ∀ y ∈ S.Z, ∀ x, S.H x = 0 → S.T b y x = 0)
    (ht : incidence S Δ) :
    (∀ (I : Finset Y) (J : Finset W) (K : Finset B),
      max I.card K.card + Δ * (C * J.card) < d → ∀ a : Words I J K,
      S.law 0 (fun b y z => if observe I J K b y z = a then 1 else 0) =
      S.law S.star (fun b y z => if observe I J K b y z = a then 1 else 0)) ∧
    ∃ (I : Finset Y) (J : Finset W), ∀ b : S.V, ∀ a : Bits I × Bits J,
      S.completions I J b.val a = 2 ^ S.rank ∧ S.completions I J (S.star+b.val) a = 1 := by
  exact core S C Δ d hU hV hs fill d₂ d₃ h₂ h₃ ht

end

section

variable {X Y B W E P : Type} [Fintype X] [Fintype W] [Fintype P]
variable {S : System X Y B W} {H₂ : Bits Y →ₗ[F] Bits E} {I : Finset Y} {J : Finset W}
open SoficEntropy.System

theorem completion_count (ho : S.optimal I J) (h : LinearMap.ker H₂ = S.Z)
    (T : Finset P) (b : P → S.V) (a : P → Bits I × Bits J) :
    Nat.card {v // S.array H₂ I J T b v = records X E a} = 2^(S.rank * T.card) := by
  exact System.product_count ho h T b a

end

section

variable {V A C : Type} [Fintype V] [Fintype A] [Fintype C] [Nonempty A]

theorem class_repair (x : V → C) (y : V → A) (a b : Equiv.Perm V) (k : ℕ)
    (hx : expands x a b k) :
    ∃ f : C → A, mismatch (f ∘ x) y ≤ k * (disagreements y a b).card := by
  exact repair x y a b k hx

end

section

variable {V C : Type} [Fintype V] [Fintype C]

theorem separated_colours [Nonempty C] (x y : V → C) (a b : Equiv.Perm V)
    (k e m : ℕ) (hx : expands x a b k)
    (hh : ∀ c, (colour y c).card ≤ (colour x c).card + e)
    (hsize : e + k * (disagreements y a b).card ≤ m)
    (hgap : ∀ c d, c ≠ d → m < (colour x c).card →
      (colour x d).card + m < (colour x c).card ∨ (colour x c).card < (colour x d).card) :
    mismatch x y ≤ k * (disagreements y a b).card +
      (univ.filter fun v => (colour x (x v)).card ≤ m).card := by
  exact finite_recovery x y a b k e m hx hh hsize hgap

end

section

variable {C Ω : Type} [MeasurableSpace C] [MeasurableSpace Ω]

theorem coupling_recovery (μ : Measure Ω) [IsFiniteMeasure μ] [MeasurableEq C]
    (p : C → ℝ) (hp : Measurable p) (hinj : Function.Injective p)
    (h0 : ∀ c, 0 ≤ p c) (h1 : ∀ c, p c ≤ 1) (X Y : Ω → C)
    (hx : Measurable X) (hy : Measurable Y) (hs : μ.map X = μ.map Y)
    [NullSingletonClass (μ.map X)] (a b : ℝ≥0∞)
    (he : endpoints (μ.map X) (markedLaw μ p X X) a =
      endpoints (μ.map X) (markedLaw μ p X Y) b) : X =ᵐ[μ] Y := by
  exact rigidity μ p hp hinj h0 h1 X Y hx hy hs a b he

end

section

theorem prefix_entropy (s : ℕ → Stage) (names : (i : ℕ) → ℕ → Finset (s i).Name)
    (d D : ℝ) (hN : Tendsto (fun i => ((s i).sites : ℝ)) atTop atTop)
    (hr : Tendsto (fun i => ((s i).freeBits : ℝ) / (s i).sites) atTop (𝓝 d))
    (hD : ∀ᶠ i in atTop, (s i).checkCost D)
    (hl : ∀ m, ∀ᶠ i in atTop, (s i).enough (names i m))
    (hu : ∀ δ : ℝ, 0 < δ → ∃ m, ∀ᶠ i in atTop, (s i).recovers (names i m) δ) :
    lower (fun i => (s i).sites) (fun m i => (names i m).card) = ↑(d * Real.log 2) ∧
    upper (fun i => (s i).sites) (fun m i => (names i m).card) = ↑(d * Real.log 2) := by
  exact resolution_rate s names d D hN hr hD hl hu

end

end SoficEntropy
