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

namespace SoficEntropy.Permutations
open Function Finset Filter Equiv Topology MeasureTheory
open scoped Classical

section

variable {V : Type} [Fintype V]

theorem random_expansion {m : ℕ} (hm : m^4 ≤ Fintype.card V) :
    m * (failures V).card ≤ 9 * Fintype.card (Perm V)^2 := by
  exact tail hm

variable {Ω : Type} [Fintype Ω]
variable {I : Type} [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]

theorem fix_permutations (f : ∀ i, Ω → Perm (U i) × Perm (U i))
    (hu : ∀ i p, (univ.filter fun x => f i x = p).card * Fintype.card (Perm (U i))^2 =
      Fintype.card Ω)
    (hm : ∀ i, (18 * Fintype.card I + 1)^4 ≤ Fintype.card (U i))
    (loss : Ω → ℝ) (hl : ∀ x, 0 ≤ loss x) (δ : ℝ) (hδ : 0 < δ)
    (he : 2 * ∑ x, loss x < δ * Fintype.card Ω) :
    ∃ x, loss x < δ ∧ ∀ i, expands (fun _ => ()) (f i x).1 (f i x).2 256 ∧
      ∀ v w, Relation.ReflTransGen (fun r s => s = (f i x).1 r ∨ s = (f i x).2 r) v w := by
  obtain ⟨x,hx,h⟩ := select f hu hm loss hl δ hδ he
  exact ⟨x,hx,fun i => ⟨h i,reachable (h i)⟩⟩

end

section

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [NormalSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [μ.WeaklyRegular] {T U : X → X}

theorem limit_gap {V : ℕ → Type} [∀ i, Fintype (V i)]
    (a b : ∀ i, Equiv.Perm (V i)) (x : ∀ i, V i → X)
    (hT : MeasurePreserving T μ μ) (hU : MeasurePreserving U μ μ)
    (ct : Continuous T) (cu : Continuous U)
    (ht : ∀ i v, x i (a i v) = T (x i v)) (hu : ∀ i v, x i (b i v) = U (x i v))
    (he : ∀ᶠ i in atTop, expands (fun _ => ()) (a i) (b i) 256)
    (hw : ∀ f : C(X,ℝ), Tendsto (fun i => av (fun v => f (x i v))) atTop
      (𝓝 (∫ y, f y ∂μ)))
    (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 - (inner ℝ f (embed μ 1)) ^ 2 ≤ 1048576 *
      (‖f - shift hT f‖ ^ 2 + ‖f - shift hU f‖ ^ 2) := by
  exact spectral a b x hT hU ct cu ht hu he hw f

end

namespace Names

variable {G A : Type} [Group G] {B : ℕ → Type} [∀ p, Fintype (B p)]
    {V : Type} [Fintype V] {π : ∀ p : ℕ, A → B p} {d : (G → A) → (G → A) → ℝ}
    {μ : Set (G → A) → ℝ}

variable {W : ℕ → Type} [∀ i, Fintype (W i)] (σ : ∀ i, G →* Perm (W i))

variable [∀ i, Nonempty (W i)] [TopologicalSpace A] [CompactSpace A]

theorem counting_names
    (hn : ∀ p q, p ≤ q → ∀ x y, π q x = π q y → π p x = π p y)
    (hs : ∀ x y, (∀ p, π p x = π p y) → x = y)
    (hc : ∀ p, IsClopen {z : A × A | π p z.1 = π p z.2})
    (hd : Continuous (fun z : (G → A) × (G → A) => d z.1 z.2))
    (h0 : ∀ x, d x x = 0) (hp : ∀ x y, x ≠ y → 0 < d x y) :
    entropy π d μ σ = exactRate π μ σ := by
  exact formula (uniformity hn hs hc hd h0 hp) σ

theorem full_rate
    (hn : ∀ p q, p ≤ q → ∀ x y, π q x = π q y → π p x = π p y)
    (hs : ∀ x y, (∀ p, π p x = π p y) → x = y)
    (hc : ∀ p, IsClopen {z : A × A | π p z.1 = π p z.2})
    (hd : Continuous (fun z : (G → A) × (G → A) => d z.1 z.2))
    (h0 : ∀ x, d x x = 0) (hp : ∀ x y, x ≠ y → 0 < d x y)
    (r : ℕ → ℝ) (hh : ∀ p, Counts π μ σ p (r p)) :
    entropy π d μ σ = ⨆ p, ((r p * Real.log 2 : ℝ) : EReal) := by
  exact rate_formula σ (uniformity hn hs hc hd h0 hp) r hh

end Names
end SoficEntropy.Permutations

namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical
namespace Names
open MeasureTheory Topology
variable {G A : Type} {B : ℕ → Type} {π : ∀ p : ℕ, A → B p}
  [TopologicalSpace A]

variable [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace (G → A)]
variable [∀ p, Fintype (B p)]
theorem weak_tests {I : Type*} (l : Filter I)
    (μ : Measure (G → A)) [IsProbabilityMeasure μ]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (φ : ∀ i, W i → G → A)
    (hn : ∀ p q, p ≤ q → ∀ x y, π q x = π q y → π p x = π p y)
    (hs : ∀ x y, (∀ p, π p x = π p y) → x = y)
    (hc : ∀ p, IsClopen {z : A × A | π p z.1 = π p z.2}) :
    (∀ f : C(G → A,ℝ), Tendsto (fun i => ∫ x, f x ∂empirical (φ i)) l (𝓝 (∫ x, f x ∂μ))) ↔
      ∀ t : Test G, ∀ᶠ i in l, Good π μ.real t (φ i) := by
  exact good_limit l μ φ hn hs hc

end Names
end SoficEntropy.Permutations
