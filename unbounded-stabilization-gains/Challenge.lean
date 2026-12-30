module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Ordinary addition chains. The indexing starts at zero. -/
@[expose] public section
namespace ChainLengths

def Chain (a : ℕ → ℕ) (r : ℕ) : Prop :=
  a 0 = 1 ∧ ∀ i < r, ∃ j ≤ i, ∃ k ≤ i, a (i + 1) = a j + a k

def Reaches (n r : ℕ) : Prop := ∃ a : ℕ → ℕ, Chain a r ∧ a r = n

noncomputable def length (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, Reaches n r then Nat.find h else 0

noncomputable def stableLength (n : ℕ) : ℕ :=
  sInf (Set.range fun h : ℕ => length (2^h*n) - h)

noncomputable def count (f : ℕ → ℕ) (N s : ℕ) : ℕ :=
  ((Finset.Ico (2^N) (2^(N+1))).filter fun n => f n ≤ N+s).card

/-- For either length, every positive integer of length r is at most 2^r. -/
noncomputable def exactCount (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  ((Finset.Icc 1 (2^r)).filter fun n => f n = r).card

open Real

/-- Sorting a shortest chain gives exactly the increasing-chain convention. -/
theorem increasing_minimum (n : ℕ) (hn : 0 < n) :
    IsLeast {r : ℕ | ∃ a : ℕ → ℕ, Chain a r ∧ (∀ i < r, a i < a (i+1)) ∧ a r = n}
      (length n) := by sorry

/-- The natural subtraction in stableLength is exact, and the infimum is attained. -/
theorem stable_minimum (n : ℕ) (hn : 0 < n) :
    (∃ h : ℕ, length (2^h*n) = stableLength n + h) ∧
    ∀ h : ℕ, stableLength n + h ≤ length (2^h*n) := by sorry

/-- Theorem 8, including all shifts in the stable-length estimate. -/
theorem shell_counts :
    (∃ C : ℕ, 1 ≤ C ∧ ∀ N s : ℕ, 1 ≤ N → 1 ≤ s →
      count length N s ≤ count stableLength N s ∧ count stableLength N s ≤ (C*N)^s) ∧
    (∀ η : ℝ, 0 < η → η < 1 → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N s : ℕ, N₀ ≤ N → 1 ≤ s →
      (s:ℝ) ≤ (1-η)*N/logb 2 N → (c*N)^s ≤ (count length N s : ℝ)) := by sorry

/-- Logarithmic asymptotics of both counts, uniform in positive excess. -/
theorem logarithmic_asymptotics (ε : ℝ) (hp : 0 < ε) (hu : ε < 1) :
    ∃ N₀ : ℕ, ∀ N s : ℕ, N₀ ≤ N → 1 ≤ s →
      let m := min (s * logb 2 N) N
      (1-ε)*m ≤ logb 2 (count length N s) ∧
      logb 2 (count length N s) ≤ logb 2 (count stableLength N s) ∧
      logb 2 (count stableLength N s) ≤ (1+ε)*m := by sorry

/-- Corollary 10, exceptional set and typical lengths with explicit constants. -/
theorem typical (N : ℕ) (hN : 2^513 ≤ N) :
    let x := logb 2 N
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ (2:ℝ)^((N:ℝ)-N/(4*x)) ∧
      ∀ n : ℕ, 2^N ≤ n → n < 2^(N+1) → n ∉ E →
        N + N/x - 228*N/x^2 ≤ (stableLength n:ℝ) ∧ stableLength n ≤ length n ∧
        (length n:ℝ) ≤ N + N/x + 10*N*logb 2 x/x^2 := by sorry

/-- Corollary 10, support and counts of positive integers at exact length r. -/
theorem exact_distribution (f : ℕ → ℕ) (hf : f = length ∨ f = stableLength)
    (r : ℕ) (hr : 2^513 ≤ r) :
    (∀ n : ℕ, 0 < n → f n = r → n ≤ 2^r) ∧
    (let x := logb 2 r
     let d := logb 2 (exactCount f r) - (r - r/x)
     (-(10*r*logb 2 x/x^2)) ≤ d ∧ d ≤ 229*r/x^2) := by sorry

/-- In terms of the manuscript's p,q,r,t take P=p−1, Q=q−1,
R=r−p−q+1, T=t−q−r+1. -/
def factor (P Q R T : ℕ) : ℕ :=
  let c := 2^P+1
  2^(P+T)*(2^Q*(2^R*(2^Q*(c+2^P)+c)+1)+1)+c

def value (x : ℕ × ℕ × ℕ × ℕ) := factor x.1 x.2.1 x.2.2.1 x.2.2.2
def bits (x : ℕ × ℕ × ℕ × ℕ) := 2*x.1+2*x.2.1+x.2.2.1+x.2.2.2+1
def lag (x : ℕ × ℕ × ℕ × ℕ) := x.2.1+x.2.2.1

/-- Section 2, both explicit construction bounds for any product. -/
theorem product_schedules (L : List (ℕ × ℕ × ℕ × ℕ)) (D : List ℕ) :
    let n := (L.map value).prod * (D.map (fun d => 2^d+1)).prod
    let m := (L.map bits).sum + D.sum
    let H := (L.map lag).sum
    let d := 4*L.length + D.length
    Reaches n (m+d+L.length) ∧ Reaches (2^H*n) (m+H+d) := by
  sorry

/-- Theorem 1. Every positive gain occurs at an odd number with explicit
bounds on the number and on the stable excess over its binary exponent. -/
theorem prescribed_gain (g : ℕ) (p : 0 < g) :
    ∃ n N : ℕ, Odd n ∧ 2^N ≤ n ∧ n < 2^(N+1) ∧ n ≤ 2^(2^(66000000*g)) ∧
      length n = stableLength n + g ∧ stableLength n ≤ N+2400000*g := by
  sorry

open Filter

/-- Theorem 1. Lower rate for the maximum over odd numbers at every
sufficiently large real cutoff. -/
theorem maximum_gain :
    ∀ᶠ X : ℝ in atTop, ∃ n : ℕ, Odd n ∧ (n:ℝ) ≤ X ∧
      stableLength n + logb 2 (logb 2 X) / 132000000 ≤ (length n : ℝ) := by
  sorry

/-- Theorem 2. At every sufficiently large fixed excess and on each
sufficiently large shell, many odd examples retain a linear gain
through every early shift. Their first minimizing shift lies below N. -/
theorem persistent_gain (η : ℝ) (p : 0 < η) (u : η < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, C*(N:ℝ)^(d-1) ≤ S.card ∧
    ∀ n ∈ S, Odd n ∧ 2^N ≤ n ∧ n < 2^(N+1) ∧ stableLength n = N+d ∧
      (∀ h : ℕ, (h:ℝ) ≤ (1-η)*N →
        (stableLength (2^h*n):ℝ) + c*d ≤ (length (2^h*n):ℝ)) ∧
      ∃ j : ℕ, (1-η)*N < (j:ℝ) ∧ j < N ∧
        IsLeast {i : ℕ | length (2^i*n) = stableLength n + i} j := by
  sorry

/-- Section 3. The upper count matches Theorem 2 even if we only
prescribe an upper bound on the stable excess and a lower bound on n. -/
theorem odd_shell_upper (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, Odd n ∧ 2^N ≤ n ∧ stableLength n ≤ N+d) → S.card ≤ C*N^(d-1) := by
  sorry

end ChainLengths
