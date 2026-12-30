module

public import Proofs

@[expose] public section
namespace ChainLengths
open Real

/-- Sorting a shortest chain gives exactly the increasing-chain convention. -/
theorem increasing_minimum (n : ℕ) (hn : 0 < n) :
    IsLeast {r : ℕ | ∃ a : ℕ → ℕ, Chain a r ∧ (∀ i < r, a i < a (i+1)) ∧ a r = n}
      (length n) := by
  refine ⟨shortest_increasing hn,?_⟩
  rintro r ⟨a,h,_,e⟩
  exact Reaches.le ⟨a,h,e⟩

/-- The natural subtraction in stableLength is exact, and the infimum is attained. -/
theorem stable_minimum (n : ℕ) (hn : 0 < n) :
    (∃ h : ℕ, length (2^h*n) = stableLength n + h) ∧
    ∀ h : ℕ, stableLength n + h ≤ length (2^h*n) := by
  have hh (h : ℕ) := shift_lower (N:=0) hn h
  constructor
  · obtain ⟨h,he⟩ := stable_witness n
    exact ⟨h,by have := hh h;omega⟩
  intro h
  have lb : stableLength n ≤ length (2^h*n)-h := Nat.sInf_le ⟨h,rfl⟩
  have := hh h
  omega

/-- Theorem 8, including all shifts in the stable-length estimate. -/
theorem shell_counts :
    (∃ C : ℕ, 1 ≤ C ∧ ∀ N s : ℕ, 1 ≤ N → 1 ≤ s →
      count length N s ≤ count stableLength N s ∧ count stableLength N s ≤ (C*N)^s) ∧
    (∀ η : ℝ, 0 < η → η < 1 → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N s : ℕ, N₀ ≤ N → 1 ≤ s →
      (s:ℝ) ≤ (1-η)*N/logb 2 N → (c*N)^s ≤ (count length N s : ℝ)) := by
  obtain ⟨C,hC,h⟩ := upper_count
  exact ⟨⟨C,hC,fun N s hn hs => ⟨standard_le_stable N s,h N s hn hs⟩⟩,
    fun _ e e' => lower_count e e'⟩

/-- Logarithmic asymptotics of both counts, uniform in positive excess. -/
theorem logarithmic_asymptotics (ε : ℝ) (hp : 0 < ε) (hu : ε < 1) :
    ∃ N₀ : ℕ, ∀ N s : ℕ, N₀ ≤ N → 1 ≤ s →
      let m := min (s * logb 2 N) N
      (1-ε)*m ≤ logb 2 (count length N s) ∧
      logb 2 (count length N s) ≤ logb 2 (count stableLength N s) ∧
      logb 2 (count stableLength N s) ≤ (1+ε)*m := by
  exact uniform_counts hp hu

/-- Corollary 10, exceptional set and typical lengths with explicit constants. -/
theorem typical (N : ℕ) (hN : 2^513 ≤ N) :
    let x := logb 2 N
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ (2:ℝ)^((N:ℝ)-N/(4*x)) ∧
      ∀ n : ℕ, 2^N ≤ n → n < 2^(N+1) → n ∉ E →
        N + N/x - 228*N/x^2 ≤ (stableLength n:ℝ) ∧ stableLength n ≤ length n ∧
        (length n:ℝ) ≤ N + N/x + 10*N*logb 2 x/x^2 := by
  exact typical_lengths hN

/-- Corollary 10, support and counts of positive integers at exact length r. -/
theorem exact_distribution (f : ℕ → ℕ) (hf : f = length ∨ f = stableLength)
    (r : ℕ) (hr : 2^513 ≤ r) :
    (∀ n : ℕ, 0 < n → f n = r → n ≤ 2^r) ∧
    (let x := logb 2 r
     let d := logb 2 (exactCount f r) - (r - r/x)
     (-(10*r*logb 2 x/x^2)) ≤ d ∧ d ≤ 229*r/x^2) := by
  refine ⟨?_,exact_lengths hf hr⟩
  rintro n hn rfl
  exact size_length hf hn

/-- Section 2, both explicit construction bounds for any product. -/
theorem product_schedules (L : List (ℕ × ℕ × ℕ × ℕ)) (D : List ℕ) :
    let n := (L.map value).prod * (D.map (fun d => 2^d+1)).prod
    let m := (L.map bits).sum + D.sum
    let H := (L.map lag).sum
    let d := 4*L.length + D.length
    Reaches n (m+d+L.length) ∧ Reaches (2^H*n) (m+H+d) := by
  exact schedules L D

/-- Theorem 1. Every positive gain occurs at an odd number with explicit
bounds on the number and on the stable excess over its binary exponent. -/
theorem prescribed_gain (g : ℕ) (p : 0 < g) :
    ∃ n N : ℕ, Odd n ∧ 2^N ≤ n ∧ n < 2^(N+1) ∧ n ≤ 2^(2^(66000000*g)) ∧
      length n = stableLength n + g ∧ stableLength n ≤ N+2400000*g := by
  exact Gains.prescribed g p

open Filter

/-- Theorem 1. Lower rate for the maximum over odd numbers at every
sufficiently large real cutoff. -/
theorem maximum_gain :
    ∀ᶠ X : ℝ in atTop, ∃ n : ℕ, Odd n ∧ (n:ℝ) ≤ X ∧
      stableLength n + logb 2 (logb 2 X) / 132000000 ≤ (length n : ℝ) := by
  exact Gains.maximum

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
  exact Gains.persistent p u

/-- Section 3. The upper count matches Theorem 2 even if we only
prescribe an upper bound on the stable excess and a lower bound on n. -/
theorem odd_shell_upper (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, Odd n ∧ 2^N ≤ n ∧ stableLength n ≤ N+d) → S.card ≤ C*N^(d-1) := by
  exact Gains.upper_odd d

end ChainLengths
