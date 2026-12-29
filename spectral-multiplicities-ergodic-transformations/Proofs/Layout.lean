module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical Finset

variable {k : ℕ}

def grid (V : Fin k → Fin k → ℝ) : ℝ :=
  (∑ i, ∑ j, V i j) / ((k : ℝ)^2)

def layout (a : ℝ) (i j : Fin k) :=
  (if i = j then a / k else 0) + (1-a) / ((k : ℝ)^2)

def mix (A V : Fin k → Fin k → ℝ) := ∑ i, ∑ j, A i j * V i j

lemma exact_layout {a p : ℝ} {V : Fin k → Fin k → ℝ}
    (hk : 0 < k) (hd : ∀ i, V i i = p) :
    mix (layout a) V = a * p + (1-a) * grid V := by
  have he (i j : Fin k) : layout a i j * V i j =
      (if i = j then a/k * p else 0) + ((1-a) / (k : ℝ)^2) * V i j := by
    rw [layout, add_mul]
    by_cases h : i = j
    · subst j; simp [hd]
    · simp [h]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [mix, he, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, grid]
  field_simp

lemma approx_layout {a η p : ℝ} {A V : Fin k → Fin k → ℝ}
    (hk : 0 < k) (hd : ∀ i, V i i = p) (hv : ∀ i j, |V i j| ≤ 1)
    (ha : ∀ i j, |A i j - layout a i j| ≤ η / ((k : ℝ)^2)) :
    |mix A V - (a*p + (1-a) * grid V)| ≤ η := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← exact_layout hk hd, mix, mix, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin k, ∑ _ : Fin k, η / (k : ℝ)^2 := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun i _ => ?_
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun j _ => ?_
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hv i j)).trans (ha i j)
    _ = _ := by simp; field_simp

lemma grid_interval {V : Fin k → Fin k → ℝ} (hk : 0 < k)
    (hv : ∀ i j, V i j ∈ Set.Icc (0 : ℝ) 1) : grid V ∈ Set.Icc (0 : ℝ) 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => (hv i j).1) (sq_nonneg _)
  · apply (div_le_iff₀ (sq_pos_of_pos hk')).mpr
    calc
      _ ≤ ∑ _ : Fin k, ∑ _ : Fin k, (1 : ℝ) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => (hv i j).2
      _ = _ := by simp [sq]

/-- At most one time in each row can be in the bad interval. -/
lemma unique_exception {M l : ℤ} (hl : 2*M < l) (n : ℤ) (i j j' : Fin k)
    (h : |n + l * ((i.val : ℤ) - j.val)| ≤ M)
    (h' : |n + l * ((i.val : ℤ) - j'.val)| ≤ M) : j = j' := by
  obtain ⟨ha,hb⟩ := abs_le.mp h
  obtain ⟨hc,hd⟩ := abs_le.mp h'
  apply Fin.ext
  rcases lt_trichotomy j.val j'.val with h | h | h
  · have hh : (j.val : ℤ)+1 ≤ j'.val := by omega
    nlinarith
  · exact h
  · have hh : (j'.val : ℤ)+1 ≤ j.val := by omega
    nlinarith

lemma row_estimate {η : ℝ} (hη : 0 ≤ η) (f : Fin k → ℝ) (hf : ∀ j, |f j| ≤ 1)
    (h : ∀ j j', η < |f j| → η < |f j'| → j = j') :
    |∑ j, f j| ≤ k * η + 1 := by
  apply (abs_sum_le_sum_abs _ _).trans
  by_cases hu : ∃ j, η < |f j|
  · obtain ⟨j, hj⟩ := hu
    calc
      _ ≤ ∑ t : Fin k, (η + if j = t then (1 : ℝ) else 0) := by
        apply sum_le_sum
        intro t _
        split
        · exact (hf t).trans (le_add_of_nonneg_left hη)
        · next hne => rw [add_zero]; exact le_of_not_gt fun he => hne (h _ _ hj he)
      _ = _ := by simp [sum_add_distrib]
  · push Not at hu
    exact (sum_le_sum (s := univ) (fun j _ => hu j)).trans (by simp)

theorem progression_proof (hk : 0 < k) (C : ℤ → ℝ) (z η : ℝ) (hη : 0 ≤ η)
    (hb : ∀ n, |C n - z| ≤ 1) {M l : ℤ} (hl : 2*M < l)
    (hm : ∀ n, M < |n| → |C n - z| ≤ η) (n : ℤ) :
    |grid (k := k) (fun i j => C (n + l * ((i.val : ℤ)-j.val))) - z| ≤ η + 1 / k := by
  let V (i j : Fin k) := C (n + l * ((i.val : ℤ)-j.val))
  have hr (i : Fin k) : |∑ j, (V i j-z)| ≤ k * η + 1 := by
    apply row_estimate hη _ (fun j => hb _)
    intro j j' hj hj'
    exact unique_exception hl n i j j' (le_of_not_gt fun he => hj.not_ge (hm _ he))
      (le_of_not_gt fun he => hj'.not_ge (hm _ he))
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht : |∑ i, ∑ j, (V i j-z)| ≤ ∑ _ : Fin k, (k * η + 1) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hr i)
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  change |grid V - z| ≤ _
  rw [grid, div_sub' (by positivity), abs_div, abs_of_pos (sq_pos_of_pos hk'),
    div_le_iff₀ (sq_pos_of_pos hk')]
  convert ht using 1
  · congr 2; ring
  · field_simp

def diagonalWeight (m k : ℕ) (n : ℤ) := max (1 - (m : ℝ) * |(n : ℝ)| / k) 0

/-- Both branches of the uniform estimate in §3. Only the diagonal correlation
p needs to approximate the target t on the short window; the grid average
uses the torus estimate or the separated arithmetic progression. -/
theorem layout_proof {m : ℕ} (hk : 0 < k) {N η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hN : m * N / (k : ℝ) ≤ η) {z : ℝ} (t p : ℤ → ℝ)
    (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1) (ht' : ∀ n : ℤ, N < |(n : ℝ)| → |t n-z| ≤ δ+η)
    (hp : ∀ n : ℤ, m * |(n : ℝ)| ≤ k → |p n - t n| ≤ η)
    (A V : ℤ → Fin k → Fin k → ℝ)
    (hv : ∀ n i j, V n i j ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ n i, V n i i = p n)
    (hg : ∀ n, |grid (V n) - z| ≤ 2*η)
    (ha : ∀ n i j, |A n i j - layout (diagonalWeight m k n) i j| ≤ η / ((k : ℝ)^2)) :
    ∀ n, |mix (A n) (V n) - t n| ≤ δ + 4*η := by
  intro n
  let a := diagonalWeight m k n
  let d := grid (V n)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ha0 : 0 ≤ a := le_max_right _ _
  have ha1 : a ≤ 1 := max_le (sub_le_self _ (by positivity)) zero_le_one
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha1
  have hs : |a * p n + (1-a)*d - t n| ≤ δ + 3*η := by
    have hh : a * p n + (1-a)*d - t n = a * (p n - t n) + (1-a)*(d-t n) := by ring
    rw [hh]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb]
    have h₁ : a * |p n - t n| ≤ a * η := by
      by_cases hw : m * |(n : ℝ)| ≤ k
      · exact mul_le_mul_of_nonneg_left (hp n hw) ha0
      · have hz : a = 0 := max_eq_right (sub_nonpos.mpr
          ((one_le_div hk').mpr (le_of_not_ge hw)))
        rw [hz, zero_mul, zero_mul]
    by_cases hshort : |(n : ℝ)| ≤ N
    · have hsmall : 1-a ≤ η := by
        have hwt : (m : ℝ)*|(n : ℝ)|/k ≤ η :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg _))
            hk'.le).trans hN
        have hwt' : 1 - (m : ℝ)*|(n : ℝ)|/k ≤ a := le_max_left _ _
        linarith
      have hh' : d ∈ Set.Icc (0 : ℝ) 1 := grid_interval hk (hv n)
      have hd' : |d-t n| ≤ 1 := abs_le.mpr
        ⟨by linarith [hh'.1, (ht n).2], by linarith [hh'.2, (ht n).1]⟩
      have : (1-a) * |d - t n| ≤ η := (mul_le_of_le_one_right hb hd').trans hsmall
      linarith [mul_le_of_le_one_left hη ha1]
    · have he : |d-t n| ≤ δ + 3*η := by
        apply (abs_sub_le _ z _).trans
        rw [abs_sub_comm z]
        have := ht' n (lt_of_not_ge hshort)
        have hdz : |d-z| ≤ 2*η := hg n
        linarith
      have h₂ := mul_le_mul_of_nonneg_left he hb
      nlinarith
  have hu := approx_layout hk (hd n) (fun i j => by
    rw [abs_of_nonneg (hv n i j).1]; exact (hv n i j).2) (ha n)
  apply (abs_sub_le _ (a*p n + (1-a)*d) _).trans
  exact (add_le_add hu hs).trans_eq (by ring)

end SpectralMultiplicity
