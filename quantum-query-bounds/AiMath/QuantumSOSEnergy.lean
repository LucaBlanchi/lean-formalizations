module

public import AiMath.QuantumSOSDual

@[expose] public section

/-! Weighted finite-sample energy estimate for the §3 signing argument.
Existence of a signing with the required second moments is NOT assumed proved. -/
namespace AiMath.Quantum
open scoped BigOperators
variable {Ω : Type*} [Fintype Ω]

noncomputable def weightedMean (w X : Ω → ℝ) : ℝ := ∑ a, w a * X a

/-- Reverse L² inequality with no square roots: z has squared norm one and
r has squared norm at most gamma². Applies to any finite probability law. -/
theorem weighted_reverse_energy (w z r : Ω → ℝ) (g : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hg : 0 < g) (hg1 : g ≤ 1)
    (hz : weightedMean w (fun a => (z a)^2) = 1)
    (hr : weightedMean w (fun a => (r a)^2) ≤ g^2) :
    (1-g)^2 ≤ weightedMean w (fun a => (z a-r a)^2) := by
  have hsq : 0 ≤ weightedMean w (fun a => (r a-g*z a)^2) :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hw a) (sq_nonneg _))
  have hid : weightedMean w (fun a => (r a-g*z a)^2) =
      g*weightedMean w (fun a => (z a-r a)^2) +
      (1-g)*weightedMean w (fun a => (r a)^2) -
      g*(1-g)*weightedMean w (fun a => (z a)^2) := by
    simp only [weightedMean, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hid,hz] at hsq
  have hmul := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hg1)
  have hfinal : 0 ≤ g*(weightedMean w (fun a => (z a-r a)^2)-(1-g)^2) := by
    nlinarith
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hg).mp hfinal)

/-- If the finite sample z is a sign, its weighted second moment is one. -/
theorem weighted_sign_square (w z : Ω → ℝ) (hw : ∑ a, w a = 1)
    (hz : ∀ a, z a = 1 ∨ z a = -1) :
    weightedMean w (fun a => (z a)^2) = 1 := by
  have hpoint : ∀ a, (z a)^2 = 1 := by
    intro a
    rcases hz a with h | h <;> rw [h] <;> norm_num
  simpa only [weightedMean,hpoint,mul_one] using hw

variable {ι : Type*} [Fintype ι]

/-- Averaging the dual test over an actual finite distribution, then splitting
positive/negative coordinates. The per-coordinate energy bounds are explicit. -/
theorem weighted_dual_energy_bound (w : Ω → ℝ) (l : ι → ℝ)
    (p : Ω → ι → ℝ) (a g : ℝ)
    (hw : ∀ t, 0 ≤ w t)
    (hdual : ∀ t, 0 ≤ ∑ i, l i*(p t i)^2)
    (hneg : ∀ i, l i < 0 → a^2 ≤ weightedMean w (fun t => (p t i)^2))
    (hpos : ∀ i, 0 ≤ l i → weightedMean w (fun t => (p t i)^2) ≤ g^2) :
    (g^2+a^2)*negativeMass l ≤ g^2*absoluteMass l := by
  have hmean : 0 ≤ ∑ i, l i*weightedMean w (fun t => (p t i)^2) := by
    calc
      0 ≤ ∑ t, w t*(∑ i, l i*(p t i)^2) :=
        Finset.sum_nonneg (fun t _ => mul_nonneg (hw t) (hdual t))
      _ = ∑ i, l i*weightedMean w (fun t => (p t i)^2) := by
        simp only [weightedMean, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro t _
        ring
  have hpoint : ∀ i, l i*weightedMean w (fun t => (p t i)^2) ≤
      g^2*|l i|-(g^2+a^2)*max 0 (-l i) := by
    intro i
    by_cases h : l i < 0
    · have hmul := mul_le_mul_of_nonpos_left (hneg i h) h.le
      rw [abs_of_neg h, max_eq_right (neg_nonneg.mpr h.le)]
      nlinarith
    · have hi : 0 ≤ l i := le_of_not_gt h
      have hmul := mul_le_mul_of_nonneg_left (hpos i hi) hi
      rw [abs_of_nonneg hi, max_eq_left (neg_nonpos.mpr hi)]
      nlinarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  dsimp [negativeMass,absoluteMass]
  linarith

/-- The SOS mass estimate from a genuine signing distribution and its second
moments. Existence of this distribution (Gram–Schmidt Walk) remains separate. -/
theorem negativeMass_bound_of_signing (w : Ω → ℝ) (l : ι → ℝ)
    (z r p : Ω → ι → ℝ) (g : ℝ)
    (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hg : 0 < g) (hg1 : g ≤ 1) (hl1 : absoluteMass l = 1)
    (hzneg : ∀ i, l i < 0 → ∀ t, z t i = 1 ∨ z t i = -1)
    (hzpos : ∀ i, 0 ≤ l i → ∀ t, z t i = 0)
    (hrel : ∀ t i, p t i = z t i-r t i)
    (hr : ∀ i, weightedMean w (fun t => (r t i)^2) ≤ g^2)
    (hdual : ∀ t, 0 ≤ ∑ i, l i*(p t i)^2) :
    negativeMass l ≤ g^2/(g^2+(1-g)^2) := by
  have hneg : ∀ i, l i < 0 → (1-g)^2 ≤ weightedMean w (fun t => (p t i)^2) := by
    intro i hi
    have hs := weighted_sign_square w (fun t => z t i) hw1 (hzneg i hi)
    have he := weighted_reverse_energy w (fun t => z t i) (fun t => r t i)
      g hw hg hg1 hs (hr i)
    simpa only [hrel] using he
  have hpos : ∀ i, 0 ≤ l i → weightedMean w (fun t => (p t i)^2) ≤ g^2 := by
    intro i hi
    have heq : (fun t => (p t i)^2) = (fun t => (r t i)^2) := by
      funext t
      rw [hrel, hzpos i hi t, zero_sub, neg_sq]
    rw [heq]
    exact hr i
  have hb := weighted_dual_energy_bound w l p (1-g) g hw hdual hneg hpos
  rw [hl1,mul_one] at hb
  have hd : 0 < g^2+(1-g)^2 := by positivity
  apply (le_div_iff₀ hd).mpr
  nlinarith

#print axioms weighted_reverse_energy
#print axioms weighted_sign_square
#print axioms weighted_dual_energy_bound
#print axioms negativeMass_bound_of_signing
end AiMath.Quantum
