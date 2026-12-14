module

public import AiMath.QuantumAECoarseBias

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

 theorem coarse_radius_scale {s : ℝ} (hs : 1≤s) :
    2*s^3*((1/2:ℝ)/(Nat.ceil s:ℝ)+1/(Nat.ceil s:ℝ)^2)≤3*s^2 := by
  have hs0 : 0<s := by linarith
  have ht : s≤(Nat.ceil s:ℝ) := Nat.le_ceil s
  have ht0 : (0:ℝ)<Nat.ceil s := hs0.trans_le ht
  have h1 : 1/(Nat.ceil s:ℝ)≤1/s := one_div_le_one_div_of_le hs0 ht
  have h2 : 1/(Nat.ceil s:ℝ)^2≤1/s^2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hs0)
      (by simpa only [pow_two] using mul_self_le_mul_self hs0.le ht)
  calc
    _ = s^3*(1/(Nat.ceil s:ℝ))+2*s^3*(1/(Nat.ceil s:ℝ)^2) := by ring
    _ ≤ s^3*(1/s)+2*s^3*(1/s^2) := add_le_add
      (mul_le_mul_of_nonneg_left h1 (by positivity))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = s^2+2*s := by field_simp [hs0.ne']
    _ ≤ 3*s^2 := by nlinarith

/-- Coarse bias estimation at cube-root query scale. The positive scale s is
abstract here; n=s³ avoids smuggling any rounding identity into the algorithm. -/
theorem coarse_bias_scale_readout {n : ℕ} (anchor : Fin n) (s : ℝ)
    (hs : 1≤s) (hn : (n:ℝ)=s^3) {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) :
    ∃ (X W : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Fintype W)
      (T : ℕ) (B : ReadoutAlgorithm n 2 W X T) (bias : X→ℝ),
      (T:ℝ)≤64*((Nat.ceil (9*Real.log (1/δ))+1:ℕ):ℝ)*(s+1) ∧
      (∀z,|bias z|≤n) ∧
      ∀x:Cube n,1-δ≤∑p,
        if |bias (B.readout p)-((n:ℝ)-2*(∑i:Fin n,if x i then (1:ℝ) else 0))|≤4*s^2 then
          Complex.normSq ((B.finalState x).ofLp p) else 0 := by
  classical
  have ht : 1≤Nat.ceil s := by
    have h := (Nat.le_ceil s)
    have h1 : (1:ℝ)≤Nat.ceil s := hs.trans h
    exact_mod_cast h1
  obtain ⟨X,W,hX,hD,hW,T,B,bias,hT,hbias,hmain⟩ :=
    coarse_bias_readout anchor (Nat.ceil s) ht hδ0 hδ1
  letI : Fintype X := hX
  letI : DecidableEq X := hD
  letI : Fintype W := hW
  refine ⟨X,W,hX,hD,hW,T,B,bias,?_,hbias,?_⟩
  · have hTR : (T:ℝ)≤64*(Nat.ceil s:ℝ)*((Nat.ceil (9*Real.log (1/δ))+1:ℕ):ℝ) := by
      exact_mod_cast hT
    have hceil : (Nat.ceil s:ℝ)≤s+1 := (Nat.ceil_lt_add_one (by linarith : 0≤s)).le
    have hc : (0:ℝ)≤((Nat.ceil (9*Real.log (1/δ))+1:ℕ):ℝ) := Nat.cast_nonneg _
    have hm := mul_le_mul_of_nonneg_right hceil
      (by positivity : 0≤64*((Nat.ceil (9*Real.log (1/δ))+1:ℕ):ℝ))
    nlinarith
  · intro x
    have hradius : 2*(n:ℝ)*((1/2:ℝ)/(Nat.ceil s:ℝ)+1/(Nat.ceil s:ℝ)^2)≤4*s^2 := by
      rw [hn]
      have hr:=coarse_radius_scale hs
      nlinarith [sq_nonneg s]
    apply (hmain x).trans
    apply Finset.sum_le_sum
    intro p hp
    by_cases h : |bias (B.readout p)-((n:ℝ)-2*(∑i:Fin n,if x i then (1:ℝ) else 0))|≤
      2*(n:ℝ)*((1/2:ℝ)/(Nat.ceil s:ℝ)+1/(Nat.ceil s:ℝ)^2)
    · simp only [h,h.trans hradius,ite_true]
      exact le_rfl
    · simp only [h,ite_false]
      split_ifs <;> simp [Complex.normSq_nonneg]

#print axioms coarse_radius_scale
#print axioms coarse_bias_scale_readout
end AiMath.Quantum
