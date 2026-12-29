module

public import Proofs.Mantissa
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A sum correction on the output scale is either negligible or large. -/
@[expose] public noncomputable section
namespace AMC
open Filter Set Topology

lemma generic_near {τ : ℝ} (gen : Generic τ)
    {B : ℕ} {v : ℕ → Fin B → ℝ} {w : Fin B → ℝ}
    (hv : ∀ t, Tendsto (fun n => v n t) atTop (𝓝 (w t))) (L : ℝ) :
    ∃ N I : ℕ, ∀ n ≥ N, ∀ i ≥ I, ∀ a b, NaturalScale (w a) → NaturalScale (w b) →
      ∀ p q : ℕ, |v n a - (v n b/2^p + τ / 2^q)| ≤ (L+i)/2^i →
        w a = w b / 2^p ∨ w a = 0 := by
  have he : Tendsto (fun z : ℕ × ℕ => (L+z.2)/(2:ℝ)^z.2) atTop (𝓝 0) := by
    have hz : Tendsto (fun i : ℕ => (i:ℝ)/2^i) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
    simpa [add_div,Function.comp_def] using
      (vanishing (tendsto_const_nhds (x:=L)) (along_snd (α:=ℕ))).add (hz.comp along_snd)
  have h : ∀ᶠ z : ℕ × ℕ in atTop, ∀ a b, NaturalScale (w a) → NaturalScale (w b) →
      ∀ p q : ℕ, |v z.1 a - (v z.1 b/2^p + τ / 2^q)| ≤ (L+z.2)/2^z.2 →
        w a = w b / 2^p ∨ w a = 0 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases h : NaturalScale (w a) ∧ NaturalScale (w b)
    · filter_upwards [near_two ((hv a).comp along_fst) ((hv b).comp along_fst) he gen h.1 h.2]
        with z hz _ _
      exact hz
    exact Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁,h₂⟩).elim
  obtain ⟨⟨N,I⟩,hh⟩ := eventually_atTop.mp h
  exact ⟨N,I,fun n hn i hi => hh (n,i) ⟨hn,hi⟩⟩

lemma eliminate_resonance {τ : ℝ} (gen : Generic τ)
    {B : ℕ} {v : ℕ → Fin B → ℝ} {w : Fin B → ℝ}
    (hv : ∀ t, Tendsto (fun n => v n t) atTop (𝓝 (w t)))
    (ε M : ℝ) (hp : 0 < ε) (hm : 0 < M) :
    ∃ N K : ℕ, ∀ n ≥ N, ∀ s r : ℕ, r = ⌊τ*2^s⌋₊ →
    ∀ a : ℕ → ℕ, Chain a r → ∀ i j k, i+K ≤ r → j < i → k < i →
    ∀ z l, v n z = scale a i → v n l = scale a k →
    NaturalScale (w z) → NaturalScale (w l) →
    lg (a i) ≤ w z * 2^i + M → w l * 2^k ≤ lg (a k) →
    a i = a j + a k → a k ≤ a j →
    (lg (a i)-lg (a j)) * 2^(r-i) ≤ M →
    (lg (a i)-lg (a j)) * 2^(r-i) < ε := by
  obtain ⟨L,hL,ratio⟩ := ratio_estimate ε M hp hm
  obtain ⟨N,I,near⟩ := generic_near gen hv (L+1)
  obtain ⟨K,hK⟩ := exists_nat_gt ((2:ℝ)^I + M + L+L+2)
  refine ⟨N,K,?_⟩
  intro n hn s r er a ha i j k hi hj hk z l ez el nz nl up low e hle hu
  by_contra! h
  have ir : i ≤ r := by omega
  have ge : (2:ℝ)^I + M + L+L+2 < ((r-i:ℕ):ℝ) := hK.trans_le (by exact_mod_cast show K ≤ r-i by omega)
  rw [e] at h hu
  have hi' := ratio _ _ _ (ha.pos (hk.le.trans ir)) hle h hu
  rw [← e] at hi'
  have gap := abs_le.mp hi'
  have sz : lg (a i) ≤ 2^i :=
    (div_le_iff₀ (by positivity : 0 < (2:ℝ)^i)).mp (ha.unit ir).2 |>.trans (by rw [one_mul])
  have nk := lg_nonneg (ha.pos (hk.le.trans ir))
  have g : w l * 2^k < w z * 2^i := by linarith [show 0 < (2:ℝ)^I by positivity]
  have gt : 0 < w z * 2^i := by linarith [show 0 < (2:ℝ)^I by positivity]
  have ii : I ≤ i := by
    by_contra! hlt
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlt.le]
  have base := gen.1
  have rl : (r:ℝ) ≤ τ*2^s := by rw [er];exact Nat.floor_le (by positivity)
  have ru : τ*2^s < (r:ℝ)+1 := by rw [er]; exact Nat.lt_floor_add_one _
  have sub : ((r-i:ℕ):ℝ) = (r:ℝ) - i := Nat.cast_sub ir
  have si : s ≤ i := by
    by_contra! hlt
    have p : (2:ℝ)^i ≤ 2^s := pow_le_pow_right₀ (by norm_num) hlt.le
    have l : (i:ℝ) ≤ 2^i := by exact_mod_cast (Nat.lt_two_pow_self (n:=i)).le
    have q : L+1 ≤ 2*2^i := by linarith [show 0 < (2:ℝ)^I by positivity]
    have p' : 2* (2:ℝ)^i ≤ 2^s := by
      rw [mul_comm,← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) hlt
    linarith [mul_lt_mul_of_pos_right base (by positivity : 0 < (2:ℝ)^s)]
  have he : |v n z - (v n l/2^(i-k) + τ / 2^(i-s))| ≤ (L+1+i)/2^i := by
    rw [ez,el,scale,scale,scale_eq hk.le,show τ / 2^(i-s) = τ*2^s / 2^i by
      apply (eq_div_iff (by positivity)).mpr;exact unscale si,←add_div,←sub_div,abs_div,
      abs_of_pos (by positivity : 0 < (2:ℝ)^i)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) i]⟩)
      (by positivity)
  rcases near n hn i ii z l nz nl _ _ he with eq|eq
  · rw [eq,unscale hk.le] at g
    exact (lt_irrefl _ g)
  rw [eq,zero_mul] at gt
  exact lt_irrefl _ gt

end AMC
