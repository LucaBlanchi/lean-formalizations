module

public import AiMath.QuantumHammingArcsinBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option maxHeartbeats 600000
namespace AiMath.Quantum.Hamming
noncomputable section

theorem relative_amplitude_estimate {c β βhat η : ℝ} (hc : 0<c)
    (hhat : c≤βhat) (hη : 0≤η) (hclose : |β-βhat|≤η) :
    |β/βhat-1|≤η/c := by
  have hh : 0<βhat := lt_of_lt_of_le hc hhat
  have he : β/βhat-1=(β-βhat)/βhat := by field_simp [hh.ne'] <;> ring
  rw [he,abs_div,abs_of_pos hh]
  calc
    _ ≤ η/βhat := div_le_div_of_nonneg_right hclose hh.le
    _ ≤ η/c := div_le_div_of_nonneg_left hη hc hhat

/-- The actual amplified angle is close to pi/2. The center condition is
later instantiated by an odd amplification count and theta0=pi/(2N). -/
theorem matched_amplification_phase {N c s β βhat η : ℝ}
    (hN : 0<N) (hc : 0<c) (hc1 : c≤1) (hs : 0≤s) (hsC : s≤c/2)
    (hhat : c≤βhat) (hη : 0≤η) (hηC : η≤c/4) (hclose : |β-βhat|≤η)
    (hcenter : N*Real.arcsin s=Real.pi/2) (hNs : N*s≤Real.pi/2) :
    |N*Real.arcsin (s*β/βhat)-Real.pi/2|≤Real.pi*(η/c) := by
  have hh : 0<βhat := lt_of_lt_of_le hc hhat
  have hratio := relative_amplitude_estimate hc hhat hη hclose
  have hquarter : η/c≤(1/4:ℝ) := (div_le_iff₀ hc).2 (by linarith)
  obtain ⟨hl,hu⟩ := abs_le.mp hratio
  have hr0 : (3/4:ℝ)≤β/βhat := by linarith
  have hr1 : β/βhat≤(5/4:ℝ) := by linarith
  have hsHalf : s≤(1/2:ℝ) := by linarith
  have hz0 : 0≤s*β/βhat := by
    rw [mul_div_assoc]
    exact mul_nonneg hs (by linarith)
  have hz1 : s*β/βhat≤(3/4:ℝ) := by
    rw [mul_div_assoc]
    have hp := mul_le_mul hsHalf hr1 (show 0≤β/βhat by linarith) (by norm_num : (0:ℝ)≤1/2)
    linarith
  have hLip := arcsin_lipschitz_inner (u:=s*β/βhat) (v:=s)
    ⟨hz0,hz1⟩ ⟨hs,by linarith⟩
  have hdiff : |s*β/βhat-s|≤s*(η/c) := by
    have he : s*β/βhat-s=s*(β/βhat-1) := by ring
    rw [he,abs_mul,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left hratio hs
  have hphase : |N*Real.arcsin (s*β/βhat)-Real.pi/2|=
      N*|Real.arcsin (s*β/βhat)-Real.arcsin s| := by
    rw [← hcenter,← mul_sub,abs_mul,abs_of_pos hN]
  rw [hphase]
  calc
    _ ≤ N*(2*(s*(η/c))) :=
      mul_le_mul_of_nonneg_left (le_trans hLip (mul_le_mul_of_nonneg_left hdiff (by norm_num))) hN.le
    _ = 2*(N*s)*(η/c) := by ring
    _ ≤ Real.pi*(η/c) := by
      have hm := mul_le_mul_of_nonneg_right hNs (div_nonneg hη hc.le)
      nlinarith

/-- The accepted real amplitude has a quadratic, not linear, deficit. -/
theorem matched_amplification_deficit {N c s β βhat η : ℝ}
    (hN : 0<N) (hc : 0<c) (hc1 : c≤1) (hs : 0≤s) (hsC : s≤c/2)
    (hhat : c≤βhat) (hη : 0≤η) (hηC : η≤c/4) (hclose : |β-βhat|≤η)
    (hcenter : N*Real.arcsin s=Real.pi/2) (hNs : N*s≤Real.pi/2) :
    let a := Real.sin (N*Real.arcsin (s*β/βhat))
    0<a ∧ a≤1 ∧ 1-a≤(Real.pi^2/(2*c^2))*η^2 := by
  dsimp only
  let θ := N*Real.arcsin (s*β/βhat)-Real.pi/2
  have hphase := matched_amplification_phase hN hc hc1 hs hsC hhat hη hηC hclose hcenter hNs
  change |θ|≤Real.pi*(η/c) at hphase
  have hquarter : η/c≤(1/4:ℝ) := (div_le_iff₀ hc).2 (by linarith)
  have hθ : |θ|≤Real.pi/4 := by
    have hh := mul_le_mul_of_nonneg_left hquarter Real.pi_pos.le
    linarith
  have hsin : Real.sin (N*Real.arcsin (s*β/βhat))=Real.cos θ := by
    have he : N*Real.arcsin (s*β/βhat)=θ+Real.pi/2 := by dsimp [θ]; ring
    rw [he,Real.sin_add_pi_div_two]
  have hpos : 0<Real.cos θ := by
    apply Real.cos_pos_of_mem_Ioo
    obtain ⟨hl,hu⟩ := abs_le.mp hθ
    constructor <;> linarith [Real.pi_pos]
  refine ⟨by rw [hsin]; exact hpos,Real.sin_le_one _,?_⟩
  have hsq := (sq_le_sq₀ (abs_nonneg θ) (mul_nonneg Real.pi_pos.le (div_nonneg hη hc.le))).2 hphase
  rw [sq_abs] at hsq
  calc
    _ ≤ θ^2/2 := by
      rw [hsin]
      have h := Real.one_sub_sq_div_two_le_cos (x:=θ)
      linarith
    _ ≤ (Real.pi*(η/c))^2/2 := div_le_div_of_nonneg_right hsq (by norm_num)
    _ = _ := by field_simp [hc.ne'] <;> ring

#print axioms relative_amplitude_estimate
#print axioms matched_amplification_phase
#print axioms matched_amplification_deficit
end
end AiMath.Quantum.Hamming
