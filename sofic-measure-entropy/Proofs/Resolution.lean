module

public import Proofs.Count
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Filter Topology

/-- An injective description by proposed colours and variables satisfying
a fixed affine system up to a total of δ errors per site. -/
def compressed (N n r : ℕ) (D δ : ℝ) : Prop :=
  ∃ (V W A M : Type) (_ : Fintype V) (_ : Fintype W) (_ : Fintype A)
    (_ : AddCommGroup M) (_ : Module F M) (_ : Finite M)
    (L : M →ₗ[F] Bits W) (x : V → A) (b : Bits W)
    (s : Finset ((V → A) × M)) (j k : ℕ),
      Fintype.card V = N ∧ s.card = n ∧ Module.finrank F (LinearMap.ker L) = r ∧
      (N : ℝ) * Fintype.card A + (Fintype.card W : ℝ) * 2 ≤ D * N ∧
      (j:ℝ) + k ≤ δ * N ∧ ∀ a ∈ s, mismatch x a.1 ≤ j ∧ mismatch b (L a.2) ≤ k

def rate (N n : ℕ) : EReal :=
  if n=0 then ⊥ else ↑(Real.log n / N)

/-- Window size is the first index. A fixed resolution is implicit. -/
def upper (N : ℕ → ℕ) (n : ℕ → ℕ → ℕ) :=
  ⨅ m, limsup (fun i => rate (N i) (n m i)) atTop

def lower (N : ℕ → ℕ) (n : ℕ → ℕ → ℕ) :=
  ⨅ m, liminf (fun i => rate (N i) (n m i)) atTop

lemma bound {N n r : ℕ} {D δ : ℝ} (h : compressed N n r D δ)
    (hN : 0 < (N:ℝ)) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    rate N n ≤ ↑((r:ℝ) / N * Real.log 2 + (D * t - δ * Real.log t)) := by
  obtain ⟨V,W,A,M,_,_,_,_,_,_,L,x,b,s,j,k,rfl,rfl,rfl,hD,he,h⟩ := h
  unfold rate
  split
  next => exact bot_le
  next hn =>
    have hu := log_upper L x b s j k h (Finset.card_pos.mp (Nat.pos_of_ne_zero hn)) t ht ht'
    rw [show Fintype.card F = 2 from ZMod.card 2,Nat.cast_ofNat] at hu
    rw [EReal.coe_le_coe_iff,div_mul_eq_mul_div,div_le_iff₀ hN,add_mul,div_mul_cancel₀ _ hN.ne']
    linarith [mul_le_mul_of_nonneg_right hD ht.le,
      mul_le_mul_of_nonpos_right he (Real.log_nonpos ht.le ht')]

lemma lower_bound {N n r : ℕ} (h : 2^r ≤ 2*n) :
    ↑((r:ℝ) / N * Real.log 2 - Real.log 2 / N) ≤ rate N n := by
  have hn : n ≠ 0 := by
    intro he
    rw [he,mul_zero] at h
    exact (by positivity : 0 < (2:ℕ)^r).not_ge h
  have hc : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hh : (2:ℝ)^r ≤ 2*n := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,Real.log_mul (by norm_num) hc.ne'] at hl
  rw [rate,ite_eq_right hn,EReal.coe_le_coe_iff,div_mul_eq_mul_div,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The counting step in §§4–5, including the lower-limit variant.
No monotonicity of the model sets in the test window is required. -/
theorem squeeze (N r : ℕ → ℕ) (n : ℕ → ℕ → ℕ) (d D : ℝ)
    (hN : Tendsto (fun i => (N i : ℝ)) atTop atTop)
    (hr : Tendsto (fun i => (r i : ℝ) / N i) atTop (𝓝 d))
    (hl : ∀ m, ∀ᶠ i in atTop, 2^(r i) ≤ 2*n m i)
    (hu : ∀ δ : ℝ, 0 < δ → ∃ m, ∀ᶠ i in atTop, compressed (N i) (n m i) (r i) D δ) :
    lower N n = ↑(d * Real.log 2) ∧ upper N n = ↑(d * Real.log 2) := by
  have he : lower N n ≤ upper N n := iInf_mono fun m => liminf_le_limsup
  have hL : ↑(d * Real.log 2) ≤ lower N n := by
    apply le_iInf
    intro m
    have hh := EReal.tendsto_coe.mpr ((hr.mul_const (Real.log 2)).sub (hN.const_div_atTop (Real.log 2)))
    rw [sub_zero] at hh
    rw [← hh.liminf_eq]
    exact liminf_le_liminf (Eventually.mono (hl m) fun i h => lower_bound h)
  have hU : upper N n ≤ ↑(d * Real.log 2) := by
    have fix (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
        upper N n ≤ ↑(d * Real.log 2 + (D * t - δ * Real.log t)) := by
      obtain ⟨m,hm⟩ := hu δ hδ
      have hh := EReal.tendsto_coe.mpr
        ((hr.mul_const (Real.log 2)).add_const (D * t - δ * Real.log t))
      rw [← hh.limsup_eq]
      refine (iInf_le _ m).trans (limsup_le_limsup ?_)
      filter_upwards [hm,hN.eventually (eventually_gt_atTop 0)] with i hi hn
      exact bound hi hn ht ht'
    have for_t (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
        upper N n ≤ ↑(d * Real.log 2 + D * t) := by
      have ht0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have h := EReal.tendsto_coe.mpr
        (((ht0.mul_const (Real.log t)).const_sub (D*t)).const_add (d*Real.log 2))
      rw [zero_mul,sub_zero] at h
      exact ge_of_tendsto h (Eventually.mono self_mem_nhdsWithin fun δ hδ => fix t ht ht' δ hδ)
    have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h := EReal.tendsto_coe.mpr ((ht0.const_mul D).const_add (d * Real.log 2))
    rw [mul_zero,add_zero] at h
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin,ht0.eventually_lt_const zero_lt_one] with t ht ht'
    exact for_t t ht ht'.le
  exact ⟨le_antisymm (he.trans hU) hL,le_antisymm hU (hL.trans he)⟩

end SoficEntropy
