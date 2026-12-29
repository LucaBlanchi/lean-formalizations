module
public import Proofs.Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical

open Real Filter Topology

def RateSet (q : ℤ) (δ : ℝ) : Set ℝ :=
  {b | ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (A T : Perm Y),
    dist (T*A) (A^q*T) ≤ δ ∧
    ∀ C S : Perm Y, S*C = C^q*S → b ≤ dist A C + dist T S}

def SR (q : ℤ) (δ : ℝ) := sSup (RateSet q δ)

theorem upper (q : ℤ) (δ : ℝ) : BddAbove (RateSet q δ) := by
  refine ⟨2,?_⟩
  rintro b ⟨X,_,_,A,T,_,h⟩
  linarith [h 1 1 (by simp),bounded A 1,bounded T 1]

theorem lower (q : ℤ) (hq : 2 ≤ q.natAbs) (b : ℝ) (hb : b < log q.natAbs/4) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), b ≤ log (1/δ) * SR q δ := by
  filter_upwards [lower_scale q.natAbs b (by exact_mod_cast hq) hb] with δ hh
  obtain ⟨n,hn,he,l,hb',pos⟩ := hh
  obtain ⟨X,i,p,A,T,hle,m⟩ := finite q hq n hn he
  have hr : 1/(4*(n:ℝ)+4) ≤ SR q δ := by
    refine le_csSup (upper _ _) ⟨X,i,p,A,T,hle.trans l,?_⟩
    intro C S h
    apply (div_le_iff₀ (by positivity)).mpr
    have r := repair A T C S h n
    rw [m] at r
    nlinarith [nonneg A C,nonneg T S,(Nat.cast_nonneg (α := ℝ) n)]
  have he' := (le_div_iff₀ (by positivity : 0 < 4*(n:ℝ)+4)).mpr hb'
  simpa [div_eq_mul_inv] using he'.trans
    (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hr pos.le :
      log (1/δ)/(4*n+4) ≤ log (1/δ) * SR q δ)

theorem not_poly (q : ℤ) (hq : 2 ≤ q.natAbs) (α C : ℝ) (ha : 0 < α) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), C * δ^α < SR q δ := by
  have p := log_pos (show 1 < (q.natAbs:ℝ) by exact_mod_cast hq)
  have hl : Tendsto (fun δ : ℝ => log (1/δ) * (C * δ^α)) (𝓝[>] 0) (𝓝 0) := by
    have k := (tendsto_log_mul_rpow_nhdsGT_zero ha).neg.const_mul C
    simpa [one_div,log_inv,mul_left_comm,mul_comm,mul_assoc] using k
  filter_upwards [lower q hq (log q.natAbs/8) (by linarith),
    hl.eventually (gt_mem_nhds (show 0 < log q.natAbs/8 by linarith)),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with δ l h h0 h1
  have hp := log_pos ((one_lt_div (show 0 < δ from h0)).mpr (show δ < 1 from h1))
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le h l) hp.le
end BSStability
