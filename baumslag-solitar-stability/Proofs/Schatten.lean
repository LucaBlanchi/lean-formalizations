module
public import Proofs.Dual

@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Matrix Unitary Real Filter Topology

lemma schattenScale (Q p b : ℝ) (hq : 2 ≤ Q) (hp : 1 ≤ p)
    (hb : b < log Q/(4*p)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ 0 < log (1/δ) ∧
      ∃ n : ℕ, 4 ≤ n ∧ Even n ∧ Q/(Q^n-1) ≤ (δ / 2)^p ∧
        b*(4*n+4) ≤ log (1/δ) := by
  have hl : Tendsto (fun δ : ℝ => log (1/δ)) (𝓝[>] 0) atTop := by
    simpa [Function.comp_def,one_div] using tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hQ := log_pos (show 1 < Q by linarith)
  have hp0 : 0 < p := by linarith
  have ha := (lt_div_iff₀ (by positivity : 0 < 4*p)).mp hb
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hl.eventually (eventually_ge_atTop ((4*b*p*log 2 + 28*b*log Q) / (log Q - b*(4*p))))]
    with δ h0 h1 hh
  change 0 < δ at h0
  change δ < 1 at h1
  have pos := log_pos ((one_lt_div h0).mpr h1)
  have hlt : (δ/2)^p < 1 := rpow_lt_one (by positivity) (by linarith) hp0
  obtain ⟨n,hn,he,l,h⟩ := size_choice Q _ hq (by positivity) hlt
  refine ⟨h0,pos,n,hn,he,l,?_⟩
  by_cases hb0 : b ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hb0 (by positivity)).trans pos.le
  rw [one_div,log_inv,log_rpow (by positivity),log_div h0.ne' (by norm_num)] at h
  have h' := (div_le_iff₀ (sub_pos.mpr ha)).mp hh
  apply le_of_mul_le_mul_right _ hQ
  rw [one_div,log_inv] at h' ⊢
  linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ b)]

theorem schattenObstruction (q : ℤ) (hq : 2 ≤ q.natAbs) (p : ℝ) (hp : 1 ≤ p)
    (b : ℝ) (hb : b < log q.natAbs / (4*p)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
      (_ : DecidableEq Y) (A T : unitary (Matrix Y Y ℂ)),
      schatten p (T*A) (A^q*T) ≤ δ ∧
      ∀ C S : unitary (Matrix Y Y ℂ), S*C = C^q*S →
        b ≤ log (1/δ) * (schatten p A C + schatten p T S) := by
  classical
  filter_upwards [schattenScale q.natAbs p b (by exact_mod_cast hq) hp hb] with δ hh
  obtain ⟨hδ,pos,n,hn,he,l,hb'⟩ := hh
  obtain ⟨Y,i,y,A,T,hle,m⟩ := finite q hq n hn he
  refine ⟨Y,i,y,inferInstance,permU A,permU T,?_,?_⟩
  · rw [← map_zpow,← map_mul,← map_mul]
    exact localSchatten _ _ p δ hp hδ (hle.trans l)
  intro C S h
  have large := hammingLE (conj A T n * A) (A * conj A T n)
  unfold error at m
  rw [m] at large
  simp only [conj,map_mul,map_inv,map_pow] at large
  have rep := metricRepair dualDist dualDiag dualSym dualTri dualProduct (permU A) (permU T) C S h n
  have h1 : 0 ≤ dualDist (permU A) C := le_trans (by positivity) (dualAt _ _ 1)
  have h2 : 0 ≤ dualDist (permU T) S := le_trans (by positivity) (dualAt _ _ 1)
  have hx : 1 ≤ (4*(n:ℝ)+4)*(dualDist (permU A) C + dualDist (permU T) S) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (dualLE _ _ p hp) (dualLE _ _ p hp)) pos.le)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(n:ℝ)+4)
  nlinarith only [hb',mul_le_mul_of_nonneg_left hx pos.le]
end BSStability
