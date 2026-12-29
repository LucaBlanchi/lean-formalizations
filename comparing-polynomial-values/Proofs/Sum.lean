module

public import Proofs.Bound
public import Proofs.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A sum in the logarithmic model is either exact or becomes a projection. -/
@[expose] public section
namespace AMC
open Filter Set Topology

theorem near_limit {α : Type*} {f g e : α → ℝ} {a b : ℝ} {l : Filter α}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (he : Tendsto e l (𝓝 0)) :
    ∀ᶠ n in l, |f n - g n| ≤ e n → a = b := by
  by_cases h : a = b
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [he.eventually_lt (hf.sub hg).abs (abs_pos.mpr (sub_ne_zero.mpr h))] with i hi
  exact fun g => (not_le_of_gt hi g).elim

theorem near_operand {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    ∀ᶠ z : ℕ × ℕ in atTop, ∀ j : ℕ,
      |f z.1 - g z.1 / 2 ^ j| ≤ 1 / 2 ^ z.2 → Operand b j a := by
  have he : Tendsto (fun z : ℕ × ℕ => 1 / (2:ℝ) ^ z.2) atTop (𝓝 0) :=
    vanishing tendsto_const_nhds along_snd
  apply uniform_nat
  · have zero := vanishing ((hg.comp (along_fst (β := ℕ))).comp (along_fst (β := ℕ))) along_snd
    filter_upwards [near_limit ((hf.comp along_fst).comp along_fst) zero (he.comp along_fst),
      along_snd.eventually (eventually_gt_atTop 1)] with z hz ht h
    exact .inr ⟨ht,hz h⟩
  · intro j
    filter_upwards [near_limit (hf.comp along_fst) ((hg.div_const (2^j)).comp along_fst) he]
      with n hn h
    exact .inl (hn h)

theorem Chain.size {a : ℕ → ℕ} {r i : ℕ} (h : Chain a r) (hi : i ≤ r) :
    high a i ≤ 2^(2^i) := by
  induction i with
  | zero => simp [high,h.1]
  | succ i ih =>
    rw [pow_succ,pow_mul]
    exact (h.step hi).trans (Nat.pow_le_pow_left (ih (by omega)) 2)

theorem prefix_exact {v : ℕ → ℝ} {w : ℝ} (hv : Tendsto v atTop (𝓝 w)) (K : ℕ) :
    ∀ᶠ n in atTop, ∀ (a : ℕ → ℕ) (r : ℕ), Chain a r → ∀ i ≤ r, i ≤ K →
      v n = scale a i → w = v n := by
  have finite : ∀ᶠ n in atTop, ∀ i ∈ Iic K, ∀ b ∈ Iic (2^(2^K):ℕ),
      v n = lg b / 2^i → w = lg b / 2^i :=
    (eventually_all_finite (finite_Iic _)).mpr fun i _ =>
      (eventually_all_finite (finite_Iic _)).mpr fun b _ => eq_limit hv tendsto_const_nhds
  filter_upwards [finite] with n hn a r ha i hi hk he
  have hb : a i ≤ 2^(2^K) :=
    ((le_high le_rfl).trans (ha.size hi)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hk))
  exact (hn i hk _ hb he).trans he.symm

theorem add_eventually {B : ℕ} {v : ℕ → Fin B → ℝ} {w : Fin B → ℝ}
    (hv : ∀ t, Tendsto (fun n => v n t) atTop (𝓝 (w t))) :
    ∃ K : ℕ, ∀ᶠ n in atTop, ∀ (a : ℕ → ℕ) (r : ℕ), Chain a r → ∀ i ≤ r,
      (i ≤ K ∧ ∀ j ≤ i, ∀ t, v n t = scale a j → w t = v n t) ∨
      ∀ p t q, |v n t - v n q / 2 ^ p| ≤ 1 / 2^i → Operand (w q) p (w t) := by
  have ev : ∀ᶠ z : ℕ × ℕ in atTop, ∀ t q, ∀ p : ℕ,
      |v z.1 t - v z.1 q / 2 ^ p| ≤ 1 / 2^z.2 → Operand (w q) p (w t) :=
    eventually_all.mpr fun t => eventually_all.mpr fun q => near_operand (hv t) (hv q)
  obtain ⟨⟨N,K⟩,h⟩ := eventually_atTop.mp ev
  have pre : ∀ᶠ n in atTop, ∀ t, ∀ (a : ℕ → ℕ) (r : ℕ), Chain a r → ∀ i ≤ r, i ≤ K →
      v n t = scale a i → w t = v n t :=
    eventually_all.mpr fun t => prefix_exact (hv t) K
  refine ⟨K,?_⟩
  filter_upwards [pre,eventually_ge_atTop N] with n hn hN a r ha i hi
  rcases le_total i K with h₁ | h₂
  · exact .inl ⟨h₁,fun j hj t => hn t a r ha j (hj.trans hi) (hj.trans h₁)⟩
  exact .inr fun p t q => h (n,i) ⟨hN,h₂⟩ t q p

theorem close_to_larger {u v i : ℕ} (hu : 0 < u) (hv : v ≤ u) :
    |lg (u+v) / 2^i - lg u / 2^i| ≤ 1 / 2^i := by
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^i)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hlo := lg_mono hu (Nat.le_add_right u v)
  have hhi := lg_mono (Nat.add_pos_left hu v) (show u+v ≤ 2*u by omega)
  rw [lg_prod (by decide) hu,lg_two] at hhi
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

end AMC
