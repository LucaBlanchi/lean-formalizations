module

public import Proofs.Compression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compactness and deletion of a genuinely varying summand. -/
@[expose] public section
namespace AdditionDefects
open Filter Set Topology

variable {s : Bool} {a : ℕ → ℕ} {r B : ℕ}

theorem project_word {x : ℝ} (hx : x ≠ 0) (ha : Chain s a r)
    (hne : scale a r ≠ x)
    {v w : Fin B → ℝ} (hmem : ∀ i ≤ r, ∃ t, v t = scale a i)
    (hzero : ∀ t, v t = 1 → w t = 1)
    (hlast : ∀ t, v t = scale a r → w t = x)
    (hstep : ∀ t j k, ∀ p q : ℕ, v t = v j / 2^p + v k / 2^q →
      ∃ u z, Operand (w j) p u ∧ Operand (w k) q z ∧ w t = u + z) :
    ∃ n l : ℕ, l < r ∧ Reaches s n l ∧ (n : ℝ) / 2^r = x ∧ x ≤ scale a r := by
  classical
  let idx (i : ℕ) := if h : i ≤ r then (hmem i h).choose else (hmem r le_rfl).choose
  have eq (i : ℕ) (hi : i ≤ r) : v (idx i) = scale a i := by
    unfold idx
    rw [dite_eq_left hi]
    exact (hmem i hi).choose_spec
  let y (i : ℕ) := w (idx i) * 2^i
  have hy0 : y 0 = 1 := by
    have e0 : v (idx 0) = 1 := by rw [eq 0 (Nat.zero_le _)]; simp [scale,ha.1]
    simp [y, hzero _ e0]
  have hy : ∀ i < r, Compatible s a y i := by
    intro i hi
    obtain ⟨j,hj,k,hk,hs,he⟩ := ha.2 i hi
    have hv : v (idx (i+1)) = v (idx j) / 2^(i+1-j) + v (idx k) / 2^(i+1-k) := by
      rw [eq (i+1) hi, eq j (by omega), eq k (by omega)]
      unfold scale
      rw [scale_eq (by omega : j ≤ i+1), scale_eq (by omega : k ≤ i+1),
        he, Nat.cast_add, add_div]
    obtain ⟨u,z,hu,hz,e⟩ := hstep _ _ _ _ _ hv
    refine compatible_of_operands hj hk hs he (u := u * 2^(i+1)) (v := z * 2^(i+1)) ?_ ?_ ?_
    · rcases hu with h|⟨g,h⟩
      · exact .inl (by rw [h, unscale (by omega : j ≤ i+1)])
      · exact .inr ⟨g,by rw [h, zero_mul]⟩
    · rcases hz with h|⟨g,h⟩
      · exact .inl (by rw [h, unscale (by omega : k ≤ i+1)])
      · exact .inr ⟨g,by rw [h, zero_mul]⟩
    · unfold y
      rw [e, add_mul]
  have ey : y r = x * 2^r := by unfold y; rw [hlast _ (eq r le_rfl)]
  have hyr : y r ≠ 0 := by rw [ey]; exact mul_ne_zero hx (by positivity)
  have hyne : y r ≠ a r := by
    intro he
    exact hne ((div_eq_iff (by positivity : (2:ℝ)^r ≠ 0)).mpr (he.symm.trans ey))
  obtain ⟨n,l,hl,hr,hn⟩ := shortening ha hy0 hy hyr hyne
  refine ⟨n,l,hl,hr,(div_eq_iff (by positivity)).mpr (hn.trans ey),?_⟩
  have bound (i : ℕ) (hi : i ≤ r) : w (idx i) ≤ v (idx i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      cases i with
      | zero =>
        have e0 : v (idx 0) = 1 := by rw [eq 0 hi]; simp [scale,ha.1]
        rw [hzero _ e0,e0]
      | succ i =>
        obtain ⟨j,hj,k,hk,_,he⟩ := ha.2 i hi
        have hv : v (idx (i+1)) = v (idx j) / 2^(i+1-j) + v (idx k) / 2^(i+1-k) := by
          rw [eq (i+1) hi, eq j (by omega), eq k (by omega)]
          unfold scale
          rw [scale_eq (by omega : j ≤ i+1), scale_eq (by omega : k ≤ i+1),
            he, Nat.cast_add, add_div]
        have piece (t : ℕ) (ht : t ≤ i) (u : ℝ) (hu : Operand (w (idx t)) (i+1-t) u) :
            u ≤ v (idx t) / 2^(i+1-t) := by
          rcases hu with e|⟨_,e⟩
          · rw [e]
            exact div_le_div_of_nonneg_right (ih t (by omega) (by omega)) (by positivity)
          rw [e,eq t (by omega)]
          unfold scale
          positivity
        obtain ⟨u,z,hu,hz,e⟩ := hstep _ _ _ _ _ hv
        rw [e,hv]
        exact add_le_add (piece j hj u hu) (piece k hk z hz)
  have := bound r le_rfl
  rwa [hlast _ (eq r le_rfl),eq r le_rfl] at this

theorem limit_scaled {x : ℝ} (hx : 0 < x)
    {A : ℕ → ℕ → ℕ} {R : ℕ → ℕ}
    (hc : ∀ n, Chain s (A n) (R n))
    (hne : ∀ n, scale (A n) (R n) ≠ x)
    (ht : Tendsto (fun n => scale (A n) (R n)) atTop (𝓝 x)) :
    ∃ n l r : ℕ, l < r ∧ Reaches s n l ∧ (n : ℝ) / 2^r = x ∧
       ∃ i, x ≤ scale (A i) (R i) := by
  let δ := x / 2
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B,hB⟩ := exists_nat_gt ((δ + 8) / δ)
  have hb : δ + 8 < B * δ := (div_lt_iff₀ hd).mp hB
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (ht.eventually (le_mem_nhds (show δ < x by
    dsimp [δ]; linarith)))
  choose v hv hmem using fun n : ℕ =>
    (hc (n+n₀)).vector hd (h₀ _ (Nat.le_add_left _ _)) hb
  obtain ⟨w,_,φ,hφ,hvlim⟩ := isCompact_Icc.tendsto_subseq hv
  have htφ : Tendsto (fun n => φ n + n₀) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (φ n) n₀) hφ.tendsto_atTop
  have hh (t : Fin B) : Tendsto (fun n => v (φ n) t) atTop (𝓝 (w t)) :=
    tendsto_pi_nhds.mp hvlim t
  have h0 : ∀ᶠ n in atTop, ∀ t, v (φ n) t = 1 → w t = 1 :=
    eventually_all.mpr fun t => eq_limit (hh t) tendsto_const_nhds
  have he : ∀ᶠ n in atTop, ∀ t, v (φ n) t = scale (A (φ n+n₀)) (R (φ n+n₀)) → w t = x :=
    eventually_all.mpr fun t => eq_limit (hh t) (ht.comp htφ)
  have hs : ∀ᶠ n in atTop, ∀ t j k, ∀ p q : ℕ,
      v (φ n) t = v (φ n) j / 2^p + v (φ n) k / 2^q →
      ∃ u z, Operand (w j) p u ∧ Operand (w k) q z ∧ w t = u + z :=
    eventually_all.mpr fun t => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => two_operands (hh t) (hh j) (hh k)
  obtain ⟨n,hz,hl,hstep⟩ := (h0.and (he.and hs)).exists
  obtain ⟨m,l,hm,hr,he,hb⟩ := project_word hx.ne' (hc (φ n+n₀)) (hne _) (hmem (φ n)) hz hl hstep
  exact ⟨m,l,_,hm,hr,he,_,hb⟩

end AdditionDefects
