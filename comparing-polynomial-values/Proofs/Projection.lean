module

public import Proofs.Compression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simultaneous projection of all product and sum steps. -/
@[expose] public section
namespace AMC
open Filter Set Topology

variable {a : ℕ → ℕ} {r B : ℕ}

theorem project_word {x : ℝ} {K : ℕ} (ha : Chain a r)
    {v w : Fin B → ℝ} (hmem : ∀ i ≤ r, ∃ t, v t = scale a i)
    (hzero : ∀ t, v t = 0 → w t = 0)
    (hlast : ∀ t, v t = scale a r → w t = x)
    (hstep : ∀ t j k, ∀ p q : ℕ, v t = v j / 2^p + v k / 2^q →
      ∃ u z, Operand (w j) p u ∧ Operand (w k) q z ∧ w t = u + z)
    (hadd : ∀ i ≤ r, (i ≤ K ∧ ∀ j ≤ i, ∀ t, v t = scale a j → w t = v t) ∨
      ∀ p t q, |v t - v q / 2 ^ p| ≤ 1 / 2^i → Operand (w q) p (w t)) :
    ∃ y, y 0 = 0 ∧ (∀ i < r, Compatible a y K i) ∧ y r = x * 2^r ∧ ∀ i ≤ r, ∃ t, v t = scale a i ∧ y i = w t * 2^i := by
  classical
  let idx (i : ℕ) := if h : i ≤ r then (hmem i h).choose else (hmem r le_rfl).choose
  have eq (i : ℕ) (hi : i ≤ r) : v (idx i) = scale a i := by
    unfold idx
    rw [dite_eq_left hi]
    exact (hmem i hi).choose_spec
  let y (i : ℕ) := w (idx i) * 2^i
  have hy0 : y 0 = 0 := by
    have e0 : v (idx 0) = 0 := by rw [eq 0 (Nat.zero_le _)]; simp [scale,ha.1]
    simp [y, hzero _ e0]
  have hy : ∀ i < r, Compatible a y K i := by
    intro i hi
    have copyZero (e : y (i+1) = 0) : Compatible a y K i :=
      .inl ⟨0,Nat.zero_le _,e.trans hy0.symm,by rw [ha.1]; exact ha.pos hi⟩
    obtain ⟨j,hj,k,hk,op⟩ := ha.2 i hi
    rcases op with e|e
    · rcases hadd _ hi with ⟨hK,hpre⟩|hclose
      · have early (l : ℕ) (hl : l ≤ i+1) : y l = lg (a l) := by
          unfold y
          rw [hpre l hl _ (eq l (hl.trans hi)),eq l (hl.trans hi),scale,
            div_mul_cancel₀ _ (by positivity)]
        exact .inr ⟨j,hj,k,hk,.inr ⟨hK,e,early _ le_rfl,early _ (by omega),early _ (by omega)⟩⟩
      have larger {u z : ℕ} (hu : u ≤ i) (hz : a z ≤ a u)
          (ee : a (i+1) = a u + a z) : Compatible a y K i := by
        have hclose' : |v (idx (i+1)) - v (idx u) / 2^(i+1-u)| ≤ 1 / 2^(i+1) := by
          rw [eq _ hi,eq u (by omega),scale,scale,scale_eq (by omega : u ≤ i+1),ee]
          exact close_to_larger (ha.pos (by omega)) hz
        rcases hclose _ _ _ hclose' with h|⟨_,h⟩
        · exact .inl ⟨u,hu,by unfold y; rw [h,unscale (by omega : u ≤ i+1)],by omega⟩
        exact copyZero (by unfold y; rw [h,zero_mul])
      rcases le_total (a k) (a j) with hh|hh
      · exact larger hj hh e
      exact larger hk hh (e.trans (Nat.add_comm _ _))
    have hjp := ha.pos (by omega : j ≤ r)
    have hkp := ha.pos (by omega : k ≤ r)
    have hv : v (idx (i+1)) = v (idx j) / 2^(i+1-j) + v (idx k) / 2^(i+1-k) := by
      rw [eq (i+1) hi,eq j (by omega),eq k (by omega)]
      unfold scale
      rw [scale_eq (by omega : j ≤ i+1),scale_eq (by omega : k ≤ i+1),
        e,lg_prod hjp hkp,add_div]
    obtain ⟨u,z,hu,hz,ew⟩ := hstep _ _ _ _ _ hv
    have ey : y (i+1) = u * 2^(i+1) + z * 2^(i+1) := by unfold y; rw [ew,add_mul]
    have aux (t : ℕ) (ht : t ≤ i) (p : ℝ) (hp : Operand (w (idx t)) (i+1-t) p) :
        p * 2^(i+1) = y t ∨ p * 2^(i+1) = 0 := by
      rcases hp with h|⟨_,h⟩
      · exact .inl (by unfold y; rw [h,unscale (by omega : t ≤ i+1)])
      · exact .inr (by rw [h,zero_mul])
    rcases aux j hj u hu with h₁ | h₁ <;> rcases aux k hk z hz with h₂ | h₂ <;>
      rw [h₁,h₂] at ey
    · exact .inr ⟨j,hj,k,hk,.inl ⟨e,ey⟩⟩
    · exact .inl ⟨j,hj,by simpa using ey,by rw [e]; exact Nat.le_mul_of_pos_right _ hkp⟩
    · exact .inl ⟨k,hk,by simpa using ey,by rw [e]; exact Nat.le_mul_of_pos_left _ hjp⟩
    · exact copyZero (by simpa using ey)
  have ey : y r = x * 2^r := by unfold y; rw [hlast _ (eq r le_rfl)]
  exact ⟨y,hy0,hy,ey,fun i hi => ⟨idx i,eq i hi,rfl⟩⟩

theorem dyadic_alignment (w : Fin B → ℝ) :
    ∃ J : ℕ, ∀ t i (e : ℕ), w t * 2^i = (e:ℝ) → 2^(i-J) ∣ e := by
  classical
  have one (t : Fin B) : ∃ J : ℕ, ∀ i (e : ℕ), w t * 2^i = (e:ℝ) → 2^(i-J) ∣ e := by
    by_cases h : ∃ k e : ℕ, w t * 2^k = (e:ℝ)
    · obtain ⟨k,u,he⟩ := h
      refine ⟨k,fun i e eq => ?_⟩
      rcases le_total i k with l|l
      · simp [Nat.sub_eq_zero_of_le l]
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [pow_add,← mul_assoc,he] at eq
      rw [Nat.add_sub_cancel_left]
      exact ⟨u,by exact_mod_cast (eq.symm.trans (mul_comm _ _))⟩
    exact ⟨0,fun i e he => (h ⟨i,e,he⟩).elim⟩
  choose j hj using one
  refine ⟨Finset.univ.sup j,fun t i e he => dvd_trans (pow_dvd_pow _ ?_) (hj t i e he)⟩
  exact Nat.sub_le_sub_left (Finset.le_sup (f:=j) (Finset.mem_univ t)) _

theorem limit_project {x : ℝ} (hx : 0 < x)
    {A : ℕ → ℕ → ℕ} {R : ℕ → ℕ}
    (hc : ∀ n, Chain (A n) (R n))
    (ht : Tendsto (fun n => scale (A n) (R n)) atTop (𝓝 x)) :
    ∃ K J : ℕ, ∃ᶠ i in atTop, ∃ y, y 0 = 0 ∧
      (∀ j < R i, Compatible (A i) y K j) ∧ y (R i) = x * 2^(R i) ∧
      ∀ j ≤ R i, ∀ e : ℕ, y j = (e:ℝ) → 2^(j-J) ∣ e := by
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
  have h0 : ∀ᶠ n in atTop, ∀ t, v (φ n) t = 0 → w t = 0 :=
    eventually_all.mpr fun t => eq_limit (hh t) tendsto_const_nhds
  have he : ∀ᶠ n in atTop, ∀ t, v (φ n) t = scale (A (φ n+n₀)) (R (φ n+n₀)) → w t = x :=
    eventually_all.mpr fun t => eq_limit (hh t) (ht.comp htφ)
  have hs : ∀ᶠ n in atTop, ∀ t j k, ∀ p q : ℕ,
      v (φ n) t = v (φ n) j / 2^p + v (φ n) k / 2^q →
      ∃ u z, Operand (w j) p u ∧ Operand (w k) q z ∧ w t = u + z :=
    eventually_all.mpr fun t => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => two_operands (hh t) (hh j) (hh k)
  obtain ⟨K,hK⟩ := add_eventually hh
  obtain ⟨J,hJ⟩ := dyadic_alignment w
  refine ⟨K,J, htφ.frequently (Eventually.frequently ?_)⟩
  filter_upwards [h0,he,hs,hK] with n hz hl hstep hadd
  obtain ⟨y,hy0,hy,ey,rep⟩ := project_word (hc (φ n+n₀)) (hmem (φ n)) hz hl hstep (hadd _ _ (hc _))
  refine ⟨y,hy0,hy,ey,fun j hj e eq => ?_⟩
  obtain ⟨t,_,he⟩ := rep _ hj
  exact hJ t j e (he.symm.trans eq)

theorem limit_scaled {x : ℝ} (hx : 0 < x)
    {A : ℕ → ℕ → ℕ} {R : ℕ → ℕ}
    (hc : ∀ n, Chain (A n) (R n))
    (hne : ∀ n, scale (A n) (R n) ≠ x)
    (ht : Tendsto (fun n => scale (A n) (R n)) atTop (𝓝 x)) :
    ∃ n l r : ℕ, l < r ∧ 1 < n ∧ Reaches n l ∧ lg n / 2^r = x ∧
       ∃ i, x ≤ scale (A i) (R i) := by
  obtain ⟨K,_,hK⟩ := limit_project hx hc ht
  obtain ⟨i,y,h0,hy,e,_⟩ := hK.exists
  have hp : 0 < y (R i) := by rw [e]; positivity
  have hn : y (R i) ≠ lg (A i (R i)) := by
    intro h
    exact hne i ((div_eq_iff (by positivity : (2:ℝ)^(R i) ≠ 0)).mpr (h.symm.trans e))
  obtain ⟨m,l,hm,hbig,hr,he,hb⟩ := shortening (hc i) h0 hy hp hn
  exact ⟨m,l,_,hm,hbig,hr,(div_eq_iff (by positivity)).mpr (he.trans e),i,
    (le_div_iff₀ (by positivity)).mpr (e.symm.le.trans hb)⟩

end AMC
