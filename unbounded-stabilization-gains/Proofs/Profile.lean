module

public import Proofs.Ranks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The value divided by the product of all doublings is constant at a fixed rank. -/
@[expose] public section
namespace ChainLengths

variable {a : ℕ → ℕ} {n i j k l r N s h : ℕ}

noncomputable def first (a : ℕ → ℕ) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, k ≤ rank a i then Nat.find h else 0

theorem first_iff (hk : k ≤ rank a r) : first a k ≤ i ↔ k ≤ rank a i := by
  classical
  have ex : ∃ i, k ≤ rank a i := ⟨r,hk⟩
  rw [first,dite_eq_left ex]
  exact ⟨fun h => (Nat.find_spec ex).trans (rank_mono a h),Nat.find_min' ex⟩

theorem first_zero (a : ℕ → ℕ) : first a 0 = 0 :=
  Nat.eq_zero_of_le_zero ((first_iff (Nat.zero_le (rank a 0))).mpr (Nat.zero_le _))

theorem first_next (hk : k < rank a r) :
    ∃ i < r, first a (k+1) = i+1 ∧ rank a i = k ∧ rank a (i+1) = k+1 ∧
      tick a (i+1) = tick a i := by
  have h := (first_iff hk).mpr hk
  have he := (first_iff hk).mp le_rfl
  change k+1 ≤ rank a (first a (k+1)) at he
  change first a (k+1) ≤ r at h
  cases eq : first a (k+1) with
  | zero => rw [eq,rank] at he; omega
  | succ i =>
    have hl : rank a i < k+1 := lt_of_not_ge (fun hh => by
      have hh' : first a (k+1) ≤ i := (first_iff hk).mpr hh
      omega)
    rw [eq] at he
    have := rank_step a i
    exact ⟨i,by omega,rfl,by omega,by omega,by unfold tick;omega⟩

theorem first_rank (hk : k ≤ rank a r) : rank a (first a k) = k := by
  cases k with
  | zero => rw [first_zero,rank]
  | succ k =>
    obtain ⟨i,_,e,_,h,_⟩ := first_next hk
    rwa [e]

noncomputable def relative (a : ℕ → ℕ) (i : ℕ) : ℝ := a i / (2:ℝ)^tick a i

theorem relative_const (hij : i ≤ j) (he : rank a i = rank a j) :
    relative a i = relative a j := by
  induction j,hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have h := rank_mono a hj
    rw [rank] at he
    split at he
    · rename_i e
      have et : tick a (j+1) = tick a j + 1 := by
        rw [tick,tick,rank,ite_eq_left e]
        have := rank_index a j
        omega
      rw [ih he,relative,relative,e,et,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
    omega

noncomputable def traceValue (a : ℕ → ℕ) (k : ℕ) : ℝ := relative a (first a k)

theorem trace_rank (a : ℕ → ℕ) (i : ℕ) : traceValue a (rank a i) = relative a i :=
  relative_const ((first_iff (le_refl (rank a i))).mpr le_rfl) (first_rank le_rfl)

noncomputable def clockOf (a : ℕ → ℕ) (k : ℕ) := tick a (first a k)

theorem clock_mono (hk : k ≤ rank a r) (hj : j ≤ k) : clockOf a j ≤ clockOf a k :=
  tick_mono a ((first_iff (hj.trans hk)).mpr (by rw [first_rank hk];exact hj))

theorem clock_lower (a : ℕ → ℕ) (i : ℕ) : clockOf a (rank a i) ≤ tick a i :=
  tick_mono a ((first_iff (le_refl (rank a i))).mpr le_rfl)

theorem clock_upper (hi : rank a i < rank a r) : tick a i ≤ clockOf a (rank a i+1) := by
  apply tick_mono a
  exact le_of_not_ge (fun h => Nat.not_succ_le_self _ ((first_iff hi).mp h))

structure Gate (x : ℕ → ℝ) (t : ℕ → ℕ) (k u v q : ℕ) : Prop where
  left : u ≤ k
  right : v ≤ k
  same : t (u+1) = t (k+1)
  lo : t v + q ≤ t (k+1)
  hi : t (k+1) ≤ t (v+1) + q
  sum : x (k+1) = x u + x v / (2:ℝ)^q
  larger : x v / (2:ℝ)^q ≤ x u

theorem Valid.trace_increasing (ha : Valid a r) (hk : k < rank a r) :
    traceValue a k < traceValue a (k+1) := by
  obtain ⟨i,hi,_,h₁,h₂,het⟩ := first_next hk
  rw [← h₁,show rank a i+1 = rank a (i+1) by omega,trace_rank,trace_rank,
    relative,relative,het]
  exact div_lt_div_of_pos_right (by exact_mod_cast ha.inc _ hi) (by positivity)

theorem Valid.late (ha : Valid a r) (hj : j ≤ i) (hi : i ≤ r)
    (ht : tick a j < tick a i) : 2*a j ≤ a i := by
  induction i,hj using Nat.le_induction with
  | base => omega
  | succ i hj ih =>
    by_cases h : a (i+1) = 2*a i
    · rw [h]; exact Nat.mul_le_mul_left _ (ha.mono hj (by omega))
    have he : tick a (i+1) = tick a i := by rw [tick,tick,rank,ite_eq_right h]; omega
    exact (ih (by omega) (by rwa [← he])).trans (ha.inc _ hi).le

theorem Valid.gate (ha : Valid a r) (hk : k < rank a r) :
    ∃ u v q, Gate (traceValue a) (clockOf a) k u v q := by
  obtain ⟨i,hi,hf,h₁,h₂,het⟩ := first_next hk
  obtain ⟨j,hj,l,hl,e⟩ := ha.chain.2 i hi
  have ex : ∃ j ≤ i, ∃ l ≤ i, a (i+1) = a j + a l ∧ a l ≤ a j := by
    rcases le_total (a l) (a j) with h|h
    · exact ⟨j,hj,l,hl,e,h⟩
    exact ⟨l,hl,j,hj,e.trans (add_comm _ _),h⟩
  obtain ⟨u,hu,v,hv,he,hvu⟩ := ex
  have eq : tick a u = tick a i := by
    have hle := tick_mono a hu
    by_contra! hne
    have := ha.late hu hi.le (by omega)
    have := ha.inc _ hi
    omega
  have hu' := rank_mono a hu
  have hv' := rank_mono a hv
  have hvv := tick_mono a hv
  have hcv := clock_lower a v
  have hc' := clock_upper (show rank a v < rank a r by omega)
  have hc := clock_upper (show rank a u < rank a r by omega)
  have hcu := clock_mono (show k+1 ≤ rank a r from hk) (show rank a u+1 ≤ k+1 by omega)
  have htt : clockOf a (k+1) = tick a i := by rw [clockOf,hf,het]
  have hw : (a v : ℝ) / 2^tick a v / 2^(tick a i - tick a v) = (a v:ℝ) / 2^tick a i := by
    rw [div_div,← pow_add,Nat.add_sub_of_le hvv]
  refine ⟨rank a u,rank a v,tick a i-tick a v,?_⟩; constructor
  all_goals first | omega | skip
  · rw [trace_rank,trace_rank,traceValue,hf,relative,relative,relative,het,eq,hw,
      he,Nat.cast_add,add_div]
  rw [trace_rank,trace_rank,relative,relative,eq,hw]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hvu) (by positivity)

end ChainLengths
