module

public import Proofs.Track
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset

lemma Vertical.pad {d e : ℕ} {x : ℝ} (a : Vertical d x) (le : d ≤ e) : Vertical e x := by
  simpa [Nat.add_sub_of_le le] using a.add (Vertical.zero (e-d))

lemma eventually_cover {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c ≤ n*a := by
  obtain ⟨k,h⟩ := exists_nat_gt (c/a)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact ((div_lt_iff₀ ha).mp h).le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ha.le)

lemma Vertical.amplify {d : ℕ} {a b : ℝ} (h : ∀ x ∈ Set.Icc a b, Vertical d x)
    {k : ℕ} (p : 0 < k) {w : ℝ} (hw : w ∈ Set.Icc (k*a) (k*b)) :
    Vertical (k*d) w := by
  have t : 0 < (k:ℝ) := by positivity
  have v := h (w/k) ⟨(le_div_iff₀ t).mpr (by linarith [hw.1]),
    (div_le_iff₀ t).mpr (by linarith [hw.2])⟩
  simpa only [mul_div_cancel₀ _ t.ne'] using v.repeat k

/-- A fixed number of interval copies absorbs the rounding error when
the fast block is repeated an integral number of times. -/
theorem Vertical.compact {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ y ∈ Set.Icc a b, Vertical d (d*y) := by
  obtain ⟨u,s,t,_,st,interval⟩ := Vertical.interval
  obtain ⟨r,v,pr,lt,fast⟩ := Vertical.fast (max_lt hb zero_lt_one)
  have vs := (Track.bounds (interval s ⟨le_rfl,st.le⟩)).1
  obtain ⟨bv,pv⟩ := max_lt_iff.mp lt
  have rv : 0 < (r:ℝ)*v := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (r*v/(t-s))
  have p : 0 < k := by exact_mod_cast (lt_trans (div_pos rv (sub_pos.mpr st)) hk)
  rw [div_lt_iff₀ (sub_pos.mpr st)] at hk
  filter_upwards [eventually_cover ha (k*s),eventually_cover (sub_pos.mpr bv) (k*u*v)]
    with d small large
  intro y hy
  let N := ⌊(d*y-k*s)/(r*v)⌋₊
  have pos : 0 ≤ d*y-k*s :=
    sub_nonneg.mpr (small.trans (mul_le_mul_of_nonneg_left hy.1 (by positivity)))
  have l : (N:ℝ)*(r*v) ≤ d*y-k*s :=
    (le_div_iff₀ rv).mp (Nat.floor_le (div_nonneg pos rv.le))
  have z : d*y-k*s < ((N:ℝ)+1)*(r*v) :=
    (div_lt_iff₀ rv).mp (Nat.lt_floor_add_one _)
  let w := d*y - N*(r*v)
  have h := Vertical.amplify interval p (w := w) ⟨by unfold w; linarith,by unfold w; linarith⟩
  have cap : k*u + N*r ≤ d := by
    have le : (k*u+N*r:ℝ) ≤ d := by
      apply le_of_mul_le_mul_right _ pv
      linarith [mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ (d:ℝ)),
        mul_nonneg (by positivity : 0 ≤ (k:ℝ)) vs]
    exact_mod_cast le
  simpa only [w,sub_add_cancel] using (h.add (fast.repeat N)).pad cap

theorem Vertical.all {v : ℝ} (p : 0 ≤ v) (q : v < 1) :
    ∃ d : ℕ, 2 ≤ d ∧ Vertical d (d*v) := by
  rcases p.eq_or_lt with rfl|e
  · exact ⟨2,le_rfl,by simpa using Vertical.zero 2⟩
  obtain ⟨d,h,k⟩ := ((eventually_ge_atTop 2).and (Vertical.compact e q)).exists
  exact ⟨d,h,k v ⟨le_rfl,le_rfl⟩⟩

end Cheeger.Speed
