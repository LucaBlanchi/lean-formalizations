module
public import Proofs.Padding

@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

open Real

theorem combinations {D : ℕ} {a b : ℝ} (h : Icc a b ⊆ Y D) {n : ℕ} (hn : 0 < n)
    (x : ℝ) (hx : x ∈ Icc (n*a) (n*b)) : x ∈ Y (n*D) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : x/n ∈ Y D := h ⟨(le_div_iff₀ hp).mpr (by linarith [hx.1]),
    (div_le_iff₀ hp).mpr (by linarith [hx.2])⟩
  have aux (k : ℕ) (hk : 0 < k) : k * (x/n) ∈ Y (k*D) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases he : k = 0
      · subst k; simpa using h1
      rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
      exact add_Y _ _ _ _ (ih (by omega)) h1
  simpa [mul_div_cancel₀ _ hp.ne'] using aux n hn

theorem arithmetic {D : ℕ} (hD : 0 < D) {a b l u : ℝ} (h : Icc a b ⊆ Y D)
    (hab : a < b) (hb : b < l*D) (hl : l ≤ u) (hu : u < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ x ∈ Icc l u, x*d ∈ Y d := by
  let R := (D:ℝ) - b
  have dp : 0 < (D:ℝ) := by exact_mod_cast hD
  have hr : 0 < R := by unfold R; nlinarith
  obtain ⟨k,hk⟩ := exists_nat_gt (R / (b-a))
  have hk' := (div_lt_iff₀ (by linarith : 0 < b-a)).mp hk
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((k:ℝ)*R/(1-u)))] with d hd
  intro x hx
  obtain ⟨hx1,hx2⟩ := hx
  let y := (d:ℝ)*(1-x)/R
  let n := ⌊y⌋₊
  have pos : 0 ≤ y := div_nonneg (by apply mul_nonneg (by positivity);linarith) hr.le
  have h1 : n * R ≤ d * (1-x) := (le_div_iff₀ hr).mp (Nat.floor_le pos)
  have h2 : (d:ℝ)*(1-x) < (n+1:ℝ)*R := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one y)
  have h3 : k < n+1 := by
    have hh := (div_lt_iff₀ (by linarith : 0 < 1-u)).mp hd
    have h' : (k:ℝ)*R < (n+1:ℝ)*R := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact_mod_cast (lt_of_mul_lt_mul_right h' hr.le)
  have hn : (0:ℝ) < n := by
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    nlinarith
  have edge : (n:ℝ) * D ≤ d := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
    have h4 : (D:ℝ)*(1-x) ≤ R := by unfold R;nlinarith
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h4 hn.le).trans h1
  have nb : n*D ≤ d := by exact_mod_cast edge
  have width : R ≤ (n:ℝ)*(b-a) :=
    hk'.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ n by omega))
      (by linarith))
  have hh : x*d - ((d - n*D : ℕ):ℝ) ∈ Icc (n*a) (n*b) := by
    rw [Nat.cast_sub nb,Nat.cast_mul]
    unfold R at *
    constructor <;> linarith
  have he := pad (combinations h (by exact_mod_cast hn) _ hh) (d - n*D)
  rwa [sub_add_cancel,Nat.add_sub_of_le nb] at he

/-- Uniform in the prescribed normalized spectral radius on compact
subintervals of the open unit interval. -/
theorem compact_range (l u : ℝ) (hl : 0 < l) (hu : u < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ x ∈ Icc l u, atDegree d x := by
  by_cases hh : l ≤ u
  swap
  · exact Eventually.of_forall fun _ _ h => (hh (h.1.trans h.2)).elim
  obtain ⟨m,hm⟩ := exists_nat_gt (10000000000 + (4/l)^2)
  have hm' : 0 < (m:ℝ) := by nlinarith
  have hmn : 0 < m := by exact_mod_cast hm'
  have : NeZero m := ⟨hmn.ne'⟩
  obtain ⟨a,b,hab,hb,hs⟩ := one_interval m (by nlinarith)
  have hD : 4/l < √((m:ℝ)*65) := by
    rw [Real.lt_sqrt (by positivity)]; nlinarith
  have hb' : b < l * ((m*65:ℕ):ℝ) := by
    have hh' := mul_lt_mul_of_pos_right ((div_lt_iff₀ hl).mp hD) (by positivity : 0 < √((m:ℝ)*65))
    rw [mul_right_comm _ l,← pow_two,sq_sqrt (by positivity)] at hh'
    push_cast;linarith
  filter_upwards [arithmetic (by positivity) hs hab hb' hh hu,eventually_gt_atTop 0] with d hd dp
  intro x hx
  have pd : 0 < (d:ℝ) := by exact_mod_cast dp
  have h := Y_real dp (by nlinarith [hx.2] : x*d < d) (hd x hx)
  rwa [mul_div_cancel_right₀ _ pd.ne'] at h

/-- Kassabov–Pak, Open Problem 7.1, with infinite groups, involutory
generators and all sufficiently large degrees for each prescribed radius. -/
theorem kassabov_pak (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ d : ℕ in atTop, atDegree d x := by
  rcases hx.2.eq_or_lt with e|h
  · subst x; exact (eventually_ge_atTop 2).mono fun _ h => ones _ h
  · exact (compact_range x x hx.1 h).mono fun _ H => H x ⟨le_rfl,le_rfl⟩

end
end SpectralRadii.Walk
