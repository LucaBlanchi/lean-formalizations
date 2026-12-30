module

public import Proofs.Coarea

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset

/-- Average after accepting each of n independent trials with probability p. -/
def thin (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => p*thin p n (fun j => f (j+1)) + (1-p)*thin p n f

lemma thin_mono {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i)
    (n : ℕ) : thin p n f ≤ thin p n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [thin,thin]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih fun i => h _) hp.1)
      (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hp.2))

lemma thin_line (p a c : ℝ) (n : ℕ) :
    thin p n (fun k => a*k+c) = a*p*n+c := by
  induction n generalizing c with
  | zero => simp [thin]
  | succ n ih =>
    have e (k : ℕ) : a*((k+1:ℕ):ℝ)+c = a*k+(a+c) := by push_cast; ring
    simp only [thin,e,ih]; rw [Nat.cast_succ]; ring

lemma bound_above {f : ℕ → ℝ} {a : ℝ} (h : ∀ᶠ n : ℕ in atTop, f n / n < a) :
    ∃ c : ℝ, ∀ n : ℕ, f n ≤ a*n+c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  let p (i : ℕ) := |f i - a*i|
  refine ⟨∑ i ∈ range N, p i,fun n => ?_⟩
  have pos (i : ℕ) (_ : i ∈ range N) : 0 ≤ p i := abs_nonneg _
  rcases lt_or_ge n N with l|l
  · have := (le_abs_self _).trans (single_le_sum pos (mem_range.mpr l))
    linarith
  obtain ⟨e,g⟩ := hN n l
  exact ((div_lt_iff₀ (by positivity)).mp e).le.trans (le_add_of_nonneg_right (sum_nonneg pos))

lemma bound_below {f : ℕ → ℝ} {a : ℝ} (h : ∀ᶠ n : ℕ in atTop, a < f n / n) :
    ∃ c : ℝ, ∀ n : ℕ, a*n+c ≤ f n := by
  have e : ∀ᶠ n : ℕ in atTop, (-f n) / n < -a := by simpa only [neg_div,neg_lt_neg_iff] using h
  obtain ⟨c,hc⟩ := bound_above (f := fun n => -f n) e
  exact ⟨-c,fun n => by linarith [hc n]⟩

lemma line_limit (a c : ℝ) :
    Tendsto (fun n : ℕ => (a*n+c)/n) atTop (nhds a) := by
  have e : Tendsto (fun n : ℕ => a+c/n) atTop (nhds a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := c)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [add_div,mul_div_cancel_right₀ _ (by positivity)]

lemma thin_limit {p v : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {f : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => f n/n) atTop (nhds v)) :
    Tendsto (fun n : ℕ => thin p n f/n) atTop (nhds (v*p)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    let a := v - (v*p-l)/2
    have e : l < a*p := by unfold a; nlinarith [hp.2]
    obtain ⟨c,hc⟩ := bound_below (h.eventually (lt_mem_nhds (show a < v by unfold a; linarith)))
    filter_upwards [(line_limit (a*p) c).eventually (lt_mem_nhds e)] with n hn
    rw [← thin_line] at hn
    exact hn.trans_le (div_le_div_of_nonneg_right (thin_mono hp hc n) (by positivity))
  intro l hl
  let a := v + (l-v*p)/2
  have e : a*p < l := by unfold a; nlinarith [hp.2]
  obtain ⟨c,hc⟩ := bound_above (h.eventually (gt_mem_nhds (show v < a by unfold a; linarith)))
  filter_upwards [(line_limit (a*p) c).eventually (gt_mem_nhds e)] with n hn
  rw [← thin_line] at hn
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (thin_mono hp hc n) (by positivity)) hn

variable {G H : Type} [Group G] [Group H]
lemma mean_mul (S : Finset G) (n : ℕ) (f : G → ℝ) (a : ℝ) :
    mean S n (fun x => a*f x) = a*mean S n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [mean,← mul_sum,mul_div_assoc,ih]

lemma projection (S : Finset G) (T : Finset H) (π : H → G) (o : π 1 = 1) (p : ℝ)
    (step : ∀ (f : G → ℝ) (x : H),
      (∑ s ∈ T, f (π (s*x)))/T.card =
        p*((∑ a ∈ S, f (a*π x))/S.card) + (1-p)*f (π x))
    (n : ℕ) (f : G → ℝ) :
    mean T n (fun x => f (π x)) = thin p n (fun k => mean S k f) := by
  induction n generalizing f with
  | zero => simp [mean,thin,o]
  | succ n ih =>
    rw [mean,thin]
    simp only [step,mean_add,mean_mul]
    rw [ih (fun g => (∑ a ∈ S, f (a*g))/S.card),ih f]
    rfl

end Cheeger.Speed
