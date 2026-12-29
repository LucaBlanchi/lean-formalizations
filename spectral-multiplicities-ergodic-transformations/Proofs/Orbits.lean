module

public import Proofs.DirectSum

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical

/-- Count the retained dimensions in (5), using one enumeration of the orbit. -/
def retained {B : Type} [AddCommGroup B] (m : ℕ) (v : B ≃+ B) (D : AddSubgroup B) (b : B) :=
  let r := Function.minimalPeriod v b
  (m.lcm r / r) * ((Finset.range r).filter (fun n => v^[n] b ∈ D)).card

variable {m : ℕ} [NeZero m] {E : Set ℕ} {x : B m} {i : ℕ}

def Last (x : B m) (i : ℕ) := x.val i ≠ 0 ∧ ∀ j > i, x.val j = 0

lemma last_exists (hx : x ≠ 0) : ∃ i, Last x i := by
  obtain ⟨n, hn⟩ := cutoff x
  have hh : ∃ j, x.val j ≠ 0 := by
    by_contra! h
    exact hx (Subtype.ext (funext h))
  obtain ⟨j, hj⟩ := hh
  have hjn : j ≤ n := le_of_lt (lt_of_not_ge (fun he => hj (hn j he)))
  let P := fun i => x.val i ≠ 0
  refine ⟨Nat.findGreatest P n, Nat.findGreatest_spec (P := P) hjn hj, fun k hk => ?_⟩
  by_cases hkn : k ≤ n
  · exact not_not.mp (Nat.findGreatest_is_greatest hk hkn)
  · exact hn k (le_of_not_ge hkn)

lemma last_realized (m : ℕ) [NeZero m] (hi : i+1 ∈ E) :
    ∃ x ∈ D m E, Last x i := by
  let f : (k : ℕ) → Block m k := fun k j => if k = i ∧ j = 0 then 1 else 0
  have hz (k : ℕ) (h : i < k) : f k = 0 := by
    funext j
    simp [f, h.ne']
  let x : B m := ⟨f, i+1, hz⟩
  refine ⟨x, ?_, ?_, hz⟩
  · intro k
    change Line (f k) ∧ (k+1 ∉ E → f k = 0)
    constructor
    · intro j hj
      simp [f, hj]
    · intro he
      have hk : k ≠ i := by rintro rfl; contradiction
      funext j
      simp [f, hk]
  · intro he
    have h : f i 0 = 0 := congrFun he 0
    simp [f] at h

lemma last_returns (h : Last x i) (hx : x ∈ D m E) (n : ℕ) :
    (V m)^[n] x ∈ D m E ↔ width m i ∣ n := by
  constructor
  · intro hret
    have hline := (hret i).1
    rw [V_iter] at hline
    exact (shift_line n (hx i).1 h.1).mp hline
  · intro hd j
    refine ⟨?_, fun he => V_iter_zero x n j ((hx j).2 he)⟩
    rcases lt_trichotomy j i with hj | rfl | hj
    · rw [V_iter, shift_returns _ _ _ ((width_dvd m hj).trans hd)]
      exact (hx j).1
    · rw [V_iter]
      exact (shift_line n (hx j).1 h.1).mpr hd
    · rw [V_iter_zero x _ _ (h.2 _ hj)]
      exact fun _ _ => rfl

lemma last_period (h : Last x i) (hx : x ∈ D m E) :
    Function.minimalPeriod (V m) x = width m (i+1) := by
  apply Nat.dvd_antisymm
  · apply Function.IsPeriodicPt.minimalPeriod_dvd
    apply Subtype.ext
    funext j
    by_cases hj : j ≤ i
    · rw [V_iter, shift_returns _ _ _ (width_dvd m (Nat.succ_le_succ hj))]
    · have h0 := h.2 j (lt_of_not_ge hj)
      exact (V_iter_zero x _ _ h0).trans h0.symm
  · apply (shift_period _ (hx i).1 h.1).mp
    rw [← V_iter, Function.iterate_minimalPeriod]

lemma count_multiples (w k : ℕ) (hw : 0 < w) :
    ((Finset.range (w*k)).filter (fun n => w ∣ n)).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  symm
  apply Finset.card_bij (fun i _ => w * i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi) hw), dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hw he
  · intro n hn
    obtain ⟨hl, j, rfl⟩ := Finset.mem_filter.mp hn
    exact ⟨j, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (Finset.mem_range.mp hl)), rfl⟩

lemma last_count (h : Last x i) (hx : x ∈ D m E) :
    retained m (V m) (D m E) x = i+1 := by
  have hd : m ∣ width m (i+1) := dvd_mul_right _ _
  rw [retained, last_period h hx, Nat.lcm_eq_right hd,
      Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne _)), one_mul, width_succ]
  convert count_multiples (width m i) (i+1) (Nat.pos_of_ne_zero (NeZero.ne _)) using 2
  exact Finset.filter_congr fun n _ => last_returns h hx n

lemma zero_count (m : ℕ) [NeZero m] (E : Set ℕ) :
    retained m (V m) (D m E) 0 = m := by
  have h1 : Function.IsPeriodicPt (V m) 1 0 := map_zero (V m)
  rw [retained, Nat.eq_one_of_dvd_one h1.minimalPeriod_dvd, Nat.lcm_one_right, Nat.div_one]
  simp

/-- A common countable torsion group with a periodic automorphism and nested
subgroups realizing every multiplicity set containing the base rank m. -/
theorem orbit_proof (m : ℕ) (hm : 0 < m) :
    ∃ (B : Type) (_ : AddCommGroup B) (v : B ≃+ B) (D : Set ℕ → AddSubgroup B),
      Countable B ∧ (∀ b : B, ∃ n : ℕ, 0 < n ∧ n • b = 0) ∧
      (∀ b, 0 < Function.minimalPeriod v b) ∧ Monotone D ∧
      ∀ E : Set ℕ, m ∈ E → 0 ∉ E →
        (∀ b ∈ D E, b ≠ 0 → m ∣ Function.minimalPeriod v b) ∧
        E = retained m v (D E) '' (D E : Set B) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  refine ⟨B m, inferInstance, V m, D m, inferInstance, torsionB, V_periodic, D_mono m, ?_⟩
  intro E hmE hE
  constructor
  · intro x hx hne
    obtain ⟨i, hi⟩ := last_exists hne
    rw [last_period hi hx]
    exact dvd_mul_right _ _
  · ext k
    constructor
    · intro hk
      cases k with
      | zero => contradiction
      | succ k =>
        obtain ⟨x, hx, hi⟩ := last_realized m hk
        exact ⟨x, hx, last_count hi hx⟩
    · rintro ⟨x, hx, rfl⟩
      change x ∈ D m E at hx
      by_cases h : x = 0
      · rw [h, zero_count]; exact hmE
      obtain ⟨i, hi⟩ := last_exists h
      rw [last_count hi hx]
      exact by_contra fun he => hi.1 ((hx i).2 he)

end SpectralMultiplicity
