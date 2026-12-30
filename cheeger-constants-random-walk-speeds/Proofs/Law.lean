module

public import Proofs.Energy

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset

variable {G : Type} [Group G] {A : Finset G}

def law (A : Finset G) [Nonempty A] (n : ℕ) :=
  (words A n).map (val (fun x : A => x.val))

lemma law_avg [Nonempty A] (n : ℕ) (f : G → ℝ) : (law A n).avg f = mean A n f := by
  rw [law,Trial.avg_map,← mean_words (g := fun x : A => x.val) Subtype.val_injective,mark_subtype]

lemma law_step [Nonempty A] (sym : ∀ s ∈ A, s⁻¹ ∈ A) (n : ℕ) :
    evolves A (law A n) (law A (n+1)) := by
  intro x
  have pos : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (by
    obtain ⟨s⟩ := (inferInstance : Nonempty A)
    exact ⟨_,s.property⟩))
  have eq (s y : G) : s*y = x ↔ y = s⁻¹*x := by rw [eq_inv_mul_iff_mul_eq]
  unfold Trial.mass
  rw [law_avg,mean,← Trial.avg_sum]
  rw [law_avg]
  have e (y : G) : (∑ s ∈ A, if s*y = x then (1:ℝ) else 0) =
      ∑ s ∈ A, if y = s*x then 1 else 0 := by
    simp only [eq]
    exact sum_inverse sym (fun s => if y = s*x then 1 else 0)
  rw [← mean_mul]
  simp only [e,mul_div_cancel₀ _ pos.ne']

lemma law_energy [Nonempty A] (a : GoodMark A) (d : 0 < A.card)
    {c : ℝ} (p : 0 < c) (u : c < 1) (low : ∀ E, (A.card*c)*E.card ≤ cost A E) (n : ℕ) :
    (law A n).energy ≤ (1-c^2/8)^n := by
  induction n with
  | zero =>
    simp [law,words,Trial.energy,Trial.mass]
  | succ n ih =>
    rw [pow_succ']
    exact (contraction a.2.1 (law_step a.2.1 n) d p low).trans
      (mul_le_mul_of_nonneg_left ih (by nlinarith))

def ball (A : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n+1 => insert 1 ((A ×ˢ ball A n).image (fun z => z.1*z.2))

lemma ball_card (A : Finset G) (n : ℕ) : (ball A n).card ≤ (A.card+1)^n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball,pow_succ',add_mul,one_mul]
    refine (card_insert_le ..).trans ?_
    have b := (card_image_le (s := A ×ˢ ball A n) (f := fun z => z.1*z.2))
    rw [card_product] at b
    exact Nat.add_le_add (b.trans (Nat.mul_le_mul_left _ ih)) (by
      exact Nat.pow_pos (Nat.succ_pos A.card) (n := n))

lemma ball_contains (a : GoodMark A) (x : G) (n : ℕ) (le : length A x ≤ n) :
    x ∈ ball A n := by
  suffices ∀ k x, Path A k x → k ≤ n → x ∈ ball A n from this _ _ (reachable a x) le
  clear le
  intro k y p
  induction p generalizing n with
  | nil => intro _; cases n <;> simp [ball]
  | @step k y s h _ ih =>
    rintro h'
    cases n with
    | zero => omega
    | succ n =>
      rw [ball]
      exact mem_insert_of_mem (mem_image.mpr ⟨(s,y),mem_product.mpr ⟨h,ih n (by omega)⟩,rfl⟩)

omit [Group G] in
lemma Trial.small_set (t : Trial G) (E : Finset G) {b : ℝ} (bound : ∀ x, t.mass x ≤ b) :
    t.avg (fun x => if x ∈ E then (1:ℝ) else 0) ≤ E.card*b := by
  have eq (x) : (if x ∈ E then (1:ℝ) else 0) = ∑ y ∈ E, if x = y then 1 else 0 := by simp
  simp only [eq,Trial.avg_sum]
  exact (sum_le_sum (fun x (_ : x ∈ E) => bound x)).trans_eq (by simp)

end Cheeger.Speed
