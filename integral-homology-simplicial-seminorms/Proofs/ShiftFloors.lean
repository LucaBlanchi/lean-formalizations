module

public import Proofs.ShiftCompletion

@[expose] public section

namespace ZeroSeminorm.Encoding

open Finset
noncomputable section

variable {D : Data} {y : ℕ → ℝ} {a b : ℤ}

def cuts (y : ℕ → ℝ) (t : ℤ) (i : ℕ) := ⌊(t:ℝ)*y i⌋

def code (D : Data) (y : ℕ → ℝ) : Point := fun t i =>
  (cuts y (t+1) i - cuts y t i, dot D.r i (cuts y t))

theorem telescoping (f : ℤ → ℤ) (hab : a ≤ b) :
    ∑ i ∈ Ico a b, (f (i+1)-f i) = f b - f a := by
  let n := (b-a).toNat
  have hn : (n:ℤ)+a=b := by unfold n;omega
  have he : ∑ i ∈ Ico a b, (f (i+1)-f i) =
      ∑ i ∈ range n, (f ((↑(i+1 : ℕ):ℤ)+a) - f (i+a)) := by
    apply sum_bij' (fun t _ => (t-a).toNat) (fun i _ => (i:ℤ)+a)
    all_goals intros; simp only [mem_Ico,mem_range] at *
    all_goals first | omega | congr 2 <;> omega
  rw [he,sum_range_sub (fun i : ℕ => f ((i:ℤ)+a)),hn,Nat.cast_zero,zero_add]

theorem cut_error (y : ℕ → ℝ) (a b : ℤ) (i : ℕ) :
    |((cuts y b i - cuts y a i : ℤ) : ℝ) - ((b:ℝ)-a)*y i| ≤ 1 := by
  rw [cuts,cuts,Int.cast_sub]
  have h := Int.floor_le ((a:ℝ)*y i)
  have h' := Int.floor_le ((b:ℝ)*y i)
  have k := Int.lt_floor_add_one ((a:ℝ)*y i)
  have k' := Int.lt_floor_add_one ((b:ℝ)*y i)
  rw [abs_le]
  constructor <;> linarith

theorem dot_error (D : Data) (v : Rows) (j : ℕ) (u : ℕ → ℤ) (z : ℕ → ℝ)
    (h : ∀ i, |(u i:ℝ)-z i| ≤ 1) :
    |(dot v j u : ℝ) - eval v j z| ≤ (margin D v j:ℝ) := by
  unfold dot eval margin
  push_cast
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left ((h _).trans (le_add_of_nonneg_right (by positivity)))
    (abs_nonneg _)

theorem code_interval (D : Data) (y : ℕ → ℝ) (hab : a ≤ b) (i : ℕ) :
    ∑ t ∈ Ico a b, primary (code D y) t i = cuts y b i - cuts y a i :=
  telescoping (fun t => cuts y t i) hab

theorem code_primary (h : y ∈ body D) (t : ℤ) (i : ℕ) :
    |primary (code D y) t i| ≤ D.R i := by
  obtain ⟨hl,hu⟩ := abs_le.mp (h i).1
  have h₁ := Int.floor_mono (show (t:ℝ)*y i - ((D.R i:ℤ):ℝ) ≤ ((t+1:ℤ):ℝ)*y i by
    push_cast;linarith)
  have h₂ := Int.floor_mono (show ((t+1:ℤ):ℝ)*y i ≤ (t:ℝ)*y i + ((D.R i:ℤ):ℝ) by
    push_cast;linarith)
  rw [Int.floor_sub_intCast] at h₁
  rw [Int.floor_add_intCast] at h₂
  change |⌊((t+1:ℤ):ℝ)*y i⌋ - ⌊(t:ℝ)*y i⌋| ≤ _
  rw [abs_le];omega

theorem eval_scaled (v : Rows) (j : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    eval v j (fun i => c * y i) = c * eval v j y := by
  rw [eval,eval,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem code_height (h : y ∈ body D) (t : ℤ) (j : ℕ) :
    |height (code D y) t j| ≤ margin D D.r j := by
  have H := dot_error D D.r j (cuts y t) (fun i => (t:ℝ)*y i) (fun i => by
    simpa [cuts] using cut_error y 0 t i)
  rw [eval_scaled,(h j).2.1,mul_zero,sub_zero] at H
  exact_mod_cast H

theorem code_diff (D : Data) (y : ℕ → ℝ) (t : ℤ) (j : ℕ) :
    height (code D y) (t+1) j - height (code D y) t j =
    dot D.r j (primary (code D y) t) := by
  change dot D.r j (cuts y (t+1)) - dot D.r j (cuts y t) = _
  unfold dot
  rw [← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => (mul_sub _ _ _).symm)

theorem code_bound (h : y ∈ body D) (j : ℕ) (a b : ℤ) (hab : a ≤ b) :
    bound D (code D y) j a b := by
  let u := fun i => cuts y b i - cuts y a i
  have he : (∑ t ∈ Ico a b, dot D.u j (primary (code D y) t)) = dot D.u j u := by
    unfold dot
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => by rw [← mul_sum,code_interval _ _ hab])
  let q := ((D.den j:ℝ)+1)
  have hq : 0 ≤ q := by unfold q;positivity
  have hab' : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  have H := dot_error D D.u j u (fun i => ((b:ℝ)-a)*y i) (cut_error y a b)
  rw [eval_scaled] at H
  have H' := (abs_sub_abs_le_abs_sub _ _).trans H
  rw [abs_mul,abs_of_nonneg hab'] at H'
  have hu : q * |(dot D.u j u:ℝ)| ≤
      (D.num j:ℝ)*((b:ℝ)-a) + q*(margin D D.u j:ℝ) := by
    have hl := mul_le_mul_of_nonneg_left H' hq
    have hh := mul_le_mul_of_nonneg_right (h j).2.2 hab'
    unfold q at *
    linarith
  rw [bound,he]
  unfold q at hu
  exact_mod_cast hu

theorem code_mem (h : y ∈ body D) : code D y ∈ space D :=
  ⟨fun t j => ⟨code_primary h t j,code_height h t j,code_diff D y t j⟩,code_bound h⟩

end
end ZeroSeminorm.Encoding
