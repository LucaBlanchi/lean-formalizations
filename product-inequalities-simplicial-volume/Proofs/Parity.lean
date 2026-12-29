module

public import Proofs.Pivot

@[expose] public section
open Equiv Finset
namespace ProductVolume
noncomputable section

/-- A zero-sum odd list cannot use the entire quadratic budget of the cube. -/
theorem balanced_sq {V : Type*} (S : Finset V) (x : V → ℝ)
    (hx : ∀ i ∈ S, |x i| ≤ 1) (hz : ∑ i ∈ S, x i = 0) (ho : S.card % 2 = 1) :
    (∑ i ∈ S, x i * x i) ≤ (S.card : ℝ) - 1 := by
  let A := S.filter fun i => 0 ≤ x i
  let B := S.filter fun i => ¬0 ≤ x i
  have hc : A.card + B.card = S.card := card_filter_add_card_filter_not _
  have s : ∑ i ∈ A, x i + ∑ i ∈ B, x i = 0 :=
    (sum_filter_add_sum_filter_not S (fun i => 0 ≤ x i) x).trans hz
  have hA : ∑ i ∈ A, x i ≤ A.card := by
    simpa using sum_le_card_nsmul A x 1 (fun i hi =>
      (abs_le.mp (hx i (mem_filter.mp hi).1)).2)
  have hB : -(∑ i ∈ B, x i) ≤ B.card := by
    simpa using sum_le_card_nsmul B (fun i => -x i) 1 (fun i hi => by
      linarith [(abs_le.mp (hx i (mem_filter.mp hi).1)).1])
  have eA : (∑ i ∈ A, x i * x i) ≤ ∑ i ∈ A, x i := by
    exact sum_le_sum fun i hi => mul_le_of_le_one_right (mem_filter.mp hi).2
      (abs_le.mp (hx i (mem_filter.mp hi).1)).2
  have eB : (∑ i ∈ B, x i * x i) ≤ -(∑ i ∈ B, x i) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun i hi => ?_
    have z : x i ≤ 0 := le_of_not_ge (mem_filter.mp hi).2
    nlinarith [(abs_le.mp (hx i (mem_filter.mp hi).1)).1]
  rw [← sum_filter_add_sum_filter_not S (fun i => 0 ≤ x i)]
  change (∑ i ∈ A, x i * x i) + (∑ i ∈ B, x i * x i) ≤ _
  rcases (show 2 * A.card + 1 ≤ S.card ∨ 2 * B.card + 1 ≤ S.card by omega) with a | b
  · have : 2 * (A.card : ℝ) + 1 ≤ S.card := by exact_mod_cast a
    linarith
  · have : 2 * (B.card : ℝ) + 1 ≤ S.card := by exact_mod_cast b
    linarith

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {S : Finset V} {f : Perm V → ℝ}

omit [Fintype V] in
theorem Face.odd_slot (hf : Face S f) (j : V) (hj : j ∉ S)
    (h : S.card % 2 = 0) (σ : Perm V) :
    f σ * f σ + (∑ i ∈ S, f (σ * swap i j) * f (σ * swap i j)) ≤ S.card := by
  let x (i : V) := if i = j then -f σ else f (σ * swap i j)
  have ne (i) (hi : i ∈ S) : x i = f (σ * swap i j) :=
    ite_eq_right (ne_of_mem_of_not_mem hi hj)
  have hz : ∑ i ∈ insert j S, x i = 0 := by
    rw [sum_insert hj, sum_congr rfl ne, hf.closed σ j hj]
    simp [x]
  have hx (i) (_ : i ∈ insert j S) : |x i| ≤ 1 := by
    unfold x
    split
    · rw [abs_neg]
      exact hf.bound _
    · exact hf.bound _
  have b := balanced_sq _ x hx hz (by rw [card_insert_of_notMem hj]; omega)
  rw [sum_insert hj, sum_congr rfl (fun i hi => congrArg (fun y => y * y) (ne i hi)),
    card_insert_of_notMem hj] at b
  simpa [x] using b

theorem Face.energy_odd (hf : Face S f) (j : V) (hj : j ∉ S) (h : S.card % 2 = 0) :
    (S.card + 1 : ℝ) * pair f f ≤ S.card * (Fintype.card (Perm V) : ℝ) := by
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Perm V)))
    fun σ _ => hf.odd_slot j hj h σ
  rw [sum_add_distrib, sum_comm (s := univ) (t := S)] at hsum
  change pair f f + (∑ i ∈ S, pair (shift i j f) (shift i j f)) ≤ _ at hsum
  rw [sum_congr rfl (fun i (_ : i ∈ S) => pair_left_shift i j f f), sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul] at hsum
  change pair f f + _ ≤ _ at hsum
  linarith

theorem Face.energy_bound (hf : Face S f) (j : V) (hj : j ∉ S)
    (d : ℕ) (hd : S.card = d + 1) :
    weight d * pair f f ≤ S.card * (Fintype.card (Perm V) : ℝ) := by
  unfold weight
  split
  · rw [← hd]
    have h : pair f f ≤ (Fintype.card (Perm V) : ℝ) := by
      simpa [pair] using sum_le_card_nsmul univ (fun σ => f σ * f σ) 1 (fun σ _ => by
        obtain ⟨hl,hu⟩ := abs_le.mp (hf.bound σ)
        nlinarith)
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · rw [show d + 2 = S.card + 1 by omega, Nat.cast_add, Nat.cast_one]
    exact hf.energy_odd j hj (by omega)

end
end ProductVolume
