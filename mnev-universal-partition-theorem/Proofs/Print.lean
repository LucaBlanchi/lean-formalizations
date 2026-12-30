module

public import Proofs.Evaluate

@[expose] public noncomputable section

namespace Mnev.Layout
variable {W N K : Type} [Fintype W] [Fintype K]
variable {x : Mark W K → ℝ} {c : Circuit W N K}

omit [Fintype W] [Fintype K] in
lemma zero (x : Mark W K → ℝ) (i : Tag W K) : dis x i 0 = 0 := by simp [dis]

lemma inverse (h : Run (program c) x) (i : W) : dis x (val i) 1 = 1/memory x i :=
  (eq_div_iff (zero_lt_one.trans (gt h i)).ne').mpr ((mul_comm _ _).trans (inv h i))

lemma full_row (h : Run (program c) x) (t : Tag W K) (s : Fin 5) :
    dis x t s = cells c (memory x) t s := by
  rcases t with _|i|i|k
  · have a := next h start 1 2 (by decide) (by decide) rfl
    have b := next h start 2 3 (by decide) (by decide) rfl
    have d := next h start 3 4 (by decide) (by decide) rfl
    fin_cases s
    · exact zero _ _
    · exact unit h
    · change dis x start 2 = 2; linarith [unit h]
    · change dis x start 3 = 3; linarith [unit h]
    · change dis x start 4 = 4; linarith [unit h]
  · fin_cases s
    · exact zero _ _
    · exact inverse h i
    · exact val_unit h i
    · rfl
    exact next h (val i) 3 4 (by decide) (by decide) rfl
  · change dis x (gate i) s = gateRow (memory x) (c.gate i) s
    cases e : c.gate i with
    | input | two | three =>
      obtain ⟨a,b,d,f⟩ := consts h i (by rw [gate,instructions,e])
      fin_cases s
      · exact zero _ _
      · exact a
      · exact b
      · exact d
      · exact f
    | add j k =>
      have d1 := duplicate h (j := gate i) (to_gate j i) 3 1 (by decide) (by decide) 0
        (by simp only [gate,instructions,e]; rfl)
      have d2 := duplicate h (j := gate i) (to_gate i i) 3 2 (by decide) (by decide) 4
        (by simp only [gate,instructions,e]; rfl)
      have eq := d2.trans (add h i j k e)
      have d3 := next h (gate i) 2 3 (by decide) (by decide) (by simp only [gate,instructions,e]; rfl)
      have d4 := next h (gate i) 3 4 (by decide) (by decide) (by simp only [gate,instructions,e]; rfl)
      fin_cases s
      · exact zero _ _
      · exact d1
      · exact eq
      · exact d3.trans (by rw [eq]; rfl)
      · change dis _ _ 4 = memory x j + memory x k + 2; linarith
    | mul j k =>
      fin_cases s
      · exact zero _ _
      · exact (duplicate h (j := gate i) (to_gate j i) 1 1 (by decide) (by decide) 0
        (by simp only [gate,instructions,e]; rfl)).trans (inverse h j)
      · exact (duplicate h (j := gate i) (to_gate j i) 2 2 (by decide) (by decide) 1
        (by simp only [gate,instructions,e]; rfl)).trans (val_unit h j)
      · exact duplicate h (j := gate i) (to_gate k i) 3 3 (by decide) (by decide) 2
          (by simp only [gate,instructions,e]; rfl)
      exact (duplicate h (j := gate i) (to_gate i i) 3 4 (by decide) (by decide) 4
        (by simp only [gate,instructions,e]; rfl)).trans (mul h i j k e)
  · have d1 := duplicate h (to_test (c.pos k) k) 3 1 (by decide) (by decide) 0 rfl
    have d2 := copy h (to_test (c.neg k) k) 3 1 2 (by decide) (by decide) 1 rfl
    have d3 := next h (test k) 2 3 (by decide) (by decide) rfl
    have d4 := next h (test k) 3 4 (by decide) (by decide) rfl
    fin_cases s
    · exact zero _ _
    · exact d1
    · change dis x (test k) 2 = dis x (val (c.pos k)) 3 + dis x (val (c.neg k)) 3; linarith
    · change dis x (test k) 3 = dis x (val (c.pos k)) 3 + dis x (val (c.neg k)) 3 + 1; linarith
    · change dis x (test k) 4 = dis x (val (c.pos k)) 3 + dis x (val (c.neg k)) 3 + 2; linarith

lemma read_cell (h : Run (program c) x) (i : Tag W K) (s : Fin 5) :
    x (M i s) = x (M i 0) + scale x * cells c (memory x) i s := by
  rw [← full_row h,dis,mul_div_cancel₀ _ (scl_pos h).ne',add_sub_cancel]

lemma reconstruct {y : W → ℝ} (hy : c.Ok y) {d : ℝ} (hd : 0 < d)
    (hx : StrictMono x) (ho : x ⊥ = 0)
    (cell : ∀ i j, x (M i j) - x (M i 0) = d * cells c y i j) :
    Run (program c) x ∧ memory x = y := by
  have w : scale x = d := by
    exact (cell start 1).trans (mul_one _)
  have px : prints c y (fun t => x t / d) := by
    intro i j
    rw [← sub_div,cell,mul_div_cancel_left₀ _ hd.ne']
  refine ⟨⟨hx,ho,?_,?_⟩,?_⟩
  · intro j
    have := follows_print hy px j
    let r := (program c).rule j
    change r.holds _ at this
    change r.holds _
    unfold Rule.holds at this ⊢
    cases e : r.mode <;> rw [e] at this <;> field_simp at this <;> exact this
  · intro k
    have e : x (M (test k) 2) - x (M (test k) 0) = d * (y (c.pos k) + y (c.neg k)) := cell _ _
    have f : x (M (val (c.neg k)) 3) - x (M (val (c.neg k)) 0) = d * y (c.neg k) := cell _ _
    simp only [program,probe,Probe.valid,Probe.v]
    nlinarith [(hy (c.pos k)).1]
  · funext i
    rw [memory,dis,w,cell,mul_div_cancel_left₀ _ hd.ne']
    rfl

end Mnev.Layout
