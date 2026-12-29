module

public import Proofs.Evaluate

@[expose] public noncomputable section

namespace Mnev.Layout
variable {W N K : Type} [Fintype W] [Fintype K]
variable {x : Mark W K → ℝ} {c : Circuit W N K}

omit [Fintype W] [Fintype K] in
lemma zero (x : Mark W K → ℝ) (i : Tag W K) : dis x i 0 = 0 := by simp [dis]

lemma next (h : Run (program c) x) (i : Tag W K) {a b : Fin 5} (ab : a < b)
    (lt : num (start : Tag W K) < num i ∨ (i = start ∧ 0 < a))
    (e : ∀ y, c.Ok y → cells c y i b = cells c y i a + 1) :
    dis x i b = dis x i a + 1 := by
  have lu : M start 0 < M i a := by
    rcases lt with z|⟨rfl,z⟩
    · exact before z _ _
    exact inside _ z
  let r : Rule (Mark W K) := ⟨_,M start 1,_,M i b,none,inside _ (by decide),inside _ ab,
    lu,by simp⟩
  have hr : Allowed c r := by
    intro y hy v hv
    have := e y hy
    have hf : v (M start 1) - v (M start 0) = 1 := hv start 1
    change v (M i b) - v (M i a) = v (M start 1) - v (M start 0)
    linarith [hv i b,hv i a]
  have z : x (M i b) - x (M i a) = scale x := h.follows ⟨r,hr⟩
  unfold dis
  have := (scl_pos h).ne'
  field_simp
  linarith

lemma normal_row (h : Run (program c) x) (i : Tag W K)
    (std : ∀ y, c.Ok y → cells c y i = row5 1 2 3 4) (s : Fin 5) :
    dis x i s = row5 1 2 3 4 s := by
  have split : num (start : Tag W K) < num i ∨ i = start := by
    rcases Nat.eq_zero_or_pos (num i) with e|e
    · exact .inr (num_inj e)
    exact .inl e
  have d1 : dis x i 1 = 1 := by
    rcases split with e|rfl
    · exact (duplicate h e 1 1 (by decide) (by decide) (fun y hy => by rw [std y hy]; rfl)).trans (unit h)
    exact unit h
  have d2 := next h i (show (1 : Fin 5) < 2 by decide)
    (split.imp_right fun e => ⟨e,by decide⟩) (by
      intro y hy; rw [std y hy]; change (2 : ℝ) = 1+1; norm_num)
  have d3 := next h i (show (2 : Fin 5) < 3 by decide)
    (split.imp_right fun e => ⟨e,by decide⟩) (by
      intro y hy; rw [std y hy]; change (3 : ℝ) = 2+1; norm_num)
  have d4 := next h i (show (3 : Fin 5) < 4 by decide)
    (split.imp_right fun e => ⟨e,by decide⟩) (by
      intro y hy; rw [std y hy]; change (4 : ℝ) = 3+1; norm_num)
  fin_cases s
  · exact zero _ _
  · exact d1
  · change dis x i 2 = 2; linarith
  · change dis x i 3 = 3; linarith
  · change dis x i 4 = 4; linarith

lemma inverse (h : Run (program c) x) (i : W) : dis x (val i) 1 = 1/memory x i :=
  (eq_div_iff (zero_lt_one.trans (gt h i)).ne').mpr ((mul_comm _ _).trans (inv h i))

lemma full_row (h : Run (program c) x) (t : Tag W K) (s : Fin 5) :
    dis x t s = cells c (memory x) t s := by
  rcases t with _|i|i|k
  · exact normal_row h start (fun _ _ => rfl) s
  · fin_cases s
    · exact zero _ _
    · exact inverse h i
    · exact val_unit h i
    · rfl
    exact next h (val i) (show (3 : Fin 5) < 4 by decide) (.inl (to_val i)) (fun _ _ => rfl)
  · change dis x (gate i) s = gateRow (memory x) (c.gate i) s
    have hl := (to_val (K := K) i).trans (to_gate i i)
    cases e : c.gate i with
    | input | two | three =>
      exact normal_row h (gate i) (fun y _ => by simp [gate,cells,e,gateRow]) s
    | add j k =>
      have d1 := duplicate h (to_gate j i) 3 1 (by decide) (by decide)
        (fun y _ => by simp only [gate,cells,e]; rfl)
      have d2 := duplicate h (to_gate i i) 3 2 (by decide) (by decide) (by
        intro y hy; simp only [gate,cells,e]
        have := (hy i).2; rw [e] at this; exact this)
      have eq := d2.trans (add h i j k e)
      have d3 := next h (gate i) (show (2 : Fin 5) < 3 by decide) (.inl hl)
        (fun y _ => by simp only [gate,cells,e]; rfl)
      have d4 := next h (gate i) (show (3 : Fin 5) < 4 by decide) (.inl hl) (by
        intro y _; simp only [gate,cells,e]; change y j+y k+2 = y j+y k+1+1; ring)
      fin_cases s
      · exact zero _ _
      · exact d1
      · exact eq
      · exact d3.trans (by rw [eq]; rfl)
      · change dis _ _ 4 = memory x j + memory x k + 2; linarith
    | mul j k =>
      fin_cases s
      · exact zero _ _
      · exact (duplicate h (to_gate j i) 1 1 (by decide) (by decide)
          (fun y _ => by simp only [gate,cells,e]; rfl)).trans (inverse h j)
      · exact (duplicate h (to_gate j i) 2 2 (by decide) (by decide)
          (fun y _ => by simp only [gate,cells,e]; rfl)).trans (val_unit h j)
      · exact duplicate h (to_gate k i) 3 3 (by decide) (by decide)
          (fun y _ => by simp only [gate,cells,e]; rfl)
      exact (duplicate h (to_gate i i) 3 4 (by decide) (by decide) (by
        intro y hy; simp only [gate,cells,e]; have := (hy i).2; rw [e] at this; exact this)).trans
        (mul h i j k e)
  · have d1 := duplicate h (to_test (c.pos k) k) 3 1 (by decide) (by decide) (fun _ _ => rfl)
    have d2 := copy h (to_test (c.neg k) k) 3 1 2 (by decide) (by decide)
      (fun y _ => by change y (c.neg k) = y (c.pos k)+y (c.neg k)-y (c.pos k); ring)
    have hl := (to_val (c.neg k)).trans (to_test (c.neg k) k)
    have d3 := next h (test k) (show (2 : Fin 5) < 3 by decide) (.inl hl) (fun _ _ => rfl)
    have d4 := next h (test k) (show (3 : Fin 5) < 4 by decide) (.inl hl) (by
      intro y _; change y (c.pos k)+y (c.neg k)+2 = y (c.pos k)+y (c.neg k)+1+1; ring)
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
  · rintro ⟨r,hr⟩
    have := hr y hy _ px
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
