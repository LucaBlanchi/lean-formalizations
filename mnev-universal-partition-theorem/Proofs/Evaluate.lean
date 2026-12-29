module

public import Proofs.Layout

@[expose] public noncomputable section

namespace Mnev.Layout
variable {W N K : Type} [Fintype W] [Fintype K]
variable {x : Mark W K → ℝ} {c : Circuit W N K}

lemma add (h : Run (program c) x) (i j k : W) (e : c.gate i = .add j k) :
    memory x i = memory x j + memory x k := by
  have ha := duplicate h (to_gate j i) 3 1 (by decide) (by decide)
    (fun y _ => by simp only [gate,cells,e]; rfl)
  have hb := copy h (to_gate k i) 3 1 2 (by decide) (by decide) (by
    intro y _
    simp only [gate,cells,e]
    change y k = (y j + y k) - y j
    ring)
  have hc := duplicate h (to_gate i i) 3 2 (by decide) (by decide) (by
    intro y hy
    simp only [gate,cells,e]
    have := (hy i).2
    rw [e] at this
    exact this)
  unfold memory
  linarith

lemma mul (h : Run (program c) x) (i j k : W) (e : c.gate i = .mul j k) :
    memory x i = memory x j * memory x k := by
  have ha := duplicate h (to_gate j i) 1 1 (by decide) (by decide)
    (fun y _ => by simp only [gate,cells,e]; rfl)
  have hb := duplicate h (to_gate k i) 3 3 (by decide) (by decide)
    (fun y _ => by simp only [gate,cells,e]; rfl)
  have hu := duplicate h (to_gate j i) 2 2 (by decide) (by decide)
    (fun y _ => by simp only [gate,cells,e]; rfl)
  have hc := duplicate h (to_gate i i) 3 4 (by decide) (by decide) (by
    intro y hy
    simp only [gate,cells,e]
    have := (hy i).2
    rw [e] at this
    exact this)
  have hd := ratio h (gate i) 3 4 (by decide) (by decide) (by
    intro y hy
    simp only [gate,cells,e]
    change (y j*y k)*(1/y j) = 1*y k
    have ne : y j ≠ 0 := (zero_lt_one.trans (hy j).1).ne'
    field_simp)
  rw [ha,hb,hc,hu,val_unit h,one_mul] at hd
  change memory x i * dis x (val j) 1 = memory x k at hd
  rw [← hd,mul_left_comm,inv h, mul_one]

lemma ok (h : Run (program c) x) : c.Ok (memory x) := by
  intro i
  refine ⟨gt h i,?_⟩
  cases e : c.gate i with
  | input => trivial
  | two =>
    have u := duplicate h (to_gate i i) 3 2 (by decide) (by decide) (by
      intro y hy
      simp only [gate,cells,e]
      have := (hy i).2
      rw [e] at this
      exact this)
    exact u.symm.trans (consts h i (.inl e)).1
  | three =>
    have u := duplicate h (to_gate i i) 3 3 (by decide) (by decide) (by
      intro y hy
      simp only [gate,cells,e]
      have := (hy i).2
      rw [e] at this
      exact this)
    exact u.symm.trans (consts h i (.inr e)).2
  | add j k => exact add h i j k e
  | mul j k => exact mul h i j k e

lemma measured (h : Run (program c) x) (k : K) :
    ((program c).test k).output x = sgn (memory x (c.pos k) - memory x (c.neg k)) := by
  have hc := duplicate h (to_test (c.pos k) k) 3 1 (by decide) (by decide) (fun _ _ => rfl)
  rw [memory,memory,← hc,dis,dis,← sub_div,div_eq_mul_inv,sgn_pos' (inv_pos.mpr (scl_pos h))]
  simp only [program,probe,Probe.output,Probe.v]
  congr 1; ring

lemma compile {f : K → MvPolynomial N ℤ} (C : Compiler c f) (z : N → ℝ) :
    ∃ x, Run (program c) x ∧ c.extract (memory x) = z := by
  obtain ⟨y,hy,hz⟩ := C.produce z
  obtain ⟨x,m,o,p⟩ := print_exists hy
  have eq : memory x = y := by
    funext i
    have e : scale x = 1 := p start 1
    rw [memory,dis,e,div_one]
    exact p (val i) 3
  refine ⟨x,⟨m,o,fun j => j.property y hy x p,?_⟩,by rw [eq,hz]⟩
  intro k
  have e : x (M (test k) 2) - x (M (test k) 0) = y (c.pos k) + y (c.neg k) := p (test k) 2
  have d : x (M (val (c.neg k)) 3) - x (M (val (c.neg k)) 0) = y (c.neg k) := p _ _
  simp only [program,probe,Probe.valid,Probe.v]
  linarith [(hy (c.pos k)).1]

end Mnev.Layout
