module

public import Proofs.Rounding

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset

/-- After rounding both counts reserve one bounded-degree block to
correct the expansion coordinate. Its unknown speed costs at most its
degree. Both residual margins are still linear in the total degree. -/
lemma reserve {δ ε d x y L C M Z W t : ℝ}
    (p : 0 < δ) (e : 0 < ε) (small : 4*ε ≤ δ^2) (lt : ε < 1)
    (hx : x ≤ 1-δ) (hy : y ∈ Set.Icc δ (1-δ))
    (pd : 0 ≤ d) (big : L+C ≤ ε*d) (l : 0 ≤ L)
    (lo : (1-ε)*M ≤ Z)
    (hz : Z ≤ d*x-2 ∧ d*x-2 ≤ Z+L)
    (hw : W ≤ (d*x-2)*y ∧ (d*x-2)*y ≤ W+L)
    (ht : 0 ≤ t ∧ t ≤ C) :
    ε*d ≤ d*y-W-t ∧ ε*d ≤ (d-M-C)-(d*y-W-t) := by
  let R := d-(d*x-2)
  have r : δ*d ≤ R := by unfold R; linarith [mul_le_mul_of_nonneg_left hx pd]
  have pos := mul_nonneg p.le pd
  have a : 4*ε*d ≤ R*y := by
    linarith [mul_le_mul_of_nonneg_right small pd,mul_le_mul r hy.1 p.le (pos.trans r)]
  have b : 4*ε*d ≤ R*(1-y) := by
    have := mul_le_mul r (show δ ≤ 1-y by linarith [hy.2]) p.le (pos.trans r)
    linarith [mul_le_mul_of_nonneg_right small pd]
  have md : M ≤ d := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
    unfold R at a b
    linarith [mul_nonneg e.le pd,hz.1]
  have z : M ≤ Z+ε*d := by linarith [mul_le_mul_of_nonneg_left md e.le]
  unfold R at a b
  constructor <;> linarith [hw.1,hw.2,ht.1,ht.2,hz.1,mul_nonneg e.le pd]

lemma finish_square {d M C N : ℕ} {x y Z W t ε : ℝ} (p : 0 < ε) (large : 0 < ε*d)
    (enough : N ≤ ε*d) (vertical : ∀ i ≥ N, ∀ v ∈ Set.Icc ε (1-ε), Vertical i (i*v))
    (a : Track false M Z W) (c : Track false C (d*x-Z) t)
    (h : ε*d ≤ d*y-W-t ∧ ε*d ≤ ((d:ℝ)-M-C)-(d*y-W-t)) :
    Track false d (d*x) (d*y) := by
  let i := d-(M+C)
  have cap : M+C ≤ d := by
    exact_mod_cast (show (M:ℝ)+C ≤ d by linarith [h.1,h.2])
  have eq : (i:ℝ) = d-(M:ℝ)-C := by
    unfold i; rw [Nat.cast_sub cap,Nat.cast_add]; ring
  have pi : 0 < (i:ℝ) := by linarith [h.1,h.2]
  have ni : N ≤ i := by
    exact_mod_cast (show (N:ℝ) ≤ i by linarith [h.1,h.2])
  have ei : ε*i ≤ ε*d := mul_le_mul_of_nonneg_left
    (by exact_mod_cast (Nat.sub_le d (M+C))) p.le
  let V := d*y-W-t
  have b := vertical i ni (V/i) ⟨(le_div_iff₀ pi).mpr (ei.trans h.1),
    (div_le_iff₀ pi).mpr (by unfold V; linarith [h.2])⟩
  rw [mul_div_cancel₀ _ pi.ne'] at b
  have q := (a.add c).add (Track.forget b)
  rw [show M+C+i = d from Nat.add_sub_of_le cap,add_zero,add_sub_cancel,
    show W+t+V = d*y by unfold V; ring] at q
  exact q

lemma square_core {δ : ℝ} (p : 0 < δ) (l : δ < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ x ∈ Set.Icc δ (1-δ), ∀ y ∈ Set.Icc δ (1-δ),
      Track false d (d*x) (d*y) := by
  let ε := δ^2 / 4
  have e : 0 < ε := by unfold ε; positivity
  have el : 2*ε < δ := by unfold ε; nlinarith
  have eh : ε < 1 := by linarith
  obtain ⟨⟨a,h,u,pa,ha,la,A,ua⟩,⟨b,j,v,pb,hb,lb,B,vb⟩⟩ := corners e
  have hp := lt_of_lt_of_le (mul_pos (sub_pos.mpr eh) (Nat.cast_pos.mpr pa)) ha
  have jp := lt_of_lt_of_le (mul_pos (sub_pos.mpr eh) (Nat.cast_pos.mpr pb)) hb
  obtain ⟨N,vert⟩ := eventually_atTop.mp (Vertical.compact e (by linarith : 1-ε < 1))
  let C := a+b+6
  filter_upwards [eventually_cover p 2,eventually_cover e (a+(b:ℝ)+C),
    eventually_cover e N,eventually_gt_atTop 0] with d start big enough pd
  intro x hx y hy
  have ap : 0 < (a:ℝ) := by positivity
  have bp : 0 < (b:ℝ) := by positivity
  have lu : u < y*h := by
    have q := mul_le_mul ha hy.1 p.le hp.le
    have t : ε < δ*(1-ε) := by nlinarith [mul_lt_mul_of_pos_right l e]
    linarith [mul_lt_mul_of_pos_right t ap]
  have lv : y*j < v := by
    have q := mul_le_mul lb hy.2 (p.trans_le hy.1).le bp.le
    linarith [mul_lt_mul_of_pos_right el bp]
  have dx : 0 ≤ d*x-2 := by
    linarith [mul_le_mul_of_nonneg_left hx.1 (by positivity : 0 ≤ (d:ℝ))]
  obtain ⟨i,k,hz,hw⟩ := rounded_counts hp jp lu lv dx A.bounds.1 B.bounds.1
  let M := i*a+k*b
  let Z := i*h+k*j
  let W := i*u+k*v
  have mz : (1-ε)*M ≤ Z := by
    unfold M Z
    push_cast
    linarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (i:ℝ)),
      mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (k:ℝ))]
  have z : Z ≤ d*x-2 ∧ d*x-2 ≤ Z + (a+(b:ℝ)) :=
    ⟨hz.1,hz.2.trans (add_le_add le_rfl (add_le_add la lb))⟩
  have w : W ≤ (d*x-2)*y ∧ (d*x-2)*y ≤ W + (a+(b:ℝ)) :=
    ⟨hw.1,hw.2.trans (add_le_add le_rfl (add_le_add A.bounds.2 B.bounds.2))⟩
  obtain ⟨t,c⟩ := correction (d := C) (by unfold C; omega) (x := d*x-Z)
    (by linarith [z.1]) (by unfold C; push_cast; linarith [z.2])
  have pre : Track false M Z W := (A.repeat i).add (B.repeat k)
  exact finish_square e (by positivity) (by rw [mul_comm]; exact enough) vert pre c
    (reserve p e (by unfold ε; linarith) eh hx.2 hy (by positivity)
      (by rw [mul_comm ε]; exact big) (by positivity) mz z w c.bounds)

theorem square {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      Track false d (d*x) (d*y) := by
  let δ := min (min a (1-b)) (1/2)
  have h : 0 < δ := by unfold δ; have := sub_pos.mpr hb; positivity
  have l : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have sub : Set.Icc a b ⊆ Set.Icc δ (1-δ) :=
    Set.Icc_subset_Icc ((min_le_left ..).trans (min_le_left ..))
      (le_sub_comm.mpr ((min_le_left ..).trans (min_le_right ..)))
  filter_upwards [square_core h l] with d hd
  exact fun x hx y hy => hd x (sub hx) y (sub hy)

end Cheeger.Speed
