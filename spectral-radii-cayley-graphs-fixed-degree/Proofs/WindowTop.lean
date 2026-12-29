module
public import Proofs.Localize
@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

open Real

theorem steps_one (h : Mark S) : steps S 1 1 = 0 := by
  simp [steps_succ,adj,mass,h.nontriv]

theorem steps_two (h : Mark S) : steps S 2 1 = Fintype.card I := by
  have aux (i : I) : steps S 1 (S i) = 1 := by
    have e : (S i)⁻¹ = S i := inv_eq_of_mul_eq_one_right (h.square i)
    simp [steps_succ,adj,mass,mul_eq_one_iff_inv_eq,e,h.inj.eq_iff]
  rw [steps_succ,adj]
  simp [aux]

theorem trivial_bound (hi : Fintype.card I = 65) (S : I → G) : Bound S 65 :=
  ⟨by norm_num,fun n => by simpa [hi] using steps_bound S n 1⟩

theorem res_bounds (hm : Mark S) (hi : Fintype.card I = 65) {t : ℝ} (ht : 0 < t)
    (hu : t ≤ 1/100000) : t ≤ res S t 1 ∧ res S t 1 ≤ t*(1 + 130*t^2) := by
  have hl := trivial_bound hi S
  have ss := resolvent_sums hm hl ht (by linarith) 1
  have lo := ss.le_tsum 0 fun n _ => mul_nonneg (nn _ _ _) (pow_nonneg ht.le _)
  simp [mass] at lo
  refine ⟨le_mul_of_one_le_right ht.le lo,mul_le_mul_of_nonneg_left ?_ ht.le⟩
  have su := (summable_nat_add_iff 3).mpr ss
  have tail := su.tsum_le_tsum (fun n => calc
    steps S (n+3) 1 * t^(n+3) ≤ 65^(n+3) * t^(n+3) :=
      mul_le_mul_of_nonneg_right (hl.2 _) (by positivity)
    _ = (65*t)^n * (65*t)^3 := by rw [← mul_pow,pow_add]
    _ ≤ (1/2:ℝ)^n * (65*t)^3 := by gcongr; linarith)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ((65*t)^3))
  rw [Summable.tsum_mul_right _ (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at tail
  rw [← ss.sum_add_tsum_nat_add 3]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,steps_zero,mass,ite_true,
    steps_one hm,steps_two hm,hi]
  norm_num at tail ⊢
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg t),sq_nonneg t]

def objective (m : ℕ) (w : ℝ) : ℝ := -((m-1:ℝ)/w)

theorem opt_cont (m : ℕ) {d : ℝ} (hd : 0 < d) : ContinuousOn (objective m) (Window d) := by
  refine (continuousOn_const.div continuousOn_id (fun x hx => ?_)).neg
  exact ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 1 / (4*√d)) hx.1)

theorem test_point (hm : Mark S) (hi : Fintype.card I = 65) {m : ℕ}
    (hd : 10000000000 ≤ (m : ℝ)*65) :
    ∃ t ∈ Domain ((m:ℝ)*65), res S t 1 ∈ Window ((m:ℝ)*65) ∧
      (m:ℝ)/t - (m-1:ℝ) / res S t 1 ≤ 4 * √((m:ℝ)*65) := by
  let D := √((m:ℝ)*65)
  have ds : D^2 = (m:ℝ)*65 := sq_sqrt (by positivity)
  have d0 : 100000 ≤ D := by nlinarith [sqrt_nonneg ((m:ℝ)*65)]
  have dp : 0 < D := by linarith
  let t := 1/D
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1/100000 := by unfold t; gcongr
  have e : t*D = 1 := one_div_mul_cancel dp.ne'
  obtain ⟨h1,h2⟩ := res_bounds hm hi ht hu
  have hb : res S t 1 ≤ 10/D := by
    apply h2.trans
    have h3 : t^2 ≤ (1/100000:ℝ)^2 := by gcongr
    have h4 : 10 / D = t*10 := by unfold t;ring
    rw [h4]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  refine ⟨t,⟨?_,h1.trans hb⟩,⟨le_trans ?_ h1,hb⟩,?_⟩
  · change 1/(8*D) ≤ 1/D
    gcongr;linarith
  · change 1/(4*D) ≤ 1/D
    gcongr;linarith
  · have hpos := ht.trans_le h1
    have aux : (m:ℝ) * (res S t 1 - t) ≤ 2*t := by
      calc
        _ ≤ (m:ℝ)*(t*(1+130*t^2)-t) := by gcongr
        _ = 2*t*(D^2*t^2) := by rw [ds];ring
        _ = _ := by rw [← mul_pow,mul_comm D,e];ring
    change _ ≤ 4 * D
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ t*D from by positivity),
      congrArg (· * res S t 1) e]

theorem top_formula (hm : Mark S) (hi : Fintype.card I = 65) {m : ℕ} [NeZero m]
    (hd : 10000000000 ≤ (m : ℝ)*65) {v : ℝ}
    (ho : IsLeast {y | ∃ w ∈ Window ((m:ℝ)*65), ∃ t ∈ Domain ((m:ℝ)*65),
      res S t 1 = w ∧ y = objective m w + m/t} v) :
    Top (copies m S) v ∧ v ≤ 4 * √((m:ℝ)*65) := by
  obtain ⟨u,hu,hw,hv⟩ := test_point hm hi hd
  have up : v ≤ 4 * √((m:ℝ)*65) := le_trans
    (ho.2 (show _ ∈ _ from ⟨_,hw,u,hu,rfl,show (m:ℝ)/u - (m-1:ℝ) / res S u 1 =
      objective m (res S u 1) + m/u by unfold objective;ring⟩)) hv
  refine ⟨top_of_super (copies_mark hm _) ?_ ?_,up⟩
  · obtain ⟨w,_,t,ht,rfl,rfl⟩ := ho.1
    have hd' : 100000 ≤ √((m:ℝ)*65) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    have tp : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    have tu : t ≤ 10/100000 := ht.2.trans (by gcongr)
    rw [objective,add_comm,← sub_eq_add_neg]
    exact free_upper hm (trivial_bound hi S) tp (by linarith) _
  intro L h
  by_cases hl : L ≤ 4 * √((m:ℝ)*65)
  · obtain ⟨t,ht,_,_,hw,hv⟩ := localize hm hi h (by linarith) hl
    apply le_trans _ hv
    apply ho.2
    exact ⟨_,hw,t,ht,rfl,by unfold objective;ring⟩
  · exact up.trans (le_of_not_ge hl)

end
end SpectralRadii.Walk
