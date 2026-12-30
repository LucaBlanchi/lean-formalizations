module

public import Proofs.Seed

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset Street

variable {G H : Type} [Group G] [Group H] {A : Finset G} {B : Finset H} {r t v : ℝ}

def flipSet : Finset Bit := {on}

lemma flip_nonempty : flipSet.Nonempty := singleton_nonempty _
lemma flip_path (x : Bit) : length flipSet x ≤ 1 := by
  rcases bit x with rfl|rfl
  · simp
  simpa using (Path.step (show on ∈ flipSet from mem_singleton_self _) Path.nil).upper

lemma flip_good : GoodMark flipSet := by
  refine ⟨by simp [flipSet,Ne.symm on_ne],?_,?_⟩
  · intro x hx
    obtain rfl : x = on := mem_singleton.mp hx
    rw [inv_eq_of_mul_eq_one_right on_sq]
    exact mem_singleton_self _
  apply top_unique
  intro x _
  rcases bit x with rfl|rfl
  · exact Subgroup.one_mem _
  exact Subgroup.subset_closure (mem_singleton_self _)

lemma exp_linear (j k : ℕ) : (j:ℝ) ≤ k + 2^j/(2:ℝ)^k := by
  rcases le_total j k with h|h
  · exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  have e := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) a
  rw [pow_add,mul_div_cancel_left₀ _ (by positivity)]
  push_cast
  norm_num at e
  linarith

lemma Block.low (a : Block A r t) (ht : 0 ≤ t) {k : ℕ} (p : 0 < k) (e : t^k ≤ 2)
    (h : HasSpeed (A ×ˢ flipSet) v) : v ≤ 1/(k:ℝ) := by
  obtain ⟨C,c,bd⟩ := a.exp
  let U := A ×ˢ flipSet
  have ne : U.Nonempty := Nonempty.product ⟨1,a.idle⟩ flip_nonempty
  have ub (n : ℕ) : mean U (k*n) (fun z => (length U z:ℝ)) ≤ 1*n + (2+C) := by
    have le (z : G × Bit) : (length U z:ℝ) ≤
        1/(2:ℝ)^n * 2^length A z.1 + ((n:ℝ)+2) := by
      obtain ⟨j,q,l⟩ := a.path_product flip_good flip_nonempty z
      have e : (length U z:ℝ) ≤ length A z.1 + (2:ℝ) := by
        exact_mod_cast (show length U z ≤ length A z.1 + 2 by
          have := flip_path z.2
          have := q.upper
          unfold U
          omega)
      rw [div_mul_eq_mul_div,one_mul]
      linarith [exp_linear (length A z.1) n]
    refine (mean_mono U _ le).trans ?_
    rw [mean_affine U ne _ (fun z => (2:ℝ)^length A z.1),
      mean_first A flip_nonempty _ (fun z => (2:ℝ)^length A z)]
    have s := bd (k*n)
    rw [pow_mul] at s
    have w := s.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e n) c)
    have m := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr w
    rw [div_mul_eq_mul_div,one_mul]
    linarith
  have l : Tendsto (fun n : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_left _ p) tendsto_id
  rw [le_div_iff₀ (by positivity)]
  apply le_of_tendsto_of_tendsto ((h.comp l).mul (tendsto_const_nhds (x := (k:ℝ))))
    (line_limit 1 (2+C))
  filter_upwards [eventually_gt_atTop 0] with n hn
  change mean U (k*n) _ / ((k*n:ℕ):ℝ)*k ≤ _
  rw [Nat.cast_mul,← div_div]
  have hk : (k:ℝ) ≠ 0 := by positivity
  rw [div_right_comm,div_mul_cancel₀ _ hk]
  exact div_le_div_of_nonneg_right (ub n) (by positivity)

lemma Block.track (a : Block A r t) (b : GoodMark B) (ne : B.Nonempty) :
    ∃ (d : ℕ) (h w : ℝ), 0 < d ∧ (1-r)*d ≤ h ∧ h ≤ d ∧
      Track false d h (d*w) ∧ HasSpeed (A ×ˢ B) w := by
  have good := a.good b ne
  obtain ⟨h,s⟩ := sharp_exists (A ×ˢ B)
  obtain ⟨l,u⟩ := sharp_bounds s (a.weight.left B) good.2.1
  have m := Nonempty.product (show A.Nonempty from ⟨1,a.idle⟩) ne
  obtain ⟨w,_,v⟩ := speed_exists m
  exact ⟨_,h,w,card_pos.mpr m,l,u,.inr ⟨card_pos.mpr m,_,_,_,w,good,rfl,s,v,rfl,by simp⟩,v⟩

lemma corners {ε : ℝ} (p : 0 < ε) :
    (∃ (d : ℕ) (h w : ℝ), 0 < d ∧ (1-ε)*d ≤ h ∧ h ≤ d ∧
      Track false d h w ∧ w ≤ ε*d) ∧
    (∃ (d : ℕ) (h w : ℝ), 0 < d ∧ (1-ε)*d ≤ h ∧ h ≤ d ∧
      Track false d h w ∧ (1-ε)*d ≤ w) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have kp : 0 < k := by exact_mod_cast (lt_trans (by positivity : 0 < 1/ε) hk)
  obtain ⟨m,hm⟩ := Seed.slow k
  obtain ⟨n,h,hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (Seed.shrink m).1.le (Seed.shrink m).2).eventually (gt_mem_nhds p)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨L,_,A,a⟩ := (Seed.block m).power n
  constructor
  · obtain ⟨d,x,w,pd,l,u,q,z⟩ := a.track flip_good flip_nonempty
    refine ⟨d,x,d*w,pd,(mul_le_mul_of_nonneg_right (sub_le_sub_left h.le _)
      (by positivity)).trans l,u,q,?_⟩
    have e := a.low (by unfold Seed.pace Seed.degree; positivity) kp hm z
    have i : 1/(k:ℝ) ≤ ε := (div_le_iff₀ (by positivity)).mpr
      (by linarith [(div_lt_iff₀ p).mp hk])
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (e.trans i) (by positivity)
  obtain ⟨D,v,dp,hv,b⟩ := Vertical.fast (by linarith : 1-ε < 1)
  rcases b with ⟨e,_⟩|⟨_,K,i,B,y,g,c,_,s,f,_⟩
  · omega
  have eq : v = y := mul_left_cancel₀ (by positivity : (D:ℝ) ≠ 0) f
  subst y
  have ne := card_pos.mp (by omega : 0 < B.card)
  obtain ⟨d,x,w,pd,l,u,q,z⟩ := a.track g ne
  refine ⟨d,x,d*w,pd,(mul_le_mul_of_nonneg_right (sub_le_sub_left h.le _)
    (by positivity)).trans l,u,q,?_⟩
  rw [mul_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_right (hv.le.trans (a.high g ne s z)) (by positivity)

end Cheeger.Speed
