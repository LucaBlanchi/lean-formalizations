module
public import Proofs.Volume.Five
public import Mathlib.Analysis.Normed.Module.Connected
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

lemma plane {F : ℂ → ℝ} {S : Set ℂ} (hs : S.Finite)
    (h : ∀ (f : ℝ → ℂ) (t : ℝ), AnalyticAt ℝ f t → f t ∉ S →
      HasDerivAt (fun y => F (f y)) 0 t)
    {a b : ℂ} (ha : a ∉ S) (hb : b ∉ S) : F a = F b := by
  have hc : IsPreconnected Sᶜ := (hs.countable.isConnected_compl_of_one_lt_rank (by simp)).2
  refine hc.induction₂ (fun x y => F x = F y) ?_ (fun _ _ _ _ _ _ => Eq.trans)
    (fun _ _ _ _ => Eq.symm) ha hb
  intro x hx
  obtain ⟨δ,hδ,hi⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)] with y hy
  let f (t : ℝ) : ℂ := x+t*(y-x)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (fun u => F (f u)) 0 t := by
    refine h f t (analyticAt_const.add ((Complex.ofRealCLM.analyticAt _).mul analyticAt_const)) (hi ?_)
    rw [Metric.mem_ball,dist_eq_norm]
    unfold f
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by rwa [← dist_eq_norm])
  obtain ⟨c,_,e⟩ := exists_hasDerivAt_eq_slope (fun u => F (f u)) (fun _ => 0)
    zero_lt_one (fun t ht => (he t ht).continuousAt.continuousWithinAt)
      (fun t ht => he t (Ioo_subset_Icc_self ht))
  simpa [f,sub_eq_zero,eq_comm] using e

lemma five_left {z y w : ℂ} (hz : z ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hz' : z ≠ 1) (hy' : y ≠ 1) (hw' : w ≠ 1)
    (hzw : z ≠ w) (hyw : y ≠ w) : five z w = five y w := by
  refine plane (F:=fun a => five a w) (S:={0,1,w}) (by simp) ?_
    (by simp [hz,hz',hzw]) (by simp [hy,hy',hyw])
  intro f t hf h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at h
  exact five_d (f:=f) (g:=fun _ => w) ⟨hf,h.1⟩ ⟨analyticAt_const,hw⟩
    ⟨analyticAt_const.sub hf,sub_ne_zero.mpr (Ne.symm h.2.1)⟩
    ⟨by change AnalyticAt ℝ (fun _ : ℝ => 1-w) t; exact analyticAt_const,sub_ne_zero.mpr hw'.symm⟩ h.2.2

lemma five_swap (z w : ℂ) : five z w = -five w z := by
  have e (a b : ℂ) : D (a/b) = - D (b/a) := by
    by_cases h : b/a = 0
    · have u : a/b = 0 := by rw [← inv_div,h,inv_zero]
      rw [h,u,D_zero rfl,neg_zero]
    rw [← inv_div,D_inv h]
  rw [five,five,e w z,e (w*(1-z)) (z*(1-w)),e (1-z) (1-w)]
  ring

lemma five_zero {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hz' : z ≠ 1) (hw' : w ≠ 1) (hzw : z ≠ w) : five z w = 0 := by
  obtain ⟨y,h₁,h₂⟩ : ∃ y : ℂ, y ≠ w ∧ (y = 2 ∨ y = 3) := by
    by_cases h : (2:ℂ) = w
    · exact ⟨3,by rw [← h]; norm_num,Or.inr rfl⟩
    exact ⟨2,h,Or.inl rfl⟩
  have hy : y ≠ 0 := by rcases h₂ with rfl | rfl <;> norm_num
  have hy' : y ≠ 1 := by rcases h₂ with rfl | rfl <;> norm_num
  have hy₄ : (4:ℂ) ≠ y := by rcases h₂ with rfl | rfl <;> norm_num
  rw [five_left hz hy hw hz' hy' hw' hzw h₁,five_swap,
    five_left hw (by norm_num : (4:ℂ) ≠ 0) hy hw' (by norm_num) hy' h₁.symm hy₄]
  have h : y.im = 0 := by rcases h₂ with rfl | rfl <;> norm_num
  unfold five
  repeat rw [D_zero (by simp [Complex.div_im,Complex.mul_im,h])]
  ring

end ZeroSeminorm.Vol
