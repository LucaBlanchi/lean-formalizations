module
public import Proofs.CycleEstimate
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

abbrev complete {G : Type} [Group G] := (Subtype.val : {x : G // x ≠ 1} → G)

theorem clique_sym (G : Type) [Group G] : Sym (complete (G := G)) := by
  refine ⟨Subtype.val_injective,fun i => i.property,fun i =>
    ⟨⟨i.val⁻¹,inv_ne_one.mpr i.property⟩,mul_inv_cancel _⟩,?_⟩
  apply top_unique
  intro g _
  by_cases hg : g = 1
  · rw [hg]; exact Subgroup.one_mem _
  exact Subgroup.subset_closure ⟨⟨g,hg⟩,rfl⟩

theorem clique_card (n : ℕ) :
    Fintype.card {x : Circle (n+1) // x ≠ 1} = n := by
  rw [Fintype.card_subtype_compl (fun x : Circle (n+1) => x = 1),Fintype.card_subtype_eq]
  simp [Circle,ZMod.card]

theorem clique_response (n : ℕ) {w y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    (he : y*(w⁻¹ + n*y) = 1 + (n-1 : ℝ)*y) :
    Response (complete (G := Circle (n+1))) w (n*y) := by
  let f (g : Circle (n+1)) := if g = 1 then 1 else y
  refine ⟨f,by simp [f],fun g => by unfold f;split <;> positivity,
    ⟨1,fun g => by unfold f;split <;> trivial⟩,?_⟩
  intro g
  by_cases hg : g = 1
  · subst g
    have e (i : {x : Circle (n+1) // x ≠ 1}) : f (1 * complete i) = y := by
      rw [one_mul]; exact ite_eq_right i.property
    rw [adj]
    simp only [e,Finset.sum_const,Finset.card_univ,clique_card,nsmul_eq_mul]
    simp [f,mass]
  let i : {x : Circle (n+1) // x ≠ 1} := ⟨g⁻¹,inv_ne_one.mpr hg⟩
  have eq (j : {x : Circle (n+1) // x ≠ 1}) :
      f (g * complete j) = y + (if i = j then 1-y else 0) := by
    have e : g * j.val = 1 ↔ i = j :=
      ⟨fun h => Subtype.ext (inv_eq_of_mul_eq_one_right h),
       fun h => by rw [← h];exact mul_inv_cancel _⟩
    simp only [f,complete,e]
    split <;> ring
  rw [adj]
  simp only [eq,Finset.sum_add_distrib,Fintype.sum_ite_eq,Finset.sum_const,Finset.card_univ,
    clique_card,nsmul_eq_mul,mass,ite_eq_right hg]
  rw [show f g = y by simp [f,hg]]
  linarith

def cliqueEq (n : ℕ) (w y : ℝ) := y + w*n*y^2 - w*(1+(n-1 : ℝ)*y)

theorem clique_param (n : ℕ) (hn : 1 ≤ n) (hd : 100000000 ≤ d) (hs : 20*n ≤ √d) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Window d) ∧
     ∀ w ∈ Window d, 0 < r w ∧ r w ≤ 1/2 ∧
       r w*(w⁻¹ + n*r w) = 1 + (n-1 : ℝ)*r w := by
  have hc : Continuous (fun p : Window d × Icc (0:ℝ) (1/2) => cliqueEq n p.1 p.2) := by
    unfold cliqueEq;fun_prop
  have sn (w : ℝ) (hw : w ∈ Window d) : w*n ≤ 1/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < √d)).mp hw.2
    nlinarith [mul_le_mul_of_nonneg_left hs (window_pos (by linarith : 0 < d) hw).le]
  have hex (w : ℝ) (hw : w ∈ Window d) : ∃ t ∈ Icc (0:ℝ) (1/2), cliqueEq n w t = 0 := by
    have wp := window_pos (by linarith : 0 < d) hw
    have wu := window_small hd hw
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num)
      (show ContinuousOn (cliqueEq n w) _ from (by unfold cliqueEq;fun_prop))
      (show (0:ℝ) ∈ Icc (cliqueEq n w 0) (cliqueEq n w (1/2)) by
        unfold cliqueEq; constructor <;> linarith [sn w hw])
    exact ⟨t,ht,he⟩
  obtain ⟨r,hc',hr⟩ := parameter_root hc hex (by
    intro w hw t ht u hu ht' hu'
    have wp := window_pos (by linarith : 0 < d) hw
    have nn' : 0 ≤ w*n*(t+u) := mul_nonneg (by positivity) (add_nonneg ht.1 hu.1)
    unfold cliqueEq at ht' hu'
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (t-u) * (1-w*(n-1:ℝ)+w*n*(t+u)) = 0 by
      linarith)).resolve_right (by apply ne_of_gt;linarith [sn _ hw])))
  refine ⟨r,hc',?_⟩
  intro w hw
  obtain ⟨⟨ht,ht'⟩,he⟩ := hr _ hw
  have wp := window_pos (by linarith : 0 < d) hw
  refine ⟨ht.lt_of_ne (by intro h; rw [← h] at he; simp [cliqueEq,wp.ne'] at he),ht',?_⟩
  unfold cliqueEq at he
  apply mul_left_cancel₀ wp.ne'
  linear_combination he + r w * mul_inv_cancel₀ wp.ne'

theorem clique_bounds {n w y : ℝ} (hn : 1 ≤ n) (hw : 0 < w) (hu : w ≤ 1/1000)
    (hnw : w*n ≤ 1/2) (hy : 0 < y) (hy' : y ≤ 1/2)
    (he : y*(w⁻¹ + n*y) = 1 + (n-1)*y) :
    (n-1)*w^2/8 ≤ y - rho w ∧ y - rho w ≤ 2*(n-1)*w^2 := by
  have e : y = w + w*(n-1)*y - w*n*y^2 := by
    linear_combination w * he - y * mul_inv_cancel₀ hw.ne'
  have ha : 0 ≤ w*n := mul_nonneg hw.le (by linarith)
  have hl : w/2 ≤ y := by nlinarith [mul_le_mul_of_nonneg_right hnw (sq_nonneg y), mul_nonneg (mul_nonneg hw.le (by linarith : 0 ≤ n-1)) hy.le]
  have hh : y ≤ 2*w := by nlinarith [mul_le_mul_of_nonneg_right hnw hy.le, mul_nonneg ha (sq_nonneg y)]
  let A := 1+w*(y+rho w)
  have rp := rho_pos w
  have al : 1 ≤ A := by unfold A; nlinarith
  have au : A ≤ 2 := by unfold A;nlinarith [rho_le hw]
  have eq : (y - rho w)*A = (n-1)*w*y*(1-y) := by
    unfold A
    linear_combination w * he - w * rho_eq w - (y-rho w) * mul_inv_cancel₀ hw.ne'
  have lo : w/4 ≤ y*(1-y) := by nlinarith
  have mid := mul_le_mul_of_nonneg_left lo (mul_nonneg (sub_nonneg.mpr hn) hw.le)
  have top := mul_le_mul_of_nonneg_left (show y*(1-y) ≤ 2*w by nlinarith)
    (mul_nonneg (sub_nonneg.mpr hn) hw.le)
  have nn' := mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg w)
  constructor
  · apply le_of_mul_le_mul_right _ (by linarith : 0 < A)
    linarith [mul_le_mul_of_nonneg_left au nn']
  · apply le_of_mul_le_mul_right _ (by linarith : 0 < A)
    linarith [mul_le_mul_of_nonneg_left al nn']

end
end SpectralRadii.Walk
