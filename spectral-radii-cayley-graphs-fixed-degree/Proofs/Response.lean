module
public import Proofs.OrdinaryTree
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

variable {G I : Type} [Group G] [Fintype I] {S : I → G} {w r s : ℝ}

theorem Response.order (h : Response S w r) (h' : Response S w s)
    (hd : (Fintype.card I : ℝ) < w⁻¹) : r ≤ s := by
  by_contra! hlt
  obtain ⟨f,h1,hp,_,hf⟩ := h'
  have hw : 0 < w⁻¹ := lt_of_le_of_lt (by positivity) hd
  have hh := h.compare (by linarith [h.nonneg]) (add_le_add_right hlt.le w⁻¹) f hp (by
    intro x; rw [hf]
    exact sub_le_self _ (mul_nonneg hw.le (nn S 0 _)))
  rw [hf,h1,mass,ite_eq_left rfl] at hh
  linarith

theorem Response.unique (h : Response S w r) (h' : Response S w s)
    (hd : (Fintype.card I : ℝ) < w⁻¹) : r = s :=
  le_antisymm (h.order h' hd) (h'.order h hd)

theorem res_response (hm : Mark S) {t : ℝ} (ht : 0 < t)
    (h : Fintype.card I * t < (1:ℝ)) (he : res S t 1 = w) :
    Response S w (t⁻¹-w⁻¹) := by
  have hc : Bound S (Fintype.card I) := ⟨by positivity,fun n => steps_bound S n 1⟩
  have hp := res_pos hm hc ht h
  have hw : 0 < w := he ▸ hp 1
  refine ⟨fun g => res S t g / w,by dsimp; rw [he,div_self hw.ne'],fun _ => div_pos (hp _) hw,
    ⟨(t * ∑' n : ℕ, ((Fintype.card I : ℝ) * t)^n)/w,fun g => ?_⟩,?_⟩
  · apply div_le_div_of_nonneg_right _ hw.le
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply (resolvent_sums hm hc ht h g).tsum_le_tsum _ (summable_geometric_of_lt_one (by positivity) h)
    intro n
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (steps_bound _ _ _) (by positivity)
  intro x
  simp only [adj,div_eq_mul_inv,← Finset.sum_mul]
  change adj S (res S t) x / w = _
  rw [eq_sub_of_add_eq' (res_eq hm hc ht h x).symm]
  ring

/-- Root response of a single free involution. -/
def rho (w : ℝ) := (√((w⁻¹)^2 + 4) - w⁻¹) / 2

theorem rho_eq (w : ℝ) : rho w * (w⁻¹ + rho w) = 1 := by
  unfold rho
  nlinarith [Real.sq_sqrt (show 0 ≤ (w⁻¹)^2 + 4 by positivity)]

theorem rho_pos (w : ℝ) : 0 < rho w := by
  unfold rho
  have h := Real.sq_sqrt (show 0 ≤ (w⁻¹)^2 + 4 by positivity)
  nlinarith [Real.sqrt_nonneg ((w⁻¹)^2+4)]

theorem rho_le (hw : 0 < w) : rho w ≤ w := by
  have h := rho_eq w
  rw [← mul_le_mul_iff_left₀ (inv_pos.mpr hw),mul_inv_cancel₀ hw.ne']
  nlinarith [sq_nonneg (rho w)]

theorem rho_unique (hw : 0 < w) (hr : 0 < r) (h : r * (w⁻¹ + r) = 1) : rho w = r := by
  exact (mul_eq_zero.mp (show (rho w - r) * (w⁻¹ + rho w + r) = 0 by nlinarith [rho_eq w])).resolve_right
      (by have := rho_pos w; positivity) |> sub_eq_zero.mp

theorem window_pos (hd : 0 < d) {w : ℝ} (hw : w ∈ Window d) : 0 < w :=
  lt_of_lt_of_le (by positivity : 0 < 1 / (4 * √d)) hw.1

theorem window_small (hd : 100000000 ≤ d) {w : ℝ} (hw : w ∈ Window d) : w ≤ 1/1000 := by
  have hs : 10000 ≤ √d := by rw [Real.le_sqrt (by norm_num) (by linarith)];linarith
  exact hw.2.trans ((div_le_iff₀ (by linarith : 0 < √d)).mpr (by linarith))

theorem rho_cont (hd : 0 < d) : ContinuousOn rho (Window d) := by
  have hi := continuousOn_id.inv₀ (s := Window d) (fun w hw => (window_pos hd hw).ne')
  exact ((((hi.pow 2).add continuousOn_const).sqrt.sub hi).div_const _)

theorem green_lip {a : Bits → ℕ → ℝ} (h : Walks a) (x : Bits) {t u : ℝ}
    (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1/1000) :
    u * green a x u - t * green a x t ≤ 2*(u-t) := by
  have hs (n : ℕ) : u^(n+1)-t^(n+1) ≤ (2*u)^n * (u-t) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h' := mul_le_mul_of_nonneg_left ih ht
      have hq := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (ht.trans htu) (show u ≤ 2*u by linarith) n) (sub_nonneg.mpr htu)
      rw [pow_succ _ (n+1),pow_succ t (n+1),pow_succ (2*u)]
      rw [pow_succ u n] at h' ⊢
      linarith [mul_le_mul_of_nonneg_left hq (ht.trans htu),
        mul_nonneg (pow_nonneg (by linarith : 0 ≤ 2*u) n) (sq_nonneg (u-t))]
  have su := (h.summable x ⟨ht.trans htu,hu⟩).mul_left u
  have st := (h.summable x ⟨ht,htu.trans hu⟩).mul_left t
  have ss := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right (u-t)
  unfold green
  rw [← Summable.tsum_mul_left _ (h.summable x ⟨ht.trans htu,hu⟩),
      ← Summable.tsum_mul_left _ (h.summable x ⟨ht,htu.trans hu⟩),← su.tsum_sub st]
  have e : 2*(u-t) = ∑' n : ℕ, (1/2:ℝ)^n * (u-t) := by
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  rw [e]
  apply (su.sub st).tsum_le_tsum _ ss
  intro n
  change u * (a x n * u^n) - t * (a x n * t^n) ≤ _
  rw [show u*(a x n * u^n) - t*(a x n * t^n) = a x n*(u^(n+1)-t^(n+1)) by ring]
  refine (mul_le_mul_of_nonneg_left (hs n) (h.nonneg _ _)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr htu)
  have := ht.trans htu
  refine (mul_le_mul_of_nonneg_right (h.bound x n) (by positivity : 0 ≤ (2*u)^n)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

end
end SpectralRadii.Walk
