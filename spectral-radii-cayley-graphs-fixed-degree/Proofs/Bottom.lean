module
public import Proofs.Cover
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

variable {k : ℕ}

theorem tree_objective (hk : 4 ≤ (k:ℝ)) {w : ℝ} :
    tree k ≤ w⁻¹ + k * rho w := by
  apply le_of_mul_le_mul_right _ (rho_pos w)
  unfold tree
  have he := Real.sq_sqrt (by linarith : 0 ≤ (k:ℝ)-1)
  have hh := sq_nonneg (√((k:ℝ)-1) * rho w - 1)
  rw [sub_sq,mul_pow,he] at hh
  linarith [rho_eq w]

theorem tree_minimum (hk : 4 ≤ (k:ℝ)) :
    ∃ w ∈ Window k, w⁻¹ + k * rho w = tree k := by
  let r := √((k:ℝ)-1)
  let s := √(k:ℝ)
  have he : r^2 = (k:ℝ)-1 := Real.sq_sqrt (by linarith)
  have hs : s^2 = k := Real.sq_sqrt (by positivity)
  have rp : 1 < r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
  have sp : 0 < s := by unfold s; positivity
  have rs : r ≤ s := by nlinarith
  have hr : r⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ rp).le
  have hp : 0 < r := by linarith
  have qp : 0 < r-r⁻¹ := by linarith
  refine ⟨(r-r⁻¹)⁻¹,?_,?_⟩
  · have eq : r*r⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
    change _ ∈ Icc (1/(4*s)) (10/s)
    rw [← one_div]
    constructor
    · rw [div_le_div_iff₀ (by positivity) qp];linarith [inv_pos.mpr hp]
    · rw [div_le_div_iff₀ qp sp]
      have h : s ≤ 2*r := by nlinarith
      apply le_of_mul_le_mul_left _ hp
      nlinarith
  have h : rho (r-r⁻¹)⁻¹ = r⁻¹ := rho_unique (inv_pos.mpr qp) (inv_pos.mpr hp)
    (by rw [inv_inv,sub_add_cancel,inv_mul_cancel₀ hp.ne'])
  rw [h,inv_inv]
  change _ = 2*r
  apply mul_left_cancel₀ hp.ne'
  linear_combination -he + (k-1:ℝ) * mul_inv_cancel₀ hp.ne'

theorem window_sq (hk : 4 ≤ (k:ℝ)) {w : ℝ} (hw : w ∈ Window k) :
    1 ≤ 16*k*w^2 := by
  have h := (div_le_iff₀ (by positivity : 0 < 4*√k)).mp hw.1
  have hh := pow_le_pow_left₀ (by norm_num) h 2
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)] at hh
  linarith

theorem bottom_realization (B M n R : ℕ)
    (hn : 100*log k ≤ (levels n).N) (hd : 100000000 ≤ (k:ℝ))
    (hb : 6 ≤ (B:ℝ)) (hs : 20*B ≤ √k)
    (hm : 64*√k ≤ M) (hm' : 16*(B:ℝ)^2 ≤ M)
    (hsz : 20*((2*digits n+5 : ℕ):ℝ) ≤ √k)
    (hr : (k:ℝ) ≤ 4*R*B)
    (hdeg : R*B + ((2*digits n+3)*(M*2) + 6) ≤ k) :
    ∀ x ∈ Icc (tree k) (tree k + (B-1:ℝ)/512), symDegree k (x/k) := by
  obtain ⟨g,hg,h⟩ := clique_gain B (by exact_mod_cast (show 1 ≤ (B:ℝ) by linarith)) le_rfl hd hs
  have tail := cycles_cover n M hn hd hb hs hm hsz
  have hh := tail.many hd (by linarith) hs hg (by
    intro w hw
    linarith [(h _ hw).2,mul_le_mul_of_nonneg_right hm' (sq_nonneg w),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (sq_nonneg w)]) (by
    intro w hw
    exact le_trans (by have : 0 ≤ (B-1:ℝ) := (by linarith);positivity) (h _ hw).1) R
  let l := R*B + ((2*digits n+3)*(M*2) + 6)
  have rem : k-l+l = k := Nat.sub_add_cancel hdeg
  have eq : ((k-l:ℕ):ℝ) + l = k := by exact_mod_cast rem
  have dp : 0 < (k:ℝ) := by linarith
  intro x hx
  apply hh _ rem _ (free_bundle _ (by linarith) hd hs)
    (continuousOn_const.mul (rho_cont dp)) x
  · have he := sqrt_le_sqrt (show (k:ℝ)-1 ≤ k by linarith)
    unfold tree at hx
    linarith [hx.2]
  · obtain ⟨w,hw,he⟩ := tree_minimum (by linarith : 4 ≤ (k:ℝ))
    refine ⟨w,hw,?_⟩
    change w⁻¹ + ((k-l:ℕ):ℝ)*rho w + l*rho w ≤ x
    linarith [hx.1,congrArg (fun y => y*rho w) eq]
  intro w hw
  change x ≤ w⁻¹ + ((k-l:ℕ):ℝ)*rho w + l*rho w + (R*g w + M*w^2/8)
  have hw2 := window_sq (by linarith : 4 ≤ (k:ℝ)) hw
  have low : (B-1:ℝ)/512 ≤ R*g w := by
    have hu : 1 ≤ 64*R*B*w^2 := by linarith [mul_le_mul_of_nonneg_right hr (sq_nonneg w)]
    linarith [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ (B:ℝ)-1),
      mul_le_mul_of_nonneg_left (h _ hw).1 (Nat.cast_nonneg (α := ℝ) R)]
  linarith [congrArg (fun y => y*rho w) eq,hx.2,tree_objective (w := w)
    (by linarith : 4 ≤ (k:ℝ)),mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (sq_nonneg w)]

end
end SpectralRadii.Walk
