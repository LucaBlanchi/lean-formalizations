module

public import Proofs.Interval

@[expose] public noncomputable section

namespace LampKernel

open scoped ComplexInnerProductSpace
open Classical

abbrev Space (G : Type) := lp (fun _ : G => ℂ) 2

variable {G : Type} [Group G]

/-- Left regular action on complex square summable functions. -/
def reg (g : G) : Space G →ₗ[ℂ] Space G where
  toFun v := ⟨fun h => v (g⁻¹ * h), by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    apply (memℓp_gen_iff hp).2
    exact (Equiv.mulLeft g⁻¹).summable_iff.mpr ((memℓp_gen_iff hp).1 (lp.memℓp v))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reg_apply (g h : G) (v : Space G) :
    reg g v h = v (g⁻¹ * h) := rfl

@[simp] theorem reg_one (v : Space G) : reg 1 v = v := by
  apply lp.ext
  funext h
  simp [reg_apply]

theorem reg_mul (g h : G) (v : Space G) : reg (g*h) v = reg g (reg h v) := by
  apply lp.ext
  funext x
  simp [reg_apply, mul_assoc]

theorem reg_pow (g : G) (n : ℕ) (v : Space G) : (reg g ^ n) v = reg (g^n) v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ' g, Module.End.mul_apply, ih, reg_mul]

theorem reg_inner (g : G) (v w : Space G) : ⟪reg g v, reg g w⟫ = ⟪v,w⟫ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact (Equiv.mulLeft g⁻¹).tsum_eq (fun h => ⟪v h,w h⟫)

theorem reg_adj (g : G) (v w : Space G) : ⟪reg g v, w⟫ = ⟪v,reg g⁻¹ w⟫ := by
  rw [← reg_inner g v, ← reg_mul, mul_inv_cancel, reg_one]

theorem reg_norm (g : G) (v : Space G) : ‖reg g v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), reg_inner, ← norm_eq_sqrt_re_inner]

theorem reg_cont (g : G) : Continuous (reg g) :=
  ((reg g).mkContinuous 1 (by intro x; simp [reg_norm])).continuous

theorem reg_symm {g : G} (h : g*g = 1) : (reg g).IsSymmetric := by
  intro x y
  rw [reg_adj, inv_eq_of_mul_eq_one_left h]

theorem reg_inv {g : G} (h : g*g = 1) (x : Space G) : reg g (reg g x) = x := by
  rw [← reg_mul, h, reg_one]

theorem reg_comm {g h : G} (p : g*h = h*g) (x : Space G) :
    reg g (reg h x) = reg h (reg g x) := by
  rw [← reg_mul, p, reg_mul]

def delta (g : G) : Space G := lp.single 2 g (1 : ℂ)

omit [Group G] in
theorem delta_apply (g h : G) : delta g h = if h = g then 1 else 0 := by
  by_cases hh : h = g
  · subst h; simp [delta, lp.single_apply]
  · simp [delta, lp.single_apply, hh]

omit [Group G] in
theorem delta_inner (g : G) (v : Space G) : ⟪delta g, v⟫ = v g := by
  simp [delta, lp.inner_single_left]

theorem reg_delta (g h : G) : reg g (delta h) = delta (g*h) := by
  apply lp.ext
  funext x
  simp [reg_apply, delta_apply, inv_mul_eq_iff_eq_mul]

omit [Group G] in
theorem inner_delta (g : G) (v : Space G) : ⟪v,delta g⟫ = starRingEnd ℂ (v g) := by
  rw [← inner_conj_symm, delta_inner]

end LampKernel
