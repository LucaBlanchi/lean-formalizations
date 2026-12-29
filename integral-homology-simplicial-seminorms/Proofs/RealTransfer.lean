module

public import Proofs.IntegralBar
public import Proofs.Alternation

@[expose] public section

namespace ZeroSeminorm.Digits

open Filter Bar
open scoped Classical
noncomputable section

variable {E K : Type} [Group E] [Group K] {j : E →* K} {n b : ℕ}

theorem concrete_bd : (bd E n).toLinearMap = lower E ℝ n := by
  apply on_simplex
  intro t
  rw [lower_simplex]
  exact bd_gen t

theorem concrete_push : (induced j n).toLinearMap = pushed ℝ j n := by
  apply on_simplex
  intro t
  rw [pushed_simplex]
  exact induced_gen _ _

theorem induced_contract (j : E →* K) (x : C E n) : ‖induced j n x‖ ≤ ‖x‖ := by
  have hh : ∀ a, ‖(induced j n).toLinearMap (Chain.basis a)‖ ≤ 1 := by
    intro a
    rw [ContinuousLinearMap.coe_coe,← gen_unit,induced_gen,norm_gen]
  exact (Chain.bound hh x).trans (by rw [one_mul])

namespace Charts
variable (p : Charts j b)

def raw (n m : ℕ) : C K n →ₗ[ℝ] C E n := p.transfer ℝ n m

theorem raw_basis (x : Fin n → K) (m) :
    p.raw n m (Chain.basis x) = ∑ l, gen (p.coord m l ∘ unitTuple x) := by
  change p.transfer ℝ n m (Finsupp.single x 1) = _
  rw [transfer,Finsupp.linearCombination_single,one_smul]
  rfl

theorem raw_bound (x : C K n) (m) : ‖p.raw n m x‖ ≤ ((b^m:ℕ):ℝ)*‖x‖ := by
  apply Chain.bound
  intro y
  rw [p.raw_basis]
  exact (norm_sum_le _ _).trans (by simp)

def normalized (n m : ℕ) : C K n →ₗ[ℝ] C E n :=
  (((b^m:ℕ):ℝ)⁻¹) • p.raw n m

include p in
theorem positive (m : ℕ) : 0 < ((b^m:ℕ):ℝ) := by
  exact_mod_cast pow_pos p.pos m

theorem normalized_bound (x : C K n) (m) : ‖p.normalized n m x‖ ≤ ‖x‖ := by
  rw [normalized,LinearMap.smul_apply,norm_smul,norm_inv,Real.norm_natCast,inv_mul_le_iff₀ (p.positive _)]
  exact p.raw_bound x m

theorem normalized_id (x : C E n) :
    ∀ᶠ m in atTop, p.normalized n m (induced j n x) = x := by
  filter_upwards [p.transfer_id (R:=ℝ) (n:=n) x] with m he
  have h : p.raw n m (induced j n x) = ((b^m:ℕ):ℝ) • x := by
    rw [← concrete_push] at he
    exact he
  rw [normalized,LinearMap.smul_apply,h,inv_smul_smul₀ (p.positive _).ne']

theorem normalized_bd (x : C K (n+1)) :
    ∀ᶠ m in atTop, p.normalized n m (bd K n x) = bd E n (p.normalized (n+1) m x) := by
  filter_upwards [p.transfer_bd (R:=ℝ) (n:=n) x] with m he
  rw [← concrete_bd,← concrete_bd] at he
  have h : p.raw n m (bd K n x) = bd E n (p.raw (n+1) m x) := he
  rw [normalized,normalized,LinearMap.smul_apply,LinearMap.smul_apply,h,map_smul]

end Charts

def cost (x : C E n) := sInf (Set.range fun y => ‖x - bd E n y‖)

theorem cost_le (x : C E n) (y) : cost x ≤ ‖x - bd E n y‖ :=
  csInf_le ⟨0,fun _ ⟨_,h⟩ => h ▸ norm_nonneg _⟩ ⟨y,rfl⟩

theorem le_cost (x : C E n) (a : ℝ) (h : ∀ y, a ≤ ‖x - bd E n y‖) : a ≤ cost x :=
  le_csInf (Set.range_nonempty _) (fun _ ⟨y,hy⟩ => hy ▸ h y)

theorem cost_preserved (p : Charts j b) (x : C E n) : cost (induced j n x) = cost x := by
  apply le_antisymm
  · apply le_cost
    intro y
    apply (cost_le _ (induced j (n+1) y)).trans
    rw [← induced_bd,← map_sub]
    exact induced_contract _ _
  · apply le_cost
    intro y
    obtain ⟨m,hm,hm'⟩ := ((p.normalized_id x).and (p.normalized_bd y)).exists
    have hh := p.normalized_bound (induced j n x - bd K n y) m
    rw [map_sub,hm,hm'] at hh
    exact (cost_le _ _).trans hh

end
end ZeroSeminorm.Digits
