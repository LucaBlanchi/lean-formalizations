module
public import Proofs.Permutations.Ratio

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names

open Equiv Topology
variable {G A : Type} [Group G] {B : ℕ → Type} [∀ p, Fintype (B p)]
    {V : Type} [Fintype V] {π : ∀ p : ℕ, A → B p} {d : (G → A) → (G → A) → ℝ}
    {μ : Set (G → A) → ℝ}

theorem right (A : EReal) {f : ℝ → ℝ} {a : ℝ}
    (h : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun x => A + (f x : EReal)) (𝓝[>] 0) (𝓝 (A + (a : EReal))) := by
  exact (EReal.continuousAt_add (p := (A,(a : EReal)))
    (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr h))

theorem vanish (x y : EReal) (D : ℝ)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ η : ℝ, 0 < η →
      x ≤ y + ((D*r - η*Real.log r : ℝ) : EReal)) : x ≤ y := by
  have ht0 : Tendsto (fun i : ℝ => i) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₁ := right y (ht0.const_mul D)
  rw [mul_zero,EReal.coe_zero,add_zero] at h₁
  apply ge_of_tendsto h₁
  filter_upwards [self_mem_nhdsWithin,ht0.eventually_lt_const zero_lt_one] with r hr hr'
  have h₂ := right y ((ht0.mul_const (Real.log r)).const_sub (D*r))
  rw [zero_mul,sub_zero] at h₂
  exact ge_of_tendsto h₂ (Eventually.mono self_mem_nhdsWithin fun η hη => h r hr hr'.le η hη)

theorem lim_bound {f g : ℕ → EReal} {r : ℝ} (h : ∀ i, f i ≤ g i + (r : EReal)) :
    limsup f atTop ≤ limsup g atTop + (r : EReal) := by
  let c := fun _ : ℕ => (r : EReal)
  have he : limsup c atTop = (r : EReal) := tendsto_const_nhds.limsup_eq
  have ha := EReal.limsup_add_le (u := g) (v := c) (f := atTop)
    (Or.inr (he.trans_ne (EReal.coe_ne_top _))) (Or.inr (he.trans_ne (EReal.coe_ne_bot _)))
  rw [he] at ha
  exact (limsup_le_limsup (show f ≤ᶠ[atTop] g + c from Eventually.of_forall h)).trans ha


end Names

end SoficEntropy.Permutations
