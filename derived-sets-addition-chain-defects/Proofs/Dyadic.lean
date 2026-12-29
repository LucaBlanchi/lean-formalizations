module

public import Proofs.Chain
import Mathlib.Tactic.Linarith

/-! A uniform compactness argument for normalized addition equations. -/
@[expose] public section
namespace AdditionDefects
open Filter Set Topology

/-- Uniformity over a discrete index by checking finite indices and the end at infinity. -/
theorem uniform_nat {α : Type*} [SemilatticeSup α] [Nonempty α]
    {P : α → ℕ → Prop}
    (tail : ∀ᶠ z : α × ℕ in atTop, P z.1 z.2)
    (fixed : ∀ i, ∀ᶠ n in atTop, P n i) :
    ∀ᶠ n in atTop, ∀ i, P n i := by
  obtain ⟨⟨a, k⟩, h⟩ := eventually_atTop.mp tail
  have sm : ∀ᶠ n in atTop, ∀ i ∈ Iio k, P n i :=
    (eventually_all_finite (finite_Iio k)).mpr fun i _ => fixed i
  filter_upwards [sm, eventually_ge_atTop a] with n hn ge i
  rcases lt_or_ge i k with l|r
  · exact hn i l
  · exact h (n, i) ⟨ge, r⟩

theorem eq_limit {α : Type*} {f g : α → ℝ} {a b : ℝ} {l : Filter α}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    ∀ᶠ n in l, f n = g n → a = b := by
  by_cases e : a = b
  · exact Eventually.of_forall fun _ _ => e
  filter_upwards [(hf.sub hg).eventually_ne (sub_ne_zero.mpr e)] with n hn h
  exact (hn (sub_eq_zero.mpr h)).elim

theorem along_fst {α β : Type*} [Preorder α] [Preorder β] :
    Tendsto (Prod.fst : α × β → α) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_fst

theorem along_snd {α β : Type*} [Preorder α] [Preorder β] :
    Tendsto (Prod.snd : α × β → β) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_snd

theorem vanishing {α : Type*} {f : α → ℝ} {a : ℝ} {l : Filter α}
    (hf : Tendsto f l (𝓝 a)) {i : α → ℕ} (hi : Tendsto i l atTop) :
    Tendsto (fun n => f n / 2 ^ i n) l (𝓝 0) := by
  have hz := tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℝ) by norm_num)).comp hi)
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using hf.mul hz

/-- The factor 2⁻ⁱ may become zero in the limit only for a nonadjacent operand. -/
def Operand (u : ℝ) (i : ℕ) (v : ℝ) : Prop :=
  v = u / 2 ^ i ∨ (i > 1 ∧ v = 0)

theorem one_operand {α : Type*} [SemilatticeSup α] [Nonempty α]
    {f g : α → ℝ} {a b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    ∀ᶠ n in atTop, ∀ j : ℕ, f n = g n / 2 ^ j → Operand b j a := by
  apply uniform_nat
  · have zero := vanishing (hg.comp (along_fst (β := ℕ))) along_snd
    filter_upwards [eq_limit (hf.comp along_fst) zero,
      along_snd.eventually (eventually_gt_atTop 1)] with z hz ht he
    exact .inr ⟨ht, hz he⟩
  · intro j
    filter_upwards [eq_limit hf (hg.div_const (2^j))] with n hn he
    exact .inl (hn he)

/-- Project every two-operand equation onto its limiting values at once.
The two distances may vary arbitrarily with n. -/
theorem two_operands {f g h : ℕ → ℝ} {a b c : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hh : Tendsto h atTop (𝓝 c)) :
    ∀ᶠ n in atTop, ∀ i j : ℕ, f n = g n / 2^i + h n / 2^j →
      ∃ u v, Operand b i u ∧ Operand c j v ∧ a = u + v := by
  apply uniform_nat
  · have hx := (hf.comp (along_fst (β := ℕ))).sub (vanishing (hg.comp along_fst) along_snd)
    filter_upwards [one_operand hx (hh.comp along_fst),
      along_snd.eventually (eventually_gt_atTop 1)] with z hz ht j he
    refine ⟨0, a-0, .inr ⟨ht, rfl⟩, hz j ?_, by ring⟩
    exact sub_eq_iff_eq_add'.mpr he
  · intro i
    filter_upwards [one_operand (hf.sub (hg.div_const (2^i))) hh] with n hn j he
    exact ⟨b / 2^i, a - b / 2^i, .inl rfl, hn j (sub_eq_iff_eq_add'.mpr he), by ring⟩

end AdditionDefects
