module
public import Proofs.RealAverage
public import Proofs.Forms
public import Mathlib.Tactic.Linarith

@[expose] public section
open Finset
open scoped BigOperators
namespace SimplexRemoval.AP
variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R] [Fintype R] [DecidableEq R]

def Test (k : J) (g : (J → R) → ℝ) :=
  ∀ (x : J → R) (z : R), g (x + Pi.single k z) = g x

noncomputable def slice (c : J → R) (f : R → ℝ) (x : J → R) :=
  if total x = 0 then (Fintype.card R : ℝ) * f (coord c x) else 0

theorem slice_shift (c : J → R) (f : R → ℝ) (k : J) (x : J → R) :
    𝔼 z : R, slice c f (x + Pi.single k z) = f (form c k x) := by
  have he (z : R) : slice c f (x + Pi.single k z) =
      if z = -total x then (Fintype.card R : ℝ) * f (form c k x) else 0 := by
    unfold slice
    rw [total_add,total_step,coord_add,coord_step]
    by_cases hz : z = -total x
    · simp [hz,form,sub_eq_add_neg]
    · simp [hz,show total x + z ≠ 0 from fun e => hz (eq_neg_of_add_eq_zero_right e)]
  simp only [he]
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq']
  have hp : (0:ℝ) < Fintype.card R := by positivity
  field_simp

theorem marginal (c : J → R) (f : R → ℝ) {k : J} {g : (J → R) → ℝ} (hg : Test k g) :
    𝔼 x, slice c f x * g x = 𝔼 x, f (form c k x) * g x := by
  have shift (z : R) : 𝔼 x, slice c f (x + Pi.single k z) * g x =
      𝔼 x, slice c f x * g x :=
    Fintype.expect_equiv (Equiv.addRight (Pi.single k z)) _ _ fun x => by
      rw [Equiv.coe_addRight,hg]
  calc
    _ = 𝔼 z : R, 𝔼 x, slice c f (x + Pi.single k z) * g x := by simp [shift]
    _ = _ := by
      rw [expect_comm]
      apply expect_congr rfl
      intro x _
      rw [← expect_mul,slice_shift]

theorem mass {c : J → R} {i j : J} (hc : c j = c i + 1) (f : R → ℝ) :
    𝔼 x, slice c f x = 𝔼 a, f a := by
  have h := marginal c f (k := i) (g := fun _ => 1) (fun _ _ => rfl)
  simpa using h.trans (by simpa using form_uniform hc i f :
    (𝔼 x, f (form c i x) * 1) = 𝔼 a, f a)

attribute [local instance] SimplexRemoval.realCharZero in
noncomputable def density (c : J → R) (f : R → ℝ) (x : J → R) :=
  slice c f x / (𝔼 a, f a)

omit [Fintype R] [DecidableEq R] in
def OnFaces (c : J → R) (A : Set R) (q : (J → R) → ℝ) : Prop :=
  ∀ x, q x ≠ 0 → ∀ i, form c i x ∈ A

attribute [local instance] SimplexRemoval.realCharZero in
def Marginals (c : J → R) (ν : R → ℝ) (M : ℝ) (q : (J → R) → ℝ) : Prop :=
  ∀ k, ∀ g : (J → R) → ℝ, Test k g → (∀ x, 0 ≤ g x) →
    (𝔼 x, q x * g x) ≤ M * 𝔼 x, ν (form c k x) * g x

theorem probability {c : J → R} {i j : J} (hc : c j = c i + 1)
    {ν f : R → ℝ} (hf : ∀ a, 0 ≤ f a) (hν : ∀ a, f a ≤ ν a)
    {A : Set R} (ha : ∀ a, f a ≠ 0 → a ∈ A) {δ : ℝ}
    (hδ : 0 < δ) (hav : δ ≤ 𝔼 a, f a) :
    (∀ x, 0 ≤ density c f x) ∧ (𝔼 x, density c f x) = 1 ∧
    OnFaces c A (density c f) ∧ Marginals c ν (1/δ) (density c f) := by
  have pos := hδ.trans_le hav
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    apply div_nonneg _ pos.le
    unfold slice; split
    · exact mul_nonneg (by positivity) (hf _)
    · exact le_rfl
  · unfold density
    rw [← expect_div,mass hc,div_self pos.ne']
  · intro x h k
    by_cases hz : total x = 0
    · rw [form,hz,mul_zero,sub_zero]
      exact ha _ (fun he => h (by simp [density,slice,he]))
    · exact (h (by simp [density,slice,hz])).elim
  · intro k g hg hpos
    rw [mul_expect]
    have eq (x) : density c f x * g x = (1/(𝔼 a, f a)) * (slice c f x * g x) := by
      unfold density; ring
    simp only [eq]
    rw [← mul_expect,marginal c f hg,mul_expect]
    apply expect_le_expect
    intro x _
    exact mul_le_mul (one_div_le_one_div_of_le hδ hav)
      (mul_le_mul_of_nonneg_right (hν _) (hpos _))
      (mul_nonneg (hf _) (hpos _)) (by positivity)

end SimplexRemoval.AP
