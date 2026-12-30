module

public import Proofs.Geo.BinaryStep
public import Proofs.Geo.SingleZero

/-! Universal threshold in dimension three. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}
lemma three_binary (p : ℕ) [Fact p.Prime] :
    ∃ l : ℕ, 2+3*(l:ℝ) < 6*Real.logb 2 p ∧ ∀ a b : ℕ, 0 < a → 0 < b →
      (sv (ZMod (p^b)) (p^a) 1 : ℝ) ≤ 1 + 3*l*(min a b : ℕ) ∧
      nv ℤ_[p] (p^a) 1 ≤ 1 + 3*l*∑ i ∈ range a, (p:ℝ)⁻¹ ^ i := by
  obtain ⟨l,u,t⟩ := binary_steps p (Fact.out : p.Prime).one_lt
  refine ⟨l,t,fun a b ha hb => ?_⟩
  have d := dvd_pow_self p ha.ne'
  obtain ⟨B,h,e⟩ := u.blocks (1 : ZMod (p^a)) a
  have g := shorten B (order_gt d) h
  constructor
  · apply (g.sv_le (finite p hb) d).trans
    apply (shorten_fee _ _).trans
    rw [mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((e _).trans
      (mul_le_mul_of_nonneg_left (survival_sum _ _ _) (by positivity))) (by norm_num))
  apply (g.nv_le d).trans
  apply (shorten_fee _ _).trans
  rw [←norm_sum_fee,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (e _) (by norm_num))

lemma precision_six (p a : ℕ) [Fact p.Prime] (ha : 6 ≤ a) :
    sv (ZMod p) (p^a) 1 < sv (ZMod (p^6)) (p^a) 1 ∧
    (sv (ZMod p) (p^a) 1 : ℝ) + ((p:ℝ)^5)⁻¹ ≤ nv ℤ_[p] (p^a) 1 := by
  obtain ⟨l,u,t⟩ := three_binary p
  have g := (t a 1 (by omega) (by decide)).1
  rw [min_eq_right (by omega : 1 ≤ a),Nat.cast_one,mul_one,
    congrArg (fun m => sv (ZMod m) (p^a) 1) (pow_one p)] at g
  have e := sv_lower (p:=p) (a:=a) (b:=6) (by omega) (by decide) (dvd_refl _) 0
  rw [min_eq_right ha,pow_zero,one_mul,max_le_iff] at e
  have q : (sv (ZMod p) (p^a) 1 : ℝ) < sv (ZMod (p^6)) (p^a) 1 := by
    refine g.trans_lt (lt_of_lt_of_le ?_ e.2)
    push_cast;linarith
  have h : sv (ZMod p) (p^a) 1 < sv (ZMod (p^6)) (p^a) 1 := by exact_mod_cast q
  have f : (sv (ZMod p) (p^a) 1 : ℝ) + 1 ≤ sv (ZMod (p^6)) (p^a) 1 := by
    exact_mod_cast Nat.succ_le_of_lt h
  refine ⟨h,le_trans ?_ (reduction_volume p 5 (p^a) 1)⟩
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤
    (sv (ZMod (p^6)) (p^a) 1 : ℝ) - sv (ZMod p) (p^a) 1 by linarith))

end CyclicBar.Geo
