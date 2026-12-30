module

public import Proofs.BiasNormalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} [NeZero j] {Q : Mat ι}

omit [DecidableEq ι] in
theorem update_sum (g : (V → ι) → ℂ) (i : V) :
    (∑ w, ∑ x, g (update w i x)) = Fintype.card ι * ∑ w, g w := by
  let f (z : (V → ι) × ι) := (update z.1 i z.2,z.1 i)
  have he : Involutive f := fun z => by simp [f,update_idem]
  have hh := Equiv.sum_comp he.toPerm (fun z : (V → ι) × ι => g z.1)
  simp only [Fintype.sum_prod_type,Involutive.coe_toPerm,f,sum_const,card_univ,nsmul_eq_mul,
    ←Finset.mul_sum] at hh
  exact hh

omit [DecidableEq ι] in
theorem update_pair_sum (g : (V → ι) → ℂ) (i k : V) :
    (∑ w, ∑ x, ∑ y, g (update (update w i x) k y)) =
    (Fintype.card ι:ℂ)^2 * ∑ w, g w := by
  rw [update_sum (fun w => ∑ y, g (update w k y)),update_sum,sq,mul_assoc]

theorem bilinear (Q : Mat ι) (f g : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖∑ x, ∑ y, f x * (Q x y * g y)‖ ≤ Fintype.card ι * ‖Q‖ := by
  have ha (r : ι → ℂ) (hr : ∀ i, ‖r i‖ ≤ 1) : ∑ i, ‖r i‖^2 ≤ Fintype.card ι := by
    refine (sum_le_sum (s:=univ) (fun i _ => pow_le_one₀ (norm_nonneg _) (hr i) (n:=2))).trans_eq ?_
    simp
  simp_rw [←Finset.mul_sum]
  change ‖∑ i, f i * (Q *ᵥ g) i‖ ≤ _
  refine (norm_sum_le ..).trans ?_
  simp_rw [norm_mul]
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖f i‖) (fun i => ‖(Q *ᵥ g) i‖)
  have hh := hs.trans (mul_le_mul (ha f hf)
    ((col_bound Q g).trans (mul_le_mul_of_nonneg_left (ha g hg) (sq_nonneg _)))
    (by positivity) (Nat.cast_nonneg _))
  exact le_of_sq_le_sq (hh.trans_eq (by ring)) (by positivity)

def repeated (f : Fin j → V) (x : Fin j) :=
  ∃ y : Fin j, y ≠ x ∧ ((f y = f x ∧ f (y+1) = f (x+1)) ∨
    (f y = f (x+1) ∧ f (y+1) = f x))

def proper (f : Fin j → V) := ∀ i, f i ≠ f (i+1)

omit [Fintype V] [Fintype ι] [DecidableEq ι] in
theorem split_edges {f : Fin j → V} (hp : proper f) (i : Fin j) (hi : ¬repeated f i)
    (Q : Mat ι) (hq : Phases Q) (w : V → ι) :
    ∃ r s : ι → ℂ, (∀ x, ‖r x‖ ≤ 1) ∧ (∀ y, ‖s y‖ ≤ 1) ∧
      ∀ x y, edges Q ((update (update w (f i) x) (f (i+1)) y) ∘ f) = r x * (Q x y * s y) := by
  let U := (univ : Finset (Fin j)).erase i
  let S := U.filter (fun k => f k ≠ f (i+1) ∧ f (k+1) ≠ f (i+1))
  let T := U \ S
  let term (v : V → ι) (k : Fin j) := Q (v (f k)) (v (f (k+1)))
  have hb (v : V → ι) (D : Finset (Fin j)) : ‖∏ k ∈ D, term v k‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hq.norm_le ..)
  refine ⟨fun x => ∏ k ∈ S, term (update w (f i) x) k,
    fun y => ∏ k ∈ T, term (update w (f (i+1)) y) k,fun _ => hb ..,fun _ => hb ..,?_⟩
  intro x y
  let v := update (update w (f i) x) (f (i+1)) y
  have h1 (k : Fin j) (hk : k ∈ S) : term v k = term (update w (f i) x) k := by
    obtain ⟨h1,h2⟩ := (mem_filter.mp hk).2
    simp [v,term,update_of_ne h1,update_of_ne h2]
  have h2 (k : Fin j) (hk : k ∈ T) : term v k = term (update w (f (i+1)) y) k := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hk
    have hc := (mem_erase.mp ha).1
    have hd : ¬ (f k ≠ f (i+1) ∧ f (k+1) ≠ f (i+1)) := fun h => hb (mem_filter.mpr ⟨ha,h⟩)
    push Not at hd
    have he : f k ≠ f i := fun h => hi ⟨k,hc,Or.inl ⟨h,hd (h.symm ▸ hp i)⟩⟩
    have hf : f (k+1) ≠ f i := by
      intro h
      by_cases hg : f k = f (i+1)
      · exact hi ⟨k,hc,Or.inr ⟨hg,h⟩⟩
      exact hp i (h.symm.trans (hd hg))
    simp [v,update_comm (hp i),term,update_of_ne he,update_of_ne hf]
  change (∏ k, term v k) = _
  rw [←mul_prod_erase _ _ (mem_univ i),←prod_sdiff (show S ⊆ U from filter_subset _ U),
    prod_congr rfl h1,prod_congr rfl h2]
  have hh : term v i = Q x y := by simp [term,v,update_of_ne (hp i)]
  rw [hh];ring


end Bias

end ManovaMoments
