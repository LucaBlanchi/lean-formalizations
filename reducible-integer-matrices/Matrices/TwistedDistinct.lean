module

public import Matrices.TwistedCard
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices

/-- Each bad condition has disjoint translates indexed by the prime field. -/
theorem card_half_of_disjoint_shifts {α β : Type*} [Finite α] [Finite β]
    {p : ℕ} [Fact p.Prime] (hp : 2 * Nat.card β ≤ p)
    (P : α → Prop) (B : β → α → Prop)
    (cover : ∀ x, ¬ P x → ∃ j, B j x)
    (shifts : ∀ j, ∃ t : α → ZMod p → α,
      ∀ x y c d, B j x → B j y → t x c = t y d → x = y ∧ c = d) :
    Nat.card α ≤ 2 * Nat.card {x // P x} := by
  classical
  choose t ht using shifts
  choose i hi using fun x : {x // ¬ P x} => cover x x.property
  let f (z : {x // ¬ P x} × ZMod p) : β × α := (i z.1, t (i z.1) z.1 z.2)
  have hf : Function.Injective f := by
    rintro ⟨x,c⟩ ⟨y,d⟩ he
    obtain ⟨hij,h⟩ := Prod.mk.inj he
    change i x = i y at hij
    change t (i x) x c = t (i y) y d at h
    rw [← hij] at h
    obtain ⟨hxy, rfl⟩ := ht (i x) x y c d (hi x) (hij.symm ▸ hi y) h
    exact Prod.ext (Subtype.ext hxy) rfl
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod] at hc
  have hm := Nat.mul_le_mul_right (Nat.card α) hp
  have hsum := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum] at hsum
  apply Nat.le_of_mul_le_mul_right _ (Fact.out : p.Prime).pos
  nlinarith only [hc, hm, congrArg (· * p) hsum]

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
  [Finite K] [CharP K p] {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}

theorem twisted_hyperplane_shifts (hs : σ ^ Module.finrank (ZMod p) K = 1)
    (L : (ι → K) →ₗ[K] K) (hL : L ≠ 0) (a : K) :
    ∃ t : {x : ι → K // Twisted p σ x} → ZMod p → {x : ι → K // Twisted p σ x},
      ∀ x y c d, L x.val = a → L y.val = a → t x c = t y d → x = y ∧ c = d := by
  obtain ⟨v,hv,hne⟩ : ∃ v, Twisted p σ v ∧ L v ≠ 0 := by
    by_contra! h
    apply hL
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← twisted_span (p := p) (K := K) σ hs,
      Submodule.span_le]
    exact fun x hx => h x hx
  refine ⟨fun x c => ⟨_, x.property.add_scale hv c⟩, fun x y c d hx hy he => ?_⟩
  have he' := congrArg Subtype.val he
  change x.val + algebraMap (ZMod p) K c • v = y.val + algebraMap (ZMod p) K d • v at he'
  have he'' := congrArg L he'
  simp only [map_add, map_smul, hx, hy, smul_eq_mul, add_right_inj] at he''
  have hcd := (algebraMap (ZMod p) K).injective (mul_right_cancel₀ hne he'')
  subst d
  exact ⟨Subtype.ext (add_right_cancel he'), rfl⟩

theorem twisted_distinct_card (hs : σ ^ Module.finrank (ZMod p) K = 1)
    (hp : 2 * Fintype.card ι ^ 2 ≤ p) :
    p ^ Fintype.card ι ≤
      2 * Nat.card {x : {v : ι → K // Twisted p σ v} // Function.Injective x.val} := by
  classical
  rw [← twisted_card hs]
  apply card_half_of_disjoint_shifts (p := p) (β := ι × ι)
    (by simpa only [Fintype.card_prod, Nat.card_eq_fintype_card, pow_two] using hp)
    _ (fun j x => j.1 ≠ j.2 ∧ x.val j.1 = x.val j.2)
  · intro x hx
    unfold Function.Injective at hx
    push Not at hx
    obtain ⟨i,j,hij,hne⟩ := hx
    exact ⟨(i,j),hne,hij⟩
  · rintro ⟨i,j⟩
    by_cases h : i = j
    · exact ⟨fun x _ => x, fun _ _ _ _ hx => (hx.1 h).elim⟩
    let L : (ι → K) →ₗ[K] K := (LinearMap.proj i : (ι → K) →ₗ[K] K) - (LinearMap.proj j : (ι → K) →ₗ[K] K)
    have hL : L ≠ 0 := by
      intro he
      have hh := DFunLike.congr_fun he (Pi.single i (1 : K))
      simp [L, Pi.single_eq_of_ne (Ne.symm h)] at hh
    obtain ⟨t,ht⟩ := twisted_hyperplane_shifts hs L hL 0
    exact ⟨t, fun x y c d hx hy => ht x y c d (sub_eq_zero.mpr hx.2) (sub_eq_zero.mpr hy.2)⟩

end Matrices
