module

public import Proofs.Graded

@[expose] public section

open scoped Simplicial
open Finset Module
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {K : Type v} [Field K] {m : ℕ}

theorem betti_eq (A : X.Subcomplex) (α : homology K A m) (c : Chains K X m)
    (h : (relations K A m).mkQ c = α.val) (hd : Dualizing A c) (d : ℕ) (he : d ≤ m) :
    FiniteDimensional K (Cohomology K X d) ∧
    finrank K (Cohomology K X d) = finrank K (capImage A α d) := by
  obtain ⟨f, hf, hr⟩ := descends A α d he
  let g := (homology K A (m-d)).subtype.comp f
  have hi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨a, rfl⟩ := (coboundaries K X d).mkQ_surjective x
    have hz : cap A c d a = 0 := (hf c h a).symm.trans (LinearMap.mem_ker.mp hx)
    exact (Submodule.mem_bot K).mpr ((Submodule.Quotient.mk_eq_zero _).mpr (hd d he a hz))
  have hg : g.range = capImage A α d := by rw [LinearMap.range_comp]; exact hr
  have : FiniteDimensional K g.range := hg.symm ▸ capImage_finite A α d
  rw [← hg, LinearMap.finrank_range_of_inj hi]
  exact ⟨Module.Finite.of_surjective (LinearEquiv.ofInjective g hi).symm.toLinearMap
    (LinearEquiv.ofInjective g hi).symm.surjective, rfl⟩

theorem betti_le (A : X.Subcomplex) (α : homology K A m) (c : Chains K X m)
    (h : (relations K A m).mkQ c = α.val) (hd : Dualizing A c) (ε : ℕ) :
    bettiSum K X m ε ≤ volume A α := by
  refine le_trans (le_of_eq ?_) (class_bound A α ε)
  apply sum_congr rfl
  intro d h'
  exact (betti_eq A α c h hd d (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h').1))).2

theorem extend_single (K : Type v) [Field K] (x : X _⦋m⦌) (a : ℤ) :
    extend K (Finsupp.single x a) = Finsupp.single x (a:K) := by
  rw [extend, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
  rfl

theorem extend_boundary (K : Type v) [Field K] (x : X _⦋m+1⦌) :
    extend K (boundary ℤ x) = boundary K x := by
  simp only [boundary, map_sum, Finsupp.smul_single, smul_eq_mul, mul_one, extend_single,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem extend_span (s : Set (Chains ℤ X m)) (p : Submodule K (Chains K X m))
    (h : ∀ x ∈ s, extend K x ∈ p) {c : Chains ℤ X m} (hc : c ∈ Submodule.span ℤ s) :
    extend K c ∈ p := by
  induction hc using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact p.add_mem hx hy
  | smul a x _ hx =>
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul K]
    exact p.smul_mem _ hx

theorem extend_sub (K : Type v) [Field K] (A : X.Subcomplex)
    {c : Chains ℤ X m} (h : c ∈ subchains ℤ A m) : extend K c ∈ subchains K A m := by
  refine extend_span _ _ ?_ h
  rintro _ ⟨x, hx, rfl⟩
  rw [extend_single, Int.cast_one]
  exact Submodule.subset_span ⟨x, hx, rfl⟩

theorem extend_relations (K : Type v) [Field K] (A : X.Subcomplex)
    {c : Chains ℤ X m} (h : c ∈ relations ℤ A m) : extend K c ∈ relations K A m := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (extend_sub K A hx))
    (Submodule.mem_sup_right (extend_span _ _ ?_ hy))
  rintro _ ⟨x, rfl⟩
  rw [extend_boundary]
  exact Submodule.subset_span ⟨x, rfl⟩

theorem extend_cycle (K : Type v) [Field K] (A : X.Subcomplex)
    {c : Chains ℤ X m} (h : RelativeCycle A c) : RelativeCycle A (extend K c) := by
  cases m with
  | zero => trivial
  | succ n =>
    rw [← mem_cycles, cycles, Submodule.mem_comap] at h ⊢
    convert extend_sub K A h using 1
    unfold extend
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by simp)]
    rw [Finsupp.linearCombination_apply]
    change _ = extend K (∑ i ∈ c.support, c i • boundary ℤ i)
    rw [map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_zsmul, extend_boundary, ← Int.cast_smul_eq_zsmul K]
    rfl

theorem support_le_mass (K : Type v) [Field K] (A : X.Subcomplex) (c : Chains ℤ X m) :
    (relativeSupport A (extend K c)).card ≤ mass A c := by
  classical
  refine le_trans (card_le_card (show relativeSupport A (extend K c) ⊆ relativeSupport A c from
    filter_subset_filter _ (Finsupp.support_mapRange (hf := map_zero (Int.castRingHom K).toAddMonoidHom)))) ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun x hx => Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp (mem_filter.mp hx).1)

theorem integral_estimate (K : Type v) [Field K] (A : X.Subcomplex) (α : homology ℤ A m)
    (hd : Dualizing A (extend K (representative A α))) :
    (∀ d ≤ m, FiniteDimensional K (Cohomology K X d)) ∧
    max (bettiSum K X m 0) (bettiSum K X m 1) ≤ integralVolume A α := by
  let z := extend K (representative A α)
  let β : homology K A m := ⟨(relations K A m).mkQ z, Submodule.mem_map.mpr
    ⟨z, (mem_cycles A z).mpr (extend_cycle K A (represents A α).1), rfl⟩⟩
  refine ⟨fun d he => (betti_eq A β z rfl hd d he).1,
    le_trans (max_le (betti_le A β z rfl hd 0) (betti_le A β z rfl hd 1)) ?_⟩
  have h : integralVolume A α ∈ { n | ∃ c : Chains ℤ X m, RelativeCycle A c ∧
      (relations ℤ A m).mkQ c = α.val ∧ mass A c = n } :=
    Nat.sInf_mem ⟨_, representative A α, (represents A α).1, (represents A α).2, rfl⟩
  obtain ⟨c, hc, he, hv⟩ := h
  rw [← hv]
  refine le_trans ?_ (support_le_mass K A c)
  refine Nat.sInf_le ⟨extend K c, extend_cycle K A hc, ?_, rfl⟩
  apply (Submodule.Quotient.eq _).mpr
  unfold z
  rw [← map_sub]
  exact extend_relations K A ((Submodule.Quotient.eq _).mp (he.trans (represents A α).2.symm))

end
end CapVolume
