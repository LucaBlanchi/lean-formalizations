module

public import Matrices.TwistedDistinct

@[expose] public section


open Submodule Module
namespace Matrices

abbrev TwistedVec {ι : Type*} (p : ℕ) (σ : Equiv.Perm ι) (K : Type*) [Field K] :=
  {v : ι → K // Twisted p σ v}

abbrev TwistedFrame {ι : Type*} (p : ℕ) (σ : Equiv.Perm ι) (K : Type*) [Field K] :=
  {r : ι → TwistedVec p σ K // LinearIndependent K (fun i => (r i).val)}

theorem twisted_frame_card {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] [Finite K] [CharP K p] {ι : Type*} [Fintype ι]
    {σ : Equiv.Perm ι} (hs : σ ^ finrank (ZMod p) K = 1)
    (hp : 2 * Fintype.card ι ≤ p) :
    p ^ (Fintype.card ι ^ 2) ≤ 2 * Nat.card (TwistedFrame p σ K) := by
  classical
  let V := TwistedVec p σ K
  let S (i : ι) (x : ι → V) := span K ((fun j => (x j).val) '' (Set.univ \ {i}))
  have hc : Nat.card (ι → V) = p ^ (Fintype.card ι ^ 2) := by
    rw [Nat.card_fun, twisted_card hs, Nat.card_eq_fintype_card, pow_two, pow_mul]
  rw [← hc]
  apply card_half_of_disjoint_shifts (p := p) (β := ι) (by rwa [Nat.card_eq_fintype_card])
    (fun x : ι → V => LinearIndependent K (fun j => (x j).val)) (fun i x => (x i).val ∈ S i x)
  · intro x hx
    rw [linearIndependent_iff_notMem_span] at hx
    simpa [S] using not_forall.mp hx
  intro i
  have hS (x : ι → V) : S i x ≠ ⊤ := by
    let J := Set.univ \ ({i} : Set ι)
    have hlt : Fintype.card J < Fintype.card ι :=
      Fintype.card_subtype_lt (x := i) (by simp [J])
    have hle : finrank K (S i x) ≤ Fintype.card J := by
      have := finrank_range_le_card (R := K) (fun j : J => (x j).val)
      unfold S
      rw [Set.image_eq_range]
      exact this
    intro he
    rw [he, finrank_top, Module.finrank_pi] at hle
    exact hlt.not_ge hle
  have hchoice (U : Submodule K (ι → K)) : ∃ v : V, U ≠ ⊤ → v.val ∉ U := by
    by_cases h : U = ⊤
    · exact ⟨⟨0,fun j => by simp [NeZero.ne p]⟩,fun hn => (hn h).elim⟩
    by_contra! hbad
    apply h
    rw [eq_top_iff, ← twisted_span (p := p) (K := K) σ hs, span_le]
    exact fun x hx => (hbad ⟨x,hx⟩).2
  choose v hv using hchoice
  let t (x : ι → V) (c : ZMod p) : ι → V := Function.update x i
    ⟨_, (x i).property.add_scale (v (S i x)).property c⟩
  refine ⟨t, fun x y c d hx hy he => ?_⟩
  have hrest (j : ι) (hj : j ≠ i) : x j = y j := by
    simpa [t, hj] using congrFun he j
  have hEq : S i x = S i y := by
    exact congrArg (span K) (Set.image_congr fun j hj => congrArg Subtype.val
      (hrest j (by simpa using hj)))
  have hh := congrArg Subtype.val (congrFun he i)
  simp only [t, Function.update_self, ← hEq] at hh
  have hcd : c = d := by
    by_contra hn
    have hu : (algebraMap (ZMod p) K c - algebraMap (ZMod p) K d) • (v (S i x)).val =
        (y i).val - (x i).val := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm _ (x i).val]
      exact hh
    apply hv _ (hS x)
    apply ((S i x).smul_mem_iff (sub_ne_zero.mpr ((algebraMap (ZMod p) K).injective.ne hn))).mp
    rw [hu]
    exact (S i x).sub_mem (hEq.symm ▸ hy) hx
  subst d
  refine ⟨funext fun j => ?_, rfl⟩
  by_cases hj : j = i
  · subst j
    exact Subtype.ext (add_right_cancel hh)
  · exact hrest j hj

end Matrices

