module

public import Matrices.TwistedSpan
public import Mathlib.FieldTheory.PrimeField

@[expose] public section


namespace Matrices

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
  {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}

theorem mem_zmod_of_pow_eq [CharP K p] (x : K) (h : x ^ p = x) :
    ∃ c : ZMod p, algebraMap (ZMod p) K c = x := by
  have hx := (Subfield.mem_bot_iff_pow_eq_self K p).mpr h
  rw [Subfield.bot_eq_of_zMod_algebra p] at hx
  exact hx

omit [Algebra (ZMod p) K] in
theorem twisted_coords [CharP K p] (b : Module.Basis ι K (ι → K))
    (hb : ∀ i, Twisted p σ (b i)) (c : ι → K) :
    Twisted p σ (b.equivFun.symm c) ↔ ∀ i, c i ^ p = c i := by
  have h (i : ι) : (b.equivFun.symm c i) ^ p =
      b.equivFun.symm (fun j => c j ^ p) (σ i) := by
    rw [b.equivFun_symm_apply, b.equivFun_symm_apply, Finset.sum_apply, Finset.sum_apply,
      ← frobenius_def, map_sum]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, frobenius_def, fun j => hb j i]
  constructor
  · intro ht
    apply funext_iff.mp
    apply b.equivFun.symm.injective
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [← h j, ht j]
  · intro hc i
    rw [h, show (fun j => c j ^ p) = c from funext hc]

theorem twisted_card [Finite K] [CharP K p]
    (hs : σ ^ Module.finrank (ZMod p) K = 1) :
    Nat.card {v : ι → K // Twisted p σ v} = p ^ Fintype.card ι := by
  classical
  obtain ⟨b,hb⟩ := twisted_basis (p := p) (K := K) σ hs
  let f (c : ι → ZMod p) : {v : ι → K // Twisted p σ v} :=
    ⟨b.equivFun.symm (fun i => algebraMap (ZMod p) K (c i)),
      (twisted_coords b hb _).mpr (fun i => by rw [← map_pow, ZMod.pow_card])⟩
  have hi : Function.Injective f := by
    intro x y he
    have hu := b.equivFun.symm.injective (congrArg Subtype.val he)
    exact funext fun i => (algebraMap (ZMod p) K).injective (congrFun hu i)
  have hu : Function.Surjective f := by
    rintro ⟨x,hx⟩
    have ht := (twisted_coords b hb (b.equivFun x)).mp (by simpa using hx)
    choose c hc using fun i => mem_zmod_of_pow_eq (p := p) _ (ht i)
    refine ⟨c, Subtype.ext ?_⟩
    dsimp [f]
    rw [funext hc, b.equivFun.symm_apply_apply]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hu⟩), Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card]

omit [Fintype ι] in
theorem Twisted.add_scale [CharP K p] {x y : ι → K}
    (hx : Twisted p σ x) (hy : Twisted p σ y) (c : ZMod p) :
    Twisted p σ (x + algebraMap (ZMod p) K c • y) := by
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx i, hy i, add_pow_char, mul_pow,
    ← map_pow, ZMod.pow_card]

end Matrices
