module

public import Proofs.ScaleArithmetic

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

include h in
lemma clear_map (f : A →* A) : ∃ (n : ℕ) (F : RankFour →* RankFour),
    ∀ x, j (F x) = f (j x) ^ (q ^ n) := by
  have := fp_four
  obtain ⟨S,hS,hs⟩ := Group.fg_iff.mp (generated RankFour)
  choose k z hz using fun x => h.clear (f (j x))
  let n := hs.toFinset.sup k
  let p := (powMonoidHom (q ^ n)).comp (f.comp j)
  have he : ∀ x, p x ∈ j.range := by
    intro x
    have le : Subgroup.closure S ≤ j.range.comap p := by
      rw [Subgroup.closure_le]
      intro y hy
      have hy' : k y ≤ n := Finset.le_sup (f:=k) (hs.mem_toFinset.mpr hy)
      exact ⟨_,(higher (hz y) hy').symm⟩
    exact le (by rw [hS]; trivial)
  choose F hF using he
  refine ⟨n,{toFun := F, map_one' := ?_, map_mul' := ?_},hF⟩
  · apply h.inj; rw [hF,map_one,map_one]
  intro a b; apply h.inj; rw [hF,map_mul,map_mul,hF,hF]

include h in
lemma cleared_pair {f g : A →* A} {m : ℕ} (hm : m ≠ 0)
    (hg : ∀ x, f (g x) = x ^ m) :
    ∃ (n : ℕ) (F G : RankFour →* RankFour) (r : ℕ), r ≠ 0 ∧
      (∀ x, j (F x) = f (j x) ^ (q ^ n)) ∧ ∀ x, F (G x) = x ^ r := by
  obtain ⟨n,F,hf⟩ := clear_map h f
  obtain ⟨k,G,hg'⟩ := clear_map h g
  refine ⟨n,F,G,m * q ^ k * q ^ n,
    mul_ne_zero (mul_ne_zero hm (power_ne _)) (power_ne _),hf,?_⟩
  intro x
  apply h.inj
  rw [hf,hg',map_pow,hg,map_pow,← pow_mul,← pow_mul,mul_assoc]

end ProfiniteFibres.Dilation
