module
public import Proofs.Paired.Approach

@[expose] public noncomputable section
namespace ProductVolume.Singular.Paired
open Function
open scoped Classical

open Finset

lemma rational_nats {I : Type*} [Fintype I] (x : I → ℚ) (hx : ∀ i, 0 < x i) :
    ∃ (d : ℕ) (n : I → ℕ), ∀ i, 0 < n i ∧ d * x i = n i := by
  let d := ∏ i, (x i).den
  have hd : 0 < d := prod_pos fun i _ => (x i).den_pos
  have h (i : I) : ∃ n : ℕ, 0 < n ∧ d * x i = n := by
    obtain ⟨k,hk⟩ : (x i).den ∣ d := dvd_prod_of_mem _ (mem_univ i)
    have hnum := (Rat.num_div_den (x i)).symm
    have hg : ((x i).num : ℚ) = (x i) * (x i).den := by
      exact ((eq_div_iff (by exact_mod_cast (x i).den_pos.ne')).mp hnum).symm
    have hp : (0:ℚ) < (x i).num := by
      rw [hg]
      exact mul_pos (hx i) (by exact_mod_cast (x i).den_pos)
    have hz : (0:ℤ) < (x i).num := by exact_mod_cast hp
    refine ⟨(x i).num.toNat*k, Nat.mul_pos (by omega) (Nat.pos_of_ne_zero ?_), ?_⟩
    · intro h
      rw [h,mul_zero] at hk
      omega
    · rw [hk,Nat.cast_mul,Nat.cast_mul,← Int.cast_natCast (R := ℚ) (x i).num.toNat,Int.toNat_of_nonneg hz.le,hg]
      ring
  choose n hn using h
  exact ⟨d,n,hn⟩

theorem positive_map {I : Type*} [Fintype I] (x : I → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ (f : ℝ →+ ℝ) (n : I → ℕ), ∀ i, 0 < n i ∧ f (x i) = n i := by
  obtain ⟨g,hg⟩ := rationalize x hx
  obtain ⟨d,n,hn⟩ := rational_nats _ hg
  refine ⟨(Rat.castHom ℝ).toAddMonoidHom.comp ((d:ℚ) • g.toAddMonoidHom),n,fun i =>
    ⟨(hn i).1,?_⟩⟩
  change (((d:ℚ) * g (x i) : ℚ) : ℝ) = _
  rw [(hn i).2,Rat.cast_natCast]

end ProductVolume.Singular.Paired
