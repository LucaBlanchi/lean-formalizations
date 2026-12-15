module

public import Matrices.CubicBinaryCount

@[expose] public section

namespace Matrices.BinaryNorm
open Finset
noncomputable section

def content (u : ℤ × ℤ) := Int.gcd u.1 u.2
def prim (u : ℤ × ℤ) := (u.1 / (content u : ℤ), u.2 / (content u : ℤ))

theorem prim_mul (u : ℤ × ℤ) :
    (prim u).1 * content u = u.1 ∧ (prim u).2 * content u = u.2 :=
  ⟨Int.ediv_mul_cancel (Int.gcd_dvd_left _ _),Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)⟩

theorem norm_prim (a : ℤ) (u : ℤ × ℤ) :
    norm a u = (content u : ℤ)^2 * norm a (prim u) := by
  calc
    _ = ((prim u).1 * (content u:ℤ))^2 + a*((prim u).2 * (content u:ℤ))^2 := by
      rw [(prim_mul u).1,(prim_mul u).2];rfl
    _ = _ := by unfold norm;ring

variable {a : ℤ} {N : ℕ}

theorem content_dvd (hn : 0 < N) {u : ℤ × ℤ} (hu : norm a u = N) :
    content u ∈ N.divisors := by
  rw [norm_prim,sq,mul_assoc] at hu
  have hh : (content u : ℤ) ∣ N := ⟨_,hu.symm⟩
  exact Nat.mem_divisors.mpr ⟨by exact_mod_cast hh,hn.ne'⟩

theorem norm_count (ha : 1 ≤ a) (hn : 0 < N)
    (s : Finset (ℤ × ℤ)) (hs : ∀ u ∈ s, norm a u = N) :
    s.card ≤ N.divisors.card ^ 2 * classSize a := by
  rw [sq,mul_assoc]
  apply fiber_card_le s N.divisors content (fun u h => content_dvd hn (hs u h))
  intro d hd
  let t := s.filter (fun u => content u = d)
  have he (u) (h : u ∈ t) := (mem_filter.mp h).2
  have hnorm (u) (h : u ∈ t) : (N:ℤ) = (d:ℤ)^2 * norm a (prim u) := by
    rw [← hs _ (mem_filter.mp h).1,norm_prim,he u h]
  have hi : Set.InjOn prim (t : Set (ℤ × ℤ)) := by
    intro u hu v hv huv
    have hh := prim_mul u
    rw [he u hu,← he v hv,huv,(prim_mul v).1,(prim_mul v).2] at hh
    exact Prod.ext hh.1.symm hh.2.symm
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  change t.card ≤ _
  obtain h|⟨v,hv⟩ := t.eq_empty_or_nonempty
  · simp [h]
  let M := (norm a (prim v)).toNat
  have hp : 0 < norm a (prim v) := by
    have hh : (0:ℤ) < (d:ℤ)^2 * norm a (prim v) := (hnorm v hv) ▸ (by exact_mod_cast hn)
    exact pos_of_mul_pos_right hh (sq_nonneg _)
  have hM : (M:ℤ) = norm a (prim v) := Int.toNat_of_nonneg hp.le
  have hdiv : M ∣ N := by
    have hh : (M:ℤ) ∣ (N:ℤ) := by rw [hM,hnorm v hv];exact dvd_mul_left _ _
    exact_mod_cast hh
  have hMp : 0 < M := by exact_mod_cast (show (0:ℤ)<M by rw [hM];exact hp)
  rw [← Finset.card_image_of_injOn hi]
  apply le_trans _ (Nat.mul_le_mul_right _ (Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne' hdiv)))
  apply primitive_count ha hMp
  intro u hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  constructor
  · rw [hM]
    exact mul_left_cancel₀ (show (d:ℤ)^2 ≠ 0 by positivity) ((hnorm w hw).symm.trans (hnorm v hv))
  · have hh : 0 < content w := (he w hw).symm ▸ hdpos
    exact Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd hh)

end
end Matrices.BinaryNorm
