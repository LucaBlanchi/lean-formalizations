module

public import Proofs.Geo.Maximum
public import Proofs.Geo.Pairing

/-! In closed positive even dimension every maximal coefficient has a companion. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

def multiplicity (A : X.Subcomplex) (m : ℕ) :=
  if A = ⊥ ∧ 0 < m ∧ m%2 = 0 then 2 else 1

lemma augmentation_zero (c : Chains R X m) (g : RelativeCycle (⊥ : X.Subcomplex) c)
    (t : 0 < m) (w : m%2 = 0) : ∑ i : c.support, c i = 0 := by
  cases m with
  | zero => omega
  | succ n =>
    have e := cycle_test ⊥ c g (fun _ => (1:R)) (by simp)
    rw [show n+2 = 2*((n+1)/2)+1 by omega] at e
    simpa only [smul_eq_mul,mul_one,alt_sum_odd] using e

lemma other (v : I → ℚ_[p]) (i : I) (h : ∑ j, v j = 0) (e : v i ≠ 0) :
    ∃ j, j ≠ i ∧ ‖v i‖ ≤ ‖v j‖ := by
  let s := univ.erase i
  have t : ∑ j ∈ s, v j = -v i := by
    rw [eq_neg_iff_add_eq_zero,sum_erase_add _ _ (mem_univ i),h]
  have u : s.Nonempty := by
    by_contra b
    rw [not_nonempty_iff_eq_empty.mp b,sum_empty,zero_eq_neg] at t
    contradiction
  obtain ⟨j,g,q⟩ := exists_max_image s (fun j => ‖v j‖) u
  have l := norm_sum_max s v (norm_nonneg _) q
  rw [t,norm_neg] at l
  exact ⟨j,(mem_erase.mp g).1,l⟩

def Highest (a : I → ℤ) (h : ℕ) :=
  (∀ i, a i ≤ h) ∧ (0 < h → ∃ i, a i = h)

variable {c : Chains ℚ_[p] X m} {a : c.support → ℤ}

lemma peaks (e : RelativeCycle A c) (u : Costs p c a) (g : Highest a h) :
    Peaks a h (multiplicity A m) := by
  intro t
  obtain ⟨i,r⟩ := g.2 t
  let s := univ.filter (fun j => a j = (h:ℤ))
  have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _,r⟩
  unfold multiplicity
  split
  · rename_i q
    obtain ⟨w,v,y⟩ := q
    subst A
    obtain ⟨j,b,l⟩ := other (fun i : c.support => c i) i (augmentation_zero c e v y)
      (Finsupp.mem_support_iff.mp i.property)
    rw [u i,u j,r] at l
    have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hj : j ∈ s := mem_filter.mpr ⟨mem_univ _,le_antisymm (g.1 j)
      ((zpow_le_zpow_iff_right₀ hp).mp l)⟩
    exact (one_lt_card.mpr ⟨j,hj,i,hi,b⟩)
  exact card_pos.mpr ⟨i,hi⟩

end Profile

end CapVolume
