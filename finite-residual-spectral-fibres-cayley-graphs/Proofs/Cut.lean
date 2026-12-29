module
public import Proofs.Twist
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset

open Area
variable {r s : Bits} {n N : ℕ} {G : Type} [Group G] [Finite G]

theorem cut (s : Bits) (l : Model s →* G) (hN : orderOf (l (q s X)) ≤ N) {w : P}
    (hw : w ∈ D₂) :
    ∃ z ∈ D₂, l (q s z) = l (q s w) ∧ ∀ n, readZ s n z = if n < N then readZ s n w else 0 := by
  refine two_induct (C:=fun w => ∃ z ∈ D₂, l (q s z) = l (q s w) ∧ ∀ n,
    readZ s n z = if n < N then readZ s n w else 0) ?_ ?_ ?_ ?_ hw
  · intro z w
    by_cases h : ∃ n, N ≤ n ∧ readZ s n (test w) ≠ 0
    · obtain ⟨n,hn,ne⟩ := h
      have ha := active_of_read ne
      have hd : (orderOf (l (q s X)):ℤ) ∣ i w :=
        dvd_trans (modulus (orderOf_pos _)) (dvd_trans (divides (hN.trans hn)) ha.1)
      obtain ⟨k,hk⟩ := hd
      let v := w*X^(-i w)
      have vi : i v = 0 := by unfold v;rw [i_mul,i_pow,i_X,mul_one,add_neg_cancel]
      have hv : q s (test v) = 1 := by
        refine qkill.mpr ⟨test_mem v,fun m => ?_⟩
        by_contra e
        exact (active_of_read e).2 (by rw [vi]; exact dvd_zero _)
      have he : l (q s v) = l (q s w) := by
        unfold v
        rw [map_mul,map_mul,map_zpow,map_zpow,hk,zpow_neg,zpow_mul,zpow_natCast,
          pow_orderOf_eq_one,one_zpow,inv_one,mul_one]
      have eq : l (q s (test w)) = 1 := by
        have h := congrArg l hv
        simp only [test,map_commutatorElement,map_mul,map_inv,map_one,he] at h ⊢
        exact h
      refine ⟨1,D₂.one_mem,by simp [cj,map_mul,eq],fun j => ?_⟩
      rw [read_cj s j (test_mem w)]
      have hz : readZ s j 1 = 0 := by unfold readZ;rw [map_one];rfl
      rw [hz];split
      · by_contra ne'
        have := layer_eq ha (active_of_read (Ne.symm ne'))
        omega
      rfl
    refine ⟨cj z (test w),(derivedSeries_normal P 2).conj_mem _ (test_mem w) z,rfl,fun n => ?_⟩
    rw [read_cj s n (test_mem w) z];split
    · rfl
    exact by_contradiction fun e => h ⟨n,by omega,e⟩
  · exact ⟨1,D₂.one_mem,rfl,fun n => by unfold readZ;rw [map_one];split <;> rfl⟩
  · rintro x y hx _ ⟨a,ha,e,h⟩ ⟨b,hb,j,k⟩
    refine ⟨a*b,D₂.mul_mem ha hb,by simp only [map_mul,e,j],fun n => ?_⟩
    rw [read_mul s n ha,read_mul s n hx,h,k];split <;> simp
  rintro x hx ⟨a,ha,e,h⟩
  refine ⟨a⁻¹,D₂.inv_mem ha,by simp only [map_inv,e],fun n => ?_⟩
  rw [read_inv s n ha,read_inv s n hx,h];split <;> simp

theorem finite_kills (r s : Bits) (l : Model s →* G) (hN : orderOf (l (q s X)) ≤ N)
    (w : P) (hw : w ∈ kernel r) : l (q s (shear (exponent r s N) w)) = 1 := by
  obtain ⟨z,hz,e,v⟩ := cut s l hN (two_map (shear (exponent r s N)) hw.1)
  have he : q s z = 1 := by
    refine qkill.mpr ⟨hz,fun n => ?_⟩
    rw [v];split
    · exact (move r s (by assumption) hw.1).trans (hw.2 n)
    rfl
  rw [←e,he,map_one]

end FiniteResidual
