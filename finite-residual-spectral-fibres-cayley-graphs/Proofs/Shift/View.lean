module
public import Proofs.Shift.Weights

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

variable {f g : Colour} {n k : ℕ} {W : Type} [Group W]

structure View (f : Colour) (n k : ℕ) (W : Type) [Group W] where
  map : W →* J f n
  pure : ∀ w ∈ derivedSeries W 1, map w = 1 → w = 1
  large : ∀ x : P, ∃ w, map w = qmap f n (x^k)
  offset : ∀ v h : Plane, ∃ w, map w = qmap f n (strip v (k • h))

namespace View
variable (U : View f n k W) (V : View g n k W)

abbrev loc (x : W) := posn f n (U.map x)
lemma mul (x y : W) : U.loc (x*y) = U.loc x + U.loc y := by rw [loc,map_mul,pos_mul]
lemma inv (x : W) : U.loc x⁻¹ = -U.loc x := by rw [loc,map_inv,pos_inv]
lemma pow (x : W) (j : ℕ) : U.loc (x^j) = j • U.loc x := by
  obtain ⟨z,hz⟩ := surj f n (U.map x)
  rw [loc,map_pow,← hz,← map_pow,pos_q,index_pow,loc,← hz,pos_q]
lemma translates (v : Plane) : ∃ t, U.loc t = k • v := by
  obtain ⟨t,ht⟩ := U.large (pick v)
  exact ⟨t,by rw [loc,ht,pos_q,index_pow,picked]⟩

lemma criterion (hk : 0 < k) (x : W) :
    U.loc x = 0 ↔ ∀ y : W, ⁅x,⁅x,⁅x,y⁆⁆⁆ = 1 := by
  constructor
  · intro hx y
    apply U.pure _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    simp only [map_commutatorElement]
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.mp (central f n
      (comm_into f n hx (layer_comm f n _ _))) _
  intro hall
  obtain ⟨y,hy⟩ := U.large a
  obtain ⟨z,hz⟩ := surj f n (U.map x)
  rw [loc,← hz,pos_q]
  by_contra hn
  have he := congrArg U.map (hall y)
  simp only [map_one,map_commutatorElement,hy,← hz] at he
  rw [← map_commutatorElement,← map_commutatorElement,← map_commutatorElement,killed] at he
  have hl : line (a^k) (Finsupp.single (index 1) (k:ℤ)) := by
    have H := (line.test 1).pow (k:ℤ)
    rw [atomZ,zpow_natCast] at H
    simpa [cj] using H
  have hc : Finsupp.single (index 1) (k:ℤ) ≠ 0 := by simp [hk.ne']
  have ht := hl.br z
  have hh := ht.br z
  exact hh.boost (ht.boost (hl.boost hc hn) hn) hn ((hh.br z).unique (empty_line he.1))

lemma change (hk : 0 < k) (x y : W) (h : U.loc x = U.loc y) : V.loc x = V.loc y := by
  have hv := (V.criterion hk (x*y⁻¹)).mpr ((U.criterion hk _).mp (by rw [U.mul,U.inv,h,add_neg_cancel]))
  rwa [V.mul,V.inv,← sub_eq_add_neg,sub_eq_zero] at hv

lemma linear (hk : 0 < k) :
    ∃ A : Plane →+ Plane, ∀ t, ∀ x : W, U.loc x = k • t → V.loc x = A t := by
  choose t ht using U.translates
  have hh (a b : Plane) : V.loc (t (a+b)) = V.loc (t a) + V.loc (t b) := by
    rw [← V.mul]
    exact U.change V hk _ _ (by rw [U.mul,ht,ht,ht,smul_add])
  exact ⟨AddMonoidHom.mk' (fun v => V.loc (t v)) hh,fun v x h => U.change V hk _ _ (h.trans (ht v).symm)⟩
end View

end FiniteResidual.Shift
