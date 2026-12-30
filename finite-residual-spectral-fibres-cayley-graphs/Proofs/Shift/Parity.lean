module
public import Proofs.Shift.View

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

variable {f g : Colour} {n k : ℕ} {W : Type} [Group W] {u : Bits}
namespace View
variable (U : View f n k W) (V : View g n k W)

def Both (d e : ℤ) := ∃ (z : W) (x y : P), z ∈ derivedSeries W 1 ∧ x ∈ D₂ ∧ y ∈ D₂ ∧
  U.map z = qmap f n x ∧ V.map z = qmap g n y ∧ count f x = d ∧ count g y = e

lemma Both.flip {U : View f n k W} {V : View g n k W} {d e : ℤ}
    (h : U.Both V d e) : V.Both U e d := by
  obtain ⟨z,x,y,hz,hx,hy,h₁,h₂,d',e'⟩ := h
  exact ⟨z,y,x,hz,hy,hx,h₂,h₁,e',d'⟩

lemma product (x y : P) (hx : x ∈ D₁) (hy : y ∈ D₁) (w r : W)
    (hw : U.map w = qmap f n x) (hr : U.map r = qmap f n y)
    (x' y' : P) (hx' : x' ∈ D₁) (hy' : y' ∈ D₁)
    (hw' : V.map w = qmap g n x') (hr' : V.map r = qmap g n y') :
    U.Both V (count f ⁅x,y⁆) (count g ⁅x',y'⁆) :=
  ⟨⁅w,r⁆,_,_,Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
    bracket hx hy,bracket hx' hy',by rw [map_commutatorElement,hw,hr,map_commutatorElement],
    by rw [map_commutatorElement,hw',hr',map_commutatorElement],rfl,rfl⟩

lemma align (hk : 0 < k) {x : P} (hx : x ∈ D₁) {w : W}
    (hw : U.map w = qmap f n x) : ∃ y : P, y ∈ D₁ ∧ V.map w = qmap g n y := by
  obtain ⟨y,hy⟩ := surj g n (V.map w)
  have he := (V.criterion hk w).mpr ((U.criterion hk _).mp
    (by rw [loc,hw,pos_q,index_zero]; exact hx))
  rw [loc,← hy,pos_q,index_zero] at he
  exact ⟨y,he,hy.symm⟩

lemma Together (hk : 0 < k) (v h j : Plane) :
    ∃ c : Record, ∀ t : W, ∃ z : P, index z = U.loc t ∧
      U.Both V (count f ⁅strip 0 (k • h),cj z (strip v (k • j))⁆)
        (scan g (V.loc t) c) := by
  obtain ⟨x,hx⟩ := U.offset 0 h
  obtain ⟨y,hy⟩ := U.offset v j
  obtain ⟨a,ha,ha'⟩ := U.align V hk (strip_mem _ _) hx
  obtain ⟨b,hb,hb'⟩ := U.align V hk (strip_mem _ _) hy
  obtain ⟨c,hc⟩ := scan_exists g ha hb
  refine ⟨c,fun t => ?_⟩
  obtain ⟨z,hz⟩ := surj f n (U.map t)
  obtain ⟨r,hr⟩ := surj g n (V.map t)
  refine ⟨z,by rw [loc,← hz,pos_q],?_⟩
  rw [loc,← hr,pos_q,← hc]
  refine U.product V _ _ (strip_mem _ _) (inside z (strip_mem _ _)) x (t*y*t⁻¹) hx ?_ a _ ha (inside r hb) ha' ?_
  · rw [cj,map_mul,map_mul,map_inv,hy,← hz,map_mul,map_mul,map_inv]
  · rw [cj,map_mul,map_mul,map_inv,hb',← hr,map_mul,map_mul,map_inv]

lemma transport {U : View f n k W} {V : View g n k W} {d e m : ℤ}
    (h : U.Both V 1 m) (t : U.Both V d e) : (e : ZMod n) = (d:ZMod n)*m := by
  obtain ⟨r,x,y,hr,hx,hy,h₁,h₂,hf,hg⟩ := h
  obtain ⟨s,a,b,hs,ha,hb,h₃,h₄,rfl,rfl⟩ := t
  have he : s = r ^ count f a := by
    apply mul_inv_eq_one.mp
    apply U.pure _ ((derivedSeries W 1).mul_mem hs
      ((derivedSeries W 1).inv_mem ((derivedSeries W 1).zpow_mem hr _)))
    rw [map_mul,map_inv,map_zpow,h₁,h₃,mul_inv_eq_one,← map_zpow,
      self_eq f n ha (D₂.zpow_mem hx _),count_pow f hx,hf,mul_one]
  rw [he,map_zpow,h₂,← map_zpow] at h₄
  have hh := (self_eq g n hb (D₂.zpow_mem hy _)).mp h₄.symm
  rwa [count_pow _ hy,hg,Int.cast_mul] at hh
end View

end FiniteResidual.Shift
