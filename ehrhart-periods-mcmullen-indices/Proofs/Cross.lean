module

public import Proofs.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace EhrhartCaps
open Set Filter

/-- Transverse sections, with an open subcone used to place the caps. -/
structure Cross (a : ℕ) (c : Cone) (ι : Type) [Fintype ι] where
  dim : Fintype.card ι + 1 = c.rank
  sect : ℝ → Set (ι → ℝ)
  strict : ℝ → Set (ι → ℝ)
  nn {h y} : y ∈ sect h → 0 ≤ h
  zero : sect 0 = {0}
  add {h t y z} : y ∈ sect h → z ∈ sect t → y+z ∈ sect (h+t)
  scale {h y u} : 0 ≤ u → y ∈ sect h → u • y ∈ sect (u*h)
  poly : Polytope (sect (a^2)) 1
  cnt (n : ℕ) : (lattice (sect n)).Finite ∧ (lattice (sect n)).ncard = c.slice a n
  incl {h y} : y ∈ strict h → y ∈ sect h
  ray {h y} : y ∈ strict h → ∀ (t : ℝ) (z : ι → ℝ),
    ∀ᶠ u : ℝ in atTop, z + u • y ∈ strict (t + u*h)
  axis : ∃ w, Grid w ∧ (Nonempty ι → ∃ i, w i = 1) ∧ ∀ᶠ h : ℝ in atTop, w ∈ strict h

theorem affine_eventually (x t : ℝ) (h : 0 < x) : ∀ᶠ u : ℝ in atTop, 0 < t+u*x :=
  (tendsto_atTop_add_const_left _ t (tendsto_id.atTop_mul_const h)).eventually (eventually_gt_atTop 0)

def rayCross (a : ℕ) : Cross a .ray Empty where
  dim := by simp [Cone.rank]
  sect h := { _x | 0 ≤ h}
  strict h := { _x | 0 < h}
  nn h := h
  zero := by ext x; simp [Subsingleton.elim x 0]
  add hv hw := add_nonneg (show (0:ℝ) ≤ _ from hv) (show (0:ℝ) ≤ _ from hw)
  scale hu hv := mul_nonneg hu (show (0:ℝ) ≤ _ from hv)
  poly := by
    have e : { _x : Empty → ℝ | (0:ℝ) ≤ a^2 } = {0} := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [e]; exact .single _ (by simpa using Grid.zero)
  cnt n := by
    have e : lattice { _x : Empty → ℝ | (0:ℝ) ≤ n } = {0} := by
      ext x; simp [lattice,Subsingleton.elim x 0,Grid.zero]
    rw [e]; simp [Cone.slice]
  incl h := (show (0:ℝ) < _ from h).le
  ray h t _ := affine_eventually _ t h
  axis := ⟨0,Grid.zero,by simp,eventually_gt_atTop 0⟩

theorem lattice_box_floor {l r : ℝ} (ι : Type) :
    lattice (box ι (-l) r) = lattice (box ι (-⌊l⌋:ℤ) (⌊r⌋:ℤ)) := by
  ext x
  simp only [lattice,mem_ofPred_eq,box]
  apply and_congr_right
  intro hx
  apply forall_congr'
  intro i
  obtain ⟨z,hz⟩ := hx i
  rw [hz,neg_le,←Int.cast_neg,←Int.le_floor,←Int.le_floor,Int.cast_le,Int.cast_le,neg_le]

noncomputable def intervalCross {a : ℕ} (c : Cone) (hd : c.rank = 2)
    (l r : ℝ) (hl : 0 ≤ l) (hr : 0 < r)
    (pl : ∃ z : ℤ, l * a^2 = z) (pr : ∃ z : ℤ, r * a^2 = z)
    (hc : ∀ n : ℕ, (⌊r*n⌋+1- -⌊l*n⌋).toNat = c.slice a n) :
    Cross a c Unit where
  dim := by simp [hd]
  sect h := {x | 0 ≤ h ∧ x ∈ box Unit (-(l*h)) (r*h)}
  strict h := {x | 0 < h ∧ ∀ i, -(l*h) < x i ∧ x i < r*h}
  nn h := h.1
  zero := by
    ext x; simp [box,Pi.le_def,forall_and,le_antisymm_iff, and_comm]
  add := by
    rintro h t y z ⟨hh,hy⟩ ⟨ht,hz⟩
    refine ⟨add_nonneg hh ht, fun i => ?_⟩
    simp only [Pi.add_apply,mul_add,neg_add]
    constructor <;> linarith [(hy i).1,(hy i).2,(hz i).1,(hz i).2]
  scale := by
    rintro h y u hu ⟨hh,hy⟩
    refine ⟨mul_nonneg hu hh,fun i => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left (hy i).1 hu,mul_le_mul_of_nonneg_left (hy i).2 hu]
  poly := by
    obtain ⟨i,hi⟩ := pl
    obtain ⟨j,hj⟩ := pr
    have hh : -i ≤ j := by
      rw [← Int.cast_le (R:=ℝ),Int.cast_neg,←hi,←hj]
      exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
    simpa [hi,hj,sq_nonneg] using box_poly (ι:=Unit) (-i) j hh
  cnt n := by
    have e : {x : Unit → ℝ | 0 ≤ (n:ℝ) ∧ x ∈ box Unit (-(l*n)) (r*n)} = box Unit (-(l*n)) (r*n) := by
      ext; simp
    rw [e,lattice_box_floor]
    simpa [←hc n] using box_count (ι:=Unit) (-⌊l*n⌋) ⌊r*n⌋
  incl hy := ⟨hy.1.le,fun i => ⟨(hy.2 i).1.le,(hy.2 i).2.le⟩⟩
  ray := by
    rintro h y ⟨hh,hy⟩ t z
    refine (affine_eventually h t hh).and (eventually_all.mpr fun i => ?_)
    filter_upwards [affine_eventually (y i+l*h) (z i+l*t) (by linarith [(hy i).1]),
      affine_eventually (r*h-y i) (r*t-z i) (by linarith [(hy i).2])] with u hu hv
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    constructor <;> linarith
  axis := by
    refine ⟨fun _ => 1,fun i => ⟨1,by simp⟩,fun _ => ⟨(),rfl⟩,?_⟩
    filter_upwards [eventually_gt_atTop 0,affine_eventually r (-1) hr] with h hh he
    exact ⟨hh,fun i => ⟨by nlinarith,by linarith⟩⟩

end EhrhartCaps
