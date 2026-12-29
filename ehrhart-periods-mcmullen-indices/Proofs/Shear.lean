module

public import Proofs.Directions
import Mathlib.Tactic.Linarith

/-! Explicit unimodular maps and transport of cuts. -/

@[expose] public section
namespace EhrhartCaps
open Set
variable {ι J K : Type}

def Unimod (e : (ι → ℝ) ≃ₗ[ℝ] (J → ℝ)) := ∀ x, Grid (e x) ↔ Grid x

theorem Unimod.trans {e : (ι → ℝ) ≃ₗ[ℝ] (J → ℝ)} {g : (J → ℝ) ≃ₗ[ℝ] (K → ℝ)}
    (h : Unimod e) (l : Unimod g) : Unimod (e.trans g) :=
  fun x => (l _).trans (h x)

theorem Unimod.symm {e : (ι → ℝ) ≃ₗ[ℝ] (J → ℝ)} (h : Unimod e) : Unimod e.symm :=
  fun x => by simpa using (h (e.symm x)).symm

theorem Grid.integer {w : ι → ℝ} (g : Grid w) {u : ℝ} (hu : ∃ t : ℤ, u = t) :
    Grid (u • w) := by
  intro i
  obtain ⟨t,rfl⟩ := hu
  obtain ⟨x,hx⟩ := g i
  exact ⟨t*x,by simp [hx]⟩

theorem Grid.unit [DecidableEq ι] (i : ι) : Grid (Pi.single i (1:ℝ)) := by
  intro j
  by_cases h : j=i
  · exact ⟨1,by simp [h]⟩
  · exact ⟨0,by simp [h]⟩

def shear (i : ι) (w : ι → ℝ) (hw : w i = 0) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun x := x + x i • w
  invFun x := x - x i • w
  left_inv x := by simp [hw]
  right_inv x := by simp [hw]
  map_add' x y := by simp only [Pi.add_apply,add_smul];abel
  map_smul' t x := by simp [smul_add,mul_smul]

theorem shear_unimod (i : ι) (w : ι → ℝ) (hw : w i = 0) (g : Grid w) :
    Unimod (shear i w hw) := by
  intro x
  change Grid (x + x i • w) ↔ Grid x
  constructor
  · intro h
    have e : ∃ t : ℤ, x i = t := by simpa [hw] using h i
    simpa using h.sub (g.integer e)
  · exact fun h => h.add (g.integer (h i))

theorem send_unit [DecidableEq ι] [Fintype ι] [Fintype J] (i : ι) (j : J)
    (hd : Fintype.card ι = Fintype.card J) {w : J → ℝ} (hw : Grid w) (hj : w j = 1) :
    ∃ e : (ι → ℝ) ≃ₗ[ℝ] (J → ℝ), Unimod e ∧ e (Pi.single i 1) = w := by
  classical
  let l := Fintype.equivOfCardEq hd
  let k := l.trans (Equiv.swap (l i) j)
  have he : k i = j := by simp [k]
  let g := LinearEquiv.piCongrLeft' ℝ (fun _ : ι => ℝ) k
  have hg : Unimod g := by
    intro x
    constructor
    · intro h t
      simpa [g] using h (k t)
    · exact fun h t => h (k.symm t)
  have eg : g (Pi.single i 1) = Pi.single j (1:ℝ) := by
    ext t
    simp [g,Pi.single_apply,Equiv.symm_apply_eq,he]
  have h0 : (w-Pi.single j 1 : J → ℝ) j = 0 := by simp [hj]
  refine ⟨g.trans (shear j _ h0),hg.trans (shear_unimod _ _ _ (hw.sub (Grid.unit _))),?_⟩
  rw [LinearEquiv.trans_apply,eg]
  change Pi.single j (1:ℝ) + (Pi.single j (1:ℝ) : J → ℝ) j • _ = w
  simp

namespace Cut

variable (C : Cut J) (e : (ι → ℝ) ≃ₗ[ℝ] (J → ℝ)) (p : ι → ℝ)

def place : Cut ι where
  region := {x | e (x-p) ∈ C.region}
  height x := C.height (e (x-p))
  affine x y u v h := by
    have hx : u • x + v • y - p = u • (x-p) + v • (y-p) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,h,one_smul]
    rw [hx,map_add,map_smul,map_smul,C.affine _ _ _ _ h]
  convex := by
    intro x hx y hy u v hu hv h
    have he : u • x + v • y - p = u • (x-p) + v • (y-p) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,h,one_smul]
    rw [mem_ofPred_eq,he,map_add,map_smul,map_smul]
    exact C.convex hx hy hu hv h

theorem cap_place :
    (C.place e p).cap = (fun x => p + e.symm x) '' C.cap := by
  ext x
  change e (x-p) ∈ C.cap ↔ _
  constructor
  · intro h
    exact ⟨_,h,by simp⟩
  · rintro ⟨y,hy,rfl⟩;simpa

theorem base_place :
    (C.place e p).base = (fun x => p + e.symm x) '' C.base := by
  ext x
  change e (x-p) ∈ C.base ↔ _
  constructor
  · intro h
    exact ⟨_,h,by simp⟩
  · rintro ⟨y,hy,rfl⟩;simpa

theorem place_poly (he : Unimod e) (hp : Grid p) {D : ℕ} {P : Set (J → ℝ)} (h : Polytope P D) :
    Polytope ((fun x => p + e.symm x) '' P) D := by
  apply h.image
  · intro x y u v h
    rw [map_add,map_smul,map_smul,smul_add,smul_add,add_add_add_comm,←add_smul,h,one_smul]
  · intro x hx
    rw [smul_add,←map_smul]
    exact (hp.mul _).add ((he.symm _).mpr hx)

theorem count_place (he : Unimod e) (hp : Grid p) : L (C.place e p).cap = L C.cap := by
  funext n
  have eq : points (C.place e p).cap n =
      (fun x => (n:ℝ) • p + e.symm x) '' points C.cap n := by
    ext x
    constructor
    · rintro ⟨hx,y,hy,rfl⟩
      change e (y-p) ∈ C.cap at hy
      refine ⟨(n:ℝ) • e (y-p),⟨?_,_,hy,rfl⟩,?_⟩
      · rw [← map_smul,he,smul_sub]; exact hx.sub (hp.mul _)
      · dsimp only; rw [map_smul,LinearEquiv.symm_apply_apply,smul_sub];abel
    · rintro ⟨_,⟨hx,y,hy,rfl⟩,rfl⟩
      rw [cap_place]
      exact ⟨(hp.mul _).add ((he.symm _).mpr hx),p + e.symm y,⟨y,hy,rfl⟩,by simp [smul_add]⟩
  rw [L,eq,ncard_image_of_injective _ (fun _ _ h => e.symm.injective (add_left_cancel h))]
  rfl
end Cut
end EhrhartCaps
