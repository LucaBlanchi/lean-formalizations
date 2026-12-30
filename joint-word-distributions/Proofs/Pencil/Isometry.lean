module
public import Proofs.Pencil.Shear
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable {A B C : Form K V} {T U : V ≃ₗ[K] V}

theorem iso.refl (A : Form K V) : iso A A (LinearEquiv.refl K V) := fun _ _ => rfl

theorem iso.symm (h : iso A B T) : iso B A T.symm :=
  fun x y => by simpa using (h (T.symm x) (T.symm y)).symm

theorem iso.trans (h : iso A B T) (g : iso B C U) : iso A C (T.trans U) :=
  fun x y => (g (T x) (T y)).trans (h x y)

theorem iso.rad (h : iso A B T) (x : V) : T x ∈ radical B ↔ x ∈ radical A := by
  rw [rad_iff,rad_iff]
  constructor
  · intro hx y; rw [← h,hx]
  · intro hx y
    obtain ⟨z,rfl⟩ := T.surjective y
    rw [h,hx]

variable [FiniteDimensional K V]

theorem transvection {x y : V} (h : A.val x y ≠ 0) :
    ∃ T : V ≃ₗ[K] V, iso A A T ∧ T x = y := by
  let d := y-x
  have hn : A.val d x ≠ 0 := by
    simp [d,alt,skew A x y,h]
  let l := (A.val d x)⁻¹ • A.val d
  have hx : l x = 1 := by simp [l,hn]
  have hd : l d = 0 := by simp [l,alt]
  obtain ⟨T,ht⟩ := shear l d (by simp [hd])
  refine ⟨T,?_,by simp [ht,hx,d]⟩
  intro u v
  rw [ht,ht]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,alt,
    skew A d u,l]
  ring

theorem move (A : Form K V) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ∈ radical A ↔ y ∈ radical A) :
    ∃ T : V ≃ₗ[K] V, iso A A T ∧ T x = y := by
  by_cases hr : x ∈ radical A
  · obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K hx
    obtain ⟨g,hg⟩ := Projective.exists_dual_eq_one K hy
    obtain ⟨u,ux,uy⟩ := both (fun l : Dual K V => l x) (fun l => l y)
      (fun _ _ => rfl) (fun _ _ => rfl) ⟨f,by simp [hf]⟩ ⟨g,by simp [hg]⟩
    let l := (u x)⁻¹ • u
    have lx : l x = 1 := by simp [l,ux]
    have ly : l y ≠ 0 := by simp [l,ux,uy]
    obtain ⟨T,ht⟩ := shear l (y-x) (by simpa [lx,add_comm] using ly)
    refine ⟨T,?_,by simp [ht,lx]⟩
    have hz := (rad_iff A _).mp ((radical A).sub_mem (h.mp hr) hr)
    intro a b
    rw [ht,ht]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hz,skew A (y-x) a]
    simp
  have h1 := mt (rad_iff A x).mpr hr
  have h2 := mt (rad_iff A y).mpr (mt h.mpr hr)
  obtain ⟨z,hx',hy'⟩ := both (A.val x) (A.val y) (map_add _) (map_add _)
    (not_forall.mp h1) (not_forall.mp h2)
  obtain ⟨T,ht,he⟩ := transvection hx'
  obtain ⟨U,hu,hf⟩ := transvection hy'
  exact ⟨T.trans U.symm,ht.trans hu.symm,by simp [he,← hf]⟩

def Aligned (b c : Net K V W) :=
  ∀ l m, ∃ T : V ≃ₗ[K] V, iso (b l) (c l) T ∧ iso (b m) (c m) T

def Matches (b c : Net K V W) (f : V ≃ V) :=
  Homogeneous K f ∧ ∀ l x, x ∈ radical (b l) ↔ f x ∈ radical (c l)

variable {b c : Net K V W} {f : V ≃ V}

theorem pinpoint (h : Aligned b c) (hf : Matches b c f) (l : W) (x : V) :
    ∃ T : V ≃ₗ[K] V, iso (b l) (c l) T ∧ T x = f x := by
  obtain ⟨T,ht,_⟩ := h l l
  by_cases hx : x = 0
  · exact ⟨T,ht,by simp [hx,hf.1.zero]⟩
  obtain ⟨U,hu,he⟩ := move (c l) (x := T x) (y := f x) (by simpa)
    (by rw [← hf.1.zero];exact f.injective.ne hx) ((ht.rad x).trans (hf.2 l x))
  exact ⟨T.trans U,ht.trans hu,he⟩

end WordTests.Pencil
