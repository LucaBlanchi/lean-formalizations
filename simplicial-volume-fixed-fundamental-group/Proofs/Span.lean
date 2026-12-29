module

public import Proofs.Classes
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

namespace DenseSpectrum

open groupCohomology Set

noncomputable section

variable {G : Type} [Group G]

theorem cocycle_cochain (c : cocycles₂ (trivialReal G)) : Cocycle (cochain c) := by
  intro x y z
  rw [add_comm, add_comm (cochain c x _)]
  exact (mem_cocycles₂_iff _).mp c.property x y z

def promote (f : G → G → ℝ) (hf : Cocycle f) : cocycles₂ (trivialReal G) :=
  ⟨fun p => f p.1 p.2, by
    apply (mem_cocycles₂_iff _).mpr
    intro x y z
    change f (x*y) z + f x y = f y z + f x (y*z)
    rw [add_comm,hf,add_comm]⟩

/-- All values lie in one finitely generated additive subgroup. -/
theorem finite_lattice [Group.FG G] {f : G → G → ℝ} (hf : Cocycle f) (h : FiniteColumns f) :
    ∃ V : Submodule ℤ ℝ, Module.Finite ℤ V ∧ ∀ x y, f x y ∈ V := by
  obtain ⟨S,hs,hS⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let T := ⋃ y ∈ insert (1:G) S, range (fun x => f x y)
  let V := Submodule.span ℤ T
  have ht : T.Finite := (hS.insert 1).biUnion (fun y _ => h y)
  have he (y) (hy : y ∈ insert 1 S) (x) : f x y ∈ V :=
    Submodule.subset_span (mem_iUnion₂.mpr ⟨y,hy,mem_range_self x⟩)
  refine ⟨V,Module.Finite.span_of_finite ℤ ht,?_⟩
  suffices ∀ y x, f x y ∈ V from fun x y => this y x
  intro y
  have hy : y ∈ Subgroup.closure S := by rw [hs];trivial
  induction hy using Subgroup.closure_induction with
  | mem y hy => exact he y (mem_insert_of_mem _ hy)
  | one => exact he _ (mem_insert _ _)
  | mul a b _ _ ha hb =>
    intro x
    have H := V.sub_mem (V.add_mem (ha x) (hb (x*a))) (hb a)
    rwa [hf,add_sub_cancel_right] at H
  | inv a _ ha =>
    intro x
    have hi := hf x a⁻¹ a
    rw [inv_mul_cancel] at hi
    rw [eq_sub_of_add_eq hi]
    exact V.sub_mem (V.add_mem (he _ (mem_insert _ _) _) (ha _)) (ha _)

theorem lift_coeff (V : Submodule ℤ ℝ) (f : G → G → ℝ) (hf : Cocycle f)
    (h : FiniteColumns f) (hv : ∀ x y, f x y ∈ V) (π : V →ₗ[ℤ] ℤ) :
    (fun x y => (π ⟨f x y, hv x y⟩ : ℝ)) ∈ weakIntegral G := by
  let b := fun x y => (⟨f x y,hv x y⟩ : V)
  refine ⟨fun x y => π (b x y),?_,?_,fun _ _ => rfl⟩
  · intro x y z
    rw [← map_add,← map_add]
    exact congrArg π (Subtype.ext (hf x y z))
  · intro y
    have hb : (range (fun x => b x y)).Finite := by
      apply Finite.of_finite_image (f := fun z : V => (z:ℝ)) _ (Subtype.val_injective.injOn)
      rw [←range_comp]
      exact h y
    obtain ⟨M,hM⟩ := (hb.image (fun z => |π z|)).bddAbove
    exact ⟨M,fun x => hM (mem_image_of_mem _ (mem_range_self x))⟩

theorem span_characterization (G : Type) [Group G] [Group.FG G] :
    columnSpace G = Submodule.span ℝ (integralClasses G) := by
  classical
  refine le_antisymm ?_ (integral_le _)
  rintro _ ⟨c,rfl,hc⟩
  have hf := cocycle_cochain c
  obtain ⟨V,hV,hv⟩ := finite_lattice hf hc
  let e := Module.finBasis ℤ V
  let b := fun x y => (⟨cochain c x y,hv x y⟩ : V)
  let a := fun i x y => ((e.repr (b x y) i : ℤ) : ℝ)
  have ha (i) : a i ∈ weakIntegral G :=
    lift_coeff V (cochain c) hf hc hv (e.coord i)
  have hh (i) : Cocycle (a i) := by
    obtain ⟨f,h,_,h'⟩ := ha i
    intro x y z
    simp only [h', ← Int.cast_add, h x y z]
  let d := fun i => promote (a i) (hh i)
  have he : c = ∑ i, (e i).val • d i := by
    apply Subtype.ext
    funext ⟨x,y⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply]
    change cochain c x y = ∑ i, (e i).val * a i x y
    have h := congrArg V.subtype (e.sum_repr (b x y))
    simp only [map_sum,map_zsmul,zsmul_eq_mul,Submodule.subtype_apply] at h
    simpa only [a,mul_comm] using h.symm
  rw [he,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d i, rfl,ha i⟩)

end
end DenseSpectrum
