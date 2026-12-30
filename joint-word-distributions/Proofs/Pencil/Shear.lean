module
public import Proofs.Pencil.Net
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem apart {x y : V} (h : ¬∃ c : K, c • y = x) :
    ∃ l : Dual K V, l x = 1 ∧ l y = 0 := by
  let S := Submodule.span K {y}
  have hx : S.mkQ x ≠ 0 := fun e => h (Submodule.mem_span_singleton.mp
    ((Submodule.Quotient.mk_eq_zero S).mp e))
  obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one K hx
  refine ⟨l.comp S.mkQ,hl,?_⟩
  have hy : S.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
    (Submodule.subset_span (by simp))
  simp [hy]

theorem both {X : Type} [AddCommGroup X] (f g : X → K)
    (hf : ∀ x y, f (x+y) = f x + f y) (hg : ∀ x y, g (x+y) = g x + g y)
    (hx : ∃ x, f x ≠ 0) (hy : ∃ y, g y ≠ 0) : ∃ z, f z ≠ 0 ∧ g z ≠ 0 := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  by_cases gx : g x = 0
  · by_cases fy : f y = 0
    · exact ⟨x+y,by simpa [hf,fy],by simpa [hg,gx]⟩
    exact ⟨y,fy,hy⟩
  exact ⟨x,hx,gx⟩

variable [FiniteDimensional K V]

theorem shear (l : Dual K V) (d : V) (h : 1 + l d ≠ 0) :
    ∃ T : V ≃ₗ[K] V, ∀ x, T x = x + l x • d := by
  let f := (LinearMap.id : V →ₗ[K] V) + l.smulRight d
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    change x + l x • d = 0 at hx
    have e : l x * (1 + l d) = 0 := by simpa [mul_add] using congrArg l hx
    simpa [(mul_eq_zero.mp e).resolve_right h] using hx
  exact ⟨LinearEquiv.ofInjectiveEndo f hi,fun _ => rfl⟩

theorem pivot {x y z : V} (hx : ¬∃ c : K, c • z = x) (hy : ¬∃ c : K, c • z = y) :
    ∃ T : V ≃ₗ[K] V, T x = y ∧ T z = z := by
  obtain ⟨f,fx,fz⟩ := apart hx
  obtain ⟨g,gy,gz⟩ := apart hy
  have hh : ∃ l : Dual K V, l x = 1 ∧ l y ≠ 0 ∧ l z = 0 := by
    by_cases h : f y = 0
    · by_cases h' : g x = 0
      · exact ⟨f+g,by simp [fx,h'],by simp [h,gy],by simp [fz,gz]⟩
      exact ⟨(g x)⁻¹ • g,by simp [h'],by simp [gy,h'],by simp [gz]⟩
    exact ⟨f,fx,h,fz⟩
  obtain ⟨l,lx,ly,lz⟩ := hh
  obtain ⟨T,ht⟩ := shear l (y-x) (by simpa [lx,add_comm] using ly)
  exact ⟨T,by simp [ht,lx],by simp [ht,lz]⟩

theorem pivot_one {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ T : V ≃ₗ[K] V, T x = y := by
  obtain ⟨T,h,_⟩ := pivot (K := K) (z := 0) (x := x) (y := y) (by simp [Ne.symm hx])
    (by simp [Ne.symm hy])
  exact ⟨T,h⟩

def Homogeneous (K : Type) [Field K] [Module K V] (f : V ≃ V) :=
  ∀ (c : K) (x : V), f (c • x) = c • f x

omit [FiniteDimensional K V] in
theorem Homogeneous.zero {f : V ≃ V} (h : Homogeneous K f) : f 0 = 0 := by
  simpa using h 0 0

theorem two_points {f : V ≃ V} (h : Homogeneous K f) (x y : V) :
    ∃ T : V ≃ₗ[K] V, T x = f x ∧ T y = f y := by
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · exact ⟨LinearEquiv.refl _ _,by simp [h.zero],by simp [hy,h.zero]⟩
    obtain ⟨T,ht⟩ := pivot_one (K := K) (y := f y) hy (by rw [← h.zero]; exact f.injective.ne hy)
    exact ⟨T,by simp [h.zero],ht⟩
  obtain ⟨T,ht⟩ := pivot_one (K := K) hx (y := f x) (by rw [← h.zero]; exact f.injective.ne hx)
  by_cases hy : ∃ c : K, c • x = y
  · obtain ⟨c,rfl⟩ := hy
    exact ⟨T,ht,by rw [h,map_smul,ht]⟩
  obtain ⟨U,hu,hv⟩ := pivot (K := K) (x := T y) (y := f y) (z := f x)
    (by rintro ⟨c,e⟩; exact hy ⟨c,T.injective (by rw [map_smul,ht,e])⟩)
    (by rintro ⟨c,e⟩; exact hy ⟨c,f.injective (by rw [h,e])⟩)
  exact ⟨T.trans U,by simp [ht,hv],hu⟩

end WordTests.Pencil
