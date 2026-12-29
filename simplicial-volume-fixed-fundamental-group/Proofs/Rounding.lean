module

public import Proofs.Span

@[expose] public section

namespace DenseSpectrum

open groupCohomology

noncomputable section

def weakClass (G : Type) [Group G] : Set (H2 (trivialReal G)) :=
  {z | ∃ c : cocycles₂ (trivialReal G), H2π _ c = z ∧ ∀ y, ∃ M : ℝ, ∀ x, |cochain c x y| ≤ M}

def integralClass (G : Type) [Group G] : Set (H2 (trivialReal G)) :=
  {z | ∃ c : cocycles₂ (trivialReal G), H2π _ c = z ∧
         ∃ f : G → G → ℤ, ∀ x y, cochain c x y = (f x y : ℝ)}

/-- Both properties can be imposed on the same cocycle. -/
theorem rounding (G : Type) [Group G] :
    integralClasses G = weakClass G ∩ integralClass G := by
  ext z
  constructor
  · rintro ⟨c,hc,f,_,hb,he⟩
    refine ⟨⟨c,hc,?_⟩,c,hc,f,he⟩
    intro y
    obtain ⟨M,hM⟩ := hb y
    refine ⟨M,fun x => ?_⟩
    rw [he]
    exact_mod_cast hM x
  · rintro ⟨⟨d,hd,hb⟩,c,hc,f,hf⟩
    obtain ⟨u,hu⟩ := (H2π_eq_iff c d).mp (hc.trans hd.symm)
    have he (x y : G) : cochain c x y - cochain d x y = δ u x y := by
      have hh := congrFun hu (x,y)
      rw [d₁₂_hom_apply, Pi.sub_apply] at hh
      change (u y : ℝ) - u (x*y) + u x = cochain c x y - cochain d x y at hh
      rw [← hh]
      unfold δ
      ring
    let a : G → ℤ := fun x => ⌊(u x : ℝ)⌋
    let A : G → ℝ := fun x => a x
    let f' := fun x y => f x y - δ a x y
    let e := fun x y => cochain c x y - δ A x y
    have ee (x y : G) : e x y = (f' x y : ℝ) := by simp [e,f',hf,A,δ]
    have h : Cocycle e := by
      intro x y z
      simp only [e,δ,mul_assoc]
      linarith [cocycle_cochain c x y z]
    refine ⟨promote e h,?_,f',?_,?_,ee⟩
    · rw [← hc,eq_comm]
      apply (H2π_eq_iff _ _).mpr
      refine ⟨A,?_⟩
      funext ⟨x,y⟩
      rw [d₁₂_hom_apply, Pi.sub_apply]
      change (A y : ℝ) - A (x*y) + A x = cochain c x y - e x y
      unfold e δ
      ring
    · intro x y z
      have h' := h x y z
      simp only [ee] at h'
      exact_mod_cast h'
    · intro y
      obtain ⟨M,hM⟩ := hb y
      refine ⟨⌈M+2⌉,fun x => ?_⟩
      suffices |(f' x y:ℝ)| ≤ (⌈M+2⌉:ℝ) by exact_mod_cast this
      rw [← ee]
      have h₁ (x : G) : A x ≤ u x := Int.floor_le _
      have h₂ (x : G) : u x < A x + 1 := Int.lt_floor_add_one _
      have hv := he x y
      unfold δ at hv
      unfold e δ
      obtain ⟨l,r⟩ := abs_le.mp (hM x)
      apply le_trans _ (Int.le_ceil _)
      rw [abs_le]
      constructor <;> linarith [h₁ x,h₁ y,h₁ (x*y),h₂ x,h₂ y,h₂ (x*y)]

theorem weak_integral_span (G : Type) [Group G] [Group.FG G] :
    columnSpace G = Submodule.span ℝ (weakClass G ∩ integralClass G) := by
  rw [span_characterization,rounding]

end
end DenseSpectrum
