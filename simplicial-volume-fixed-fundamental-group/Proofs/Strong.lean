module

public import Proofs.Separated
public import Proofs.Rounding

@[expose] public section

namespace DenseSpectrum

open SemidirectProduct groupCohomology

def NoTorsion (G : Type) [Group G] := ∀ g : G, ∀ n : ℕ, n ≠ 0 → g^n = 1 → g = 1

theorem no_torsion (G : Type) [Group G] [IsMulTorsionFree G] : NoTorsion G :=
  fun _ _ hn h => (pow_left_injective hn) (h.trans (one_pow _).symm)

theorem no_sub {G : Type} [Group G] (h : NoTorsion G) (H : Subgroup G) : NoTorsion H := by
  intro g n hn he
  exact Subtype.ext (h g.val n hn (congrArg Subtype.val he))

theorem no_extension {G N : Type} [Group G] [Group N] (hg : NoTorsion G)
    (hn : NoTorsion N) (ρ : G →* MulAut N) : NoTorsion (N ⋊[ρ] G) := by
  intro g n h he
  have hr : g.right = 1 := hg _ n h (by
    change (rightHom g)^n = 1
    rw [← map_pow,he,map_one])
  have hg' : g = inl g.left := SemidirectProduct.ext rfl hr
  have hl : g.left ^ n = 1 := by
    conv at he => lhs;rw [hg']
    rw [← map_pow] at he
    exact inl_injective (he.trans (map_one _).symm)
  exact SemidirectProduct.ext (hn _ n h hl) hr

theorem torsion_free : NoTorsion compressed := by
  have hz : NoTorsion Z := no_torsion _
  have hb : NoTorsion Base := no_extension hz (no_torsion _) _
  have hd : NoTorsion D := no_sub (no_extension hb (no_torsion _) _) D
  have hh : NoTorsion (Slot → D) := by
    intro f n h he
    funext i
    exact hd _ n h (congrFun he i)
  exact no_sub (no_extension hz hh rotate) _

/-- A two-generated, torsion-free, residually finite example. -/
theorem strong :
    ∃ (G : Type) (_ : Group G), (∃ x y : G, Subgroup.closure ({x,y} : Set G) = ⊤) ∧
      Group.ResiduallyFinite G ∧ NoTorsion G ∧
      ∃ c : (ℕ → Bool) → cocycles₂ (trivialReal G),
        (∀ x g h, |cochain (c x) g h| ≤ 234) ∧
        LinearIndependent ℝ (fun x =>
          (Submodule.span ℝ (weakClass G ∩ integralClass G)).mkQ (H2π _ (c x))) := by
  refine ⟨compressed,inferInstance,two_gen,residual,torsion_free,realization,fun _ => induce_bound _,?_⟩
  have := fg_compressed
  rw [← weak_integral_span]
  exact independent

end DenseSpectrum

namespace DenseSpectrum

open groupCohomology

theorem paper_statement :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧
      ∃ c : cocycles₂ (trivialReal G), (∃ M : ℝ, ∀ g h, |cochain c g h| ≤ M) ∧
      H2π _ c ∉ Submodule.span ℝ (weakClass G ∩ integralClass G) := by
  obtain ⟨G,groupG,⟨x,y,h⟩,_,_,c,hc,hi⟩ := strong
  let i : ℕ → Bool := fun _ => false
  refine ⟨G,groupG,Group.fg_iff.mpr ⟨_,h,by simp⟩,c i,⟨234,hc i⟩,?_⟩
  intro hm
  exact hi.ne_zero i (Submodule.Quotient.mk_eq_zero _ |>.mpr hm)

end DenseSpectrum
