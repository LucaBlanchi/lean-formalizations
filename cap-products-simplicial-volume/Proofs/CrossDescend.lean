module

public import Proofs.CrossLeibniz

@[expose] public section

open scoped Simplicial ENNReal
open Finset MeasureTheory
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
  {m n d q : ℕ}

namespace Deck
variable (G : Deck A Γ D)

def relative (x : X _⦋q⦌) : D →ₗ[D] (Ch D X q ⧸ G.balanced q) :=
  (G.balanced q).mkQ.comp (Finsupp.lsingle x)

theorem rel_equiv (g : Γ) (x : X _⦋q⦌) (r : D) :
    G.relative (G.act g x) r = G.relative x (r * (G.ρ g).val) := by
  apply (Submodule.Quotient.eq _).mpr
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨g,x,r,rfl⟩)

theorem rel_sub {x : X _⦋q⦌} (hx : x ∈ A.obj _) (r : D) : G.relative x r = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.mem_sup_left (Submodule.subset_span ⟨x,hx,r,rfl⟩)

theorem cap_is_cycle (c : Ch D X m) (hc : G.isCycle c)
    (d : ℕ) (hd : d ≤ m) (a : G.coc d) :
    G.cap c d a ∈ G.hom (m-d) := by
  let z := fun q => ∑ j : c.support, a.val (front d j.val) •
    Finsupp.single (back q j.val) (c j)
  refine Submodule.mem_map.mpr ⟨z (m-d), ?_, ?_⟩
  · generalize hq : m-d = t
    cases t with
    | zero => exact Submodule.mem_top
    | succ q =>
      cases m with
      | zero => omega
      | succ n =>
        have h := G.cycle_pair c hc a.val a.property.2 (G.relative (q := q)) G.rel_equiv
          (fun _ hx => G.rel_sub hx) (by omega)
        have ha : ∀ x, δ ℤ a.val x = 0 := a.property.1
        simp only [ha, zero_smul, zero_add, ← smul_sum] at h
        have h' := (IsUnit.smul_eq_zero (IsUnit.pow d (IsUnit.neg (isUnit_one (M := ℤ))))).mp h
        rw [cycles, Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero]
        change (G.balanced q).mkQ _ = 0
        simp only [z, map_sum, map_smul, bd_single, edge, map_zsmul]
        exact h'
  · rw [cap, LinearMap.comp_apply, G.weighted, testChain, Finsupp.lsum_apply, Finsupp.sum,
      ← Finset.sum_attach c.support (fun x => G.test a (m-d) x (c x))]
    simp only [z, map_sum, map_smul, Finset.univ_eq_attach]
    rfl

def capMap (c : Ch D X m) (hc : G.isCycle c) (d : ℕ) (hd : d ≤ m) :
    G.Coh d →ₗ[D] G.hom (m-d) :=
  (G.cob d).liftQ
    ((G.cap c d).codRestrict _ (G.cap_is_cycle c hc d hd))
    (by
      intro a ha
      apply LinearMap.mem_ker.mpr
      exact Subtype.ext (LinearMap.mem_ker.mp (G.cap_kills_exacts c hc d hd ha)))

/-- Descent for arbitrary D with conjugate coefficient action, including
the parametrised and constant representatives used for measured bounds. -/
theorem descends (b : Ch D X m) (hb : G.isCycle b) (d : ℕ) (hd : d ≤ m) :
    ∃ f : G.Coh d →ₗ[D] G.hom (m-d),
      (∀ c : Ch D X m, G.homologous c b →
        ∀ a : G.coc d, (f ((G.cob d).mkQ a)).val = G.cap c d a) ∧
      f.range.map (G.hom (m-d)).subtype = (G.cap b d).range := by
  let f := G.capMap b hb d hd
  refine ⟨f, ?_, ?_⟩
  · intro c h a
    rw [G.cap_congr c b h d hd]
    rfl
  · rw [← LinearMap.range_comp, ← LinearMap.range_comp_of_range_eq_top _
          (Submodule.range_mkQ (G.cob d))]
    rfl

end Deck

end
end CapVolume
