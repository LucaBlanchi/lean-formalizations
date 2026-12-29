module

public import Proofs.OrbitDefs

@[expose] public section

open scoped Simplicial ENNReal
open Finset MeasureTheory
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
  {m n d q : ℕ}

namespace Deck.Crossed
variable {μ : Measure Ω} {G : Deck A Γ D} (P : G.Crossed μ)

def coeff : SimpleFunc Ω ℤ →+ D where
  toFun := fun f => P.ι (realCoeff f)
  map_zero' := by
    have h : realCoeff (0 : SimpleFunc Ω ℤ) = 0 := by
      ext x
      change ((0:ℤ) : ℝ) = 0
      simp
    rw [h, map_zero]
  map_add' := by
    intro f g
    have h : realCoeff (f+g) = realCoeff f + realCoeff g := by
      ext x
      simp [realCoeff]
    rw [h, map_add]

def push (n : ℕ) : Ch (SimpleFunc Ω ℤ) X n →ₗ[ℤ] Ch D X n :=
  (Finsupp.mapRange.addMonoidHom P.coeff).toIntLinearMap

theorem push_apply (c : Ch (SimpleFunc Ω ℤ) X n) (x : X _⦋n⦌) :
    P.push n c x = P.ι (realCoeff (c x)) := rfl

theorem push_single (x : X _⦋n⦌) (r : SimpleFunc Ω ℤ) :
    P.push n (Finsupp.single x r) = Finsupp.single x (P.ι (realCoeff r)) :=
  Finsupp.mapRange_single (hf := P.coeff.map_zero)

theorem push_edge (x : X _⦋n+1⦌) (r : SimpleFunc Ω ℤ) :
    P.push n (edge x r) = edge x (P.ι (realCoeff r)) := by
  simp only [edge, map_sum, map_zsmul, P.push_single]

theorem push_int (b : Chains ℤ X m) :
    P.push m (Finsupp.mapRange.addMonoidHom constant b) = fromInt D b := by
  ext x
  rw [P.push_apply]
  have h : realCoeff (constant (Ω := Ω) (b x)) = (b x : SimpleFunc Ω ℝ) := by
    ext y
    simp [realCoeff, constant]
  change P.ι (realCoeff (constant (b x))) = ↑(b x)
  rw [h, map_intCast]

theorem push_rel (n : ℕ) : P.rel n ≤ (G.source n).comap (P.push n) := by
  refine sup_le (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
    (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x,hx,r,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, P.push_single]
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, hx, _, rfl⟩)
  · rintro _ ⟨g,x,r,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, P.push_single, P.push_single, P.equiv]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨g,x,_,rfl⟩)
  · rintro _ ⟨x,r,hr,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, P.push_single, P.ae _ hr, Finsupp.single_zero]
    exact zero_mem _

theorem push_cycle (c : Ch (SimpleFunc Ω ℤ) X m) (h : P.isCycle c) :
    G.isCycle (P.push m c) := by
  cases m with
  | zero => trivial
  | succ n =>
    have hh := Submodule.mem_comap.mp (P.push_rel n (show c.sum edge ∈ P.rel n from h))
    simp only [Finsupp.sum, map_sum, P.push_edge] at hh
    rw [Deck.isCycle, Finset.univ_eq_attach,
      Finset.sum_attach (P.push (n+1) c).support (fun x => edge x (P.push (n+1) c x))]
    change (Finsupp.mapRange P.coeff P.coeff.map_zero c).sum edge ∈ G.source n
    rw [Finsupp.sum_mapRange_index (by intro x; simp [edge] : ∀ x : X _⦋n+1⦌, edge x (0:D) = 0)]
    exact hh

theorem push_homologous (c : Ch (SimpleFunc Ω ℤ) X m) (b : Chains ℤ X m)
    (h : P.represents c b) : G.homologous (P.push m c) (fromInt D b) := by
  let Z : Submodule ℤ (Ch D X m) := Submodule.span ℤ {z | ∃ x r, z = edge (n := m) x r}
  have hh : P.rel m ⊔ Submodule.span ℤ {z | ∃ x r, z = edge (n := m) x r} ≤
      (G.source m ⊔ Z).comap (P.push m) := by
    refine sup_le (le_trans (P.push_rel m) (Submodule.comap_mono le_sup_left))
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨x,r,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, P.push_edge]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨x,_,rfl⟩)
  have he := Submodule.mem_comap.mp (hh h)
  rw [map_sub, P.push_int] at he
  exact he

end Deck.Crossed

end
end CapVolume
