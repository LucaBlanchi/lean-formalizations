module

public import Proofs.Limit

@[expose] public noncomputable section

namespace ProfiniteFibres

open Filter CategoryTheory ProfiniteGrp ProfiniteCompletion

set_option maxHeartbeats 800000

variable {ι G H : Type} [Group G] [Group H] {u : Ultrafilter ι}
    {M : ι → G → H} {N : ι → H → G}

lemma Consistent.inverse (h : Consistent u M) (k : Consistent u N)
    (hi : ∀ i g, N i (M i g) = g) : h.extend ≫ k.extend = 𝟙 (Hat G) := by
  apply lift_unique (G:=GrpCat.of G)
  apply ConcreteCategory.hom_ext
  intro g
  change k.extend (h.extend (point G g)) = point G g
  rw [h.extend_point]
  apply components
  intro K
  obtain ⟨φ,hφ,hM⟩ := h.limit_probe (k.extend ≫ testAt K)
  obtain ⟨ψ,hψ,hN⟩ := k.limit_probe (testAt K)
  obtain ⟨i,hiM,hiN⟩ := (hM.and hN).exists
  have he : testAt K (k.extend (point H (M i g))) = φ g := hiM g
  rw [k.extend_point] at he
  refine (hφ g).trans (he.symm.trans ((hψ _).trans ?_))
  rw [← hiN (M i g),hi]

theorem Consistent.completion_iso (h : Consistent u M) (k : Consistent u N)
    (hi : ∀ i g, N i (M i g) = g) (hj : ∀ i x, M i (N i x) = x) :
    Nonempty (Hat G ≅ Hat H) :=
  ⟨⟨h.extend,k.extend,h.inverse k hi,k.inverse h hj⟩⟩

namespace Input

variable {B R Q A : Type} [Group B] [Group R] [Group Q] [Group A] [Group.FG A]
  (I : Input B R Q) (ρ : Double R × Double R →* MulAut A)

theorem one_genus (s t : R) :
    Nonempty (Hat (I.Extension ρ s) ≅ Hat (I.Extension ρ t)) := by
  obtain ⟨u,V,h⟩ := I.align s t
  exact (I.coherent ρ h).completion_iso (I.coherent ρ (I.aligned_symm h))
    (fun i => (I.change ρ s t (V i)).left_inv)
    (fun i => (I.change ρ s t (V i)).right_inv)

end Input
end ProfiniteFibres
