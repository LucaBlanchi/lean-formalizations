module

public import Matrices.KernelDim
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! Primary layers in the prescribed-characteristic-polynomial count (§§2–3). -/
namespace Matrices
open Polynomial Module LinearMap Submodule
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Realise the quotient of successive kernels inside the first kernel.
The index is zero based. -/
def columnLayer (F : Module.End K V) (j : ℕ) :=
  (ker (F^(j+1))).map (F^j)

theorem columnLayer_eq (F : Module.End K V) (j : ℕ) :
    columnLayer F j = ker F ⊓ LinearMap.range (F^j) := by
  ext x
  rw [columnLayer,mem_map,mem_inf,mem_range]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [mem_ker,pow_succ',Module.End.mul_apply] at hy
    exact ⟨hy, y,rfl⟩
  · rintro ⟨hx,y,rfl⟩
    exact ⟨y,by rw [mem_ker,pow_succ',Module.End.mul_apply]; exact hx,rfl⟩

theorem columnLayer_step (F : Module.End K V) (j : ℕ) :
    columnLayer F (j+1) ≤ columnLayer F j := by
  rw [columnLayer_eq,columnLayer_eq]
  refine inf_le_inf_left _ ?_
  rw [pow_succ]
  exact range_comp_le_range F (F^j)

def columnMap (F : Module.End K V) (j : ℕ) :=
  (F^j).domRestrict (ker (F^(j+1)))

def columnQuotient (F : Module.End K V) (j : ℕ) :
    (ker (F^(j+1)) ⧸ ker (columnMap F j)) ≃ₗ[K] columnLayer F j :=
  (columnMap F j).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (range_domRestrict _ _))

theorem columnMap_ker (F : Module.End K V) (j : ℕ) :
    ker (columnMap F j) = (ker (F^j)).comap (ker (F^(j+1))).subtype :=
  ker_domRestrict _ _

/-- On these quotient models the map induced by F is literally inclusion. -/
theorem columnMap_step (F : Module.End K V) (j : ℕ) (x : ker (F^(j+2))) :
    ∃ y : ker (F^(j+1)), y.val = F x.val ∧ columnMap F j y = columnMap F (j+1) x := by
  rcases x with ⟨x,hx⟩
  rw [mem_ker,pow_succ F (j+1),Module.End.mul_apply] at hx
  exact ⟨⟨F x,hx⟩,rfl,by change (F^j) (F x) = (F^(j+1)) x; rw [pow_succ,Module.End.mul_apply]⟩

theorem columnLayer_invariant (A : Module.End K V) (p : K[X]) (j : ℕ) :
    ∀ x ∈ columnLayer (aeval A p) j, A x ∈ columnLayer (aeval A p) j := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨A x,?_,?_⟩
  · rw [← map_pow] at hx ⊢
    exact maps_ker_aeval A _ x hx
  · rw [← map_pow,← Module.End.mul_apply,← Module.End.mul_apply]
    have h : aeval A (p^j) * A = A * aeval A (p^j) := by
      simpa only [map_mul,aeval_X] using congrArg (aeval A) (mul_comm (p^j) X)
    rw [h]

theorem columnLayer_annihilated (A : Module.End K V) (p : K[X]) (j : ℕ) :
    aeval (A.restrict (columnLayer_invariant A p j)) p = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [restrict_aeval_apply]
  exact (show columnLayer (aeval A p) j ≤ ker (aeval A p) by rw [columnLayer_eq]; exact inf_le_left) x.property

variable [FiniteDimensional K V]

theorem columnLayer_rank (F : Module.End K V) (j : ℕ) :
    finrank K (columnLayer F j) + finrank K (ker (F^j)) = finrank K (ker (F^(j+1))) := by
  have hj : ker (F^j) ≤ ker (F^(j+1)) := by
    rw [pow_succ']
    exact ker_le_ker_comp _ _
  have h := finrank_range_add_finrank_ker (columnMap F j)
  rw [columnMap_ker,(comapSubtypeEquivOfLe hj).finrank_eq,columnMap,range_domRestrict] at h
  exact h

theorem columnLayer_charpoly (A : Module.End K V) {p : K[X]} (hm : p.Monic)
    (hi : Irreducible p) (j : ℕ) :
    ∃ a : ℕ, (A.restrict (columnLayer_invariant A p j)).charpoly = p^a ∧
      finrank K (columnLayer (aeval A p) j) = p.natDegree * a := by
  have h := charpoly_dvd_pow_of_annihilated (columnLayer_annihilated A p j)
  obtain ⟨a,_,ha⟩ := (dvd_prime_pow hi.prime _).mp h
  have he := eq_of_monic_of_associated (LinearMap.charpoly_monic _) (hm.pow a) ha
  refine ⟨a,he,?_⟩
  rw [← LinearMap.charpoly_natDegree (A.restrict (columnLayer_invariant A p j)),he,
    natDegree_pow,mul_comm]

def primaryColumn (A : Module.End K V) (p : K[X]) (j : ℕ) :=
  finrank K (columnLayer (aeval A p) j) / p.natDegree

theorem primaryColumn_antitone (A : Module.End K V) (p : K[X]) :
    Antitone (primaryColumn A p) := by
  apply antitone_nat_of_succ_le
  intro j
  exact Nat.div_le_div_right (Submodule.finrank_mono (columnLayer_step _ j))

theorem primaryColumn_rank (A : Module.End K V) {p : K[X]} (hm : p.Monic)
    (hi : Irreducible p) (j : ℕ) :
    p.natDegree * primaryColumn A p j = finrank K (columnLayer (aeval A p) j) := by
  obtain ⟨a,_,ha⟩ := columnLayer_charpoly A hm hi j
  exact Nat.mul_div_cancel' (show p.natDegree ∣ _ from ⟨a,ha⟩)

theorem primaryColumn_difference (A : Module.End K V) {p : K[X]} (hm : p.Monic)
    (hi : Irreducible p) (j : ℕ) :
    p.natDegree * primaryColumn A p j =
      finrank K (ker (aeval A (p^(j+1)))) - finrank K (ker (aeval A (p^j))) := by
  rw [primaryColumn_rank A hm hi,map_pow,map_pow,← columnLayer_rank,Nat.add_sub_cancel]

end
end Matrices
