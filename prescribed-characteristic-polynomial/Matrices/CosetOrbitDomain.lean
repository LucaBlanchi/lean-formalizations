module

public import Matrices.RelativeUnfolding

@[expose] public section

namespace Matrices
open Set MeasureTheory Function
open scoped Pointwise
noncomputable section

variable {G X : Type*} [Group G] [MulAction G X]

def rightCosetRepresentative (H : Subgroup G) : Quotient (QuotientGroup.rightRel H) → G :=
  Quotient.out

 theorem rightCosetRepresentative_injective (H : Subgroup G) :
    Function.Injective (rightCosetRepresentative H) := Quotient.out_injective

 theorem rightCosetRepresentative_eq {H : Subgroup G}
    {q r : Quotient (QuotientGroup.rightRel H)}
    (h : rightCosetRepresentative H r * (rightCosetRepresentative H q)⁻¹ ∈ H) : q = r := by
  have he : Quotient.mk (QuotientGroup.rightRel H) (rightCosetRepresentative H q) =
      Quotient.mk (QuotientGroup.rightRel H) (rightCosetRepresentative H r) :=
    Quotient.sound ((QuotientGroup.rightRel_apply).mpr h)
  simpa only [rightCosetRepresentative,Quotient.out_eq] using he

 theorem relativeOrbitDomain_covers (H : Subgroup G) (D : Set X)
    (hc : ∀ x : X, ∃ g : G, g • x ∈ D) :
    ∀ x : X, ∃ h : H, h • x ∈ relativeOrbitDomain D (rightCosetRepresentative H) := by
  classical
  intro x
  obtain ⟨g,hg⟩ := hc x
  let q : Quotient (QuotientGroup.rightRel H) := Quotient.mk'' g⁻¹
  let r := rightCosetRepresentative H q
  have hr : r * g ∈ H := by
    have he : Quotient.mk (QuotientGroup.rightRel H) g⁻¹ =
        Quotient.mk (QuotientGroup.rightRel H) r := by
      exact (Quotient.out_eq q).symm
    have hh := (QuotientGroup.rightRel_apply).mp (Quotient.exact he)
    simpa only [inv_inv] using hh
  refine ⟨⟨r*g,hr⟩,mem_iUnion.mpr ⟨q,?_⟩⟩
  change (r*g) • x ∈ r • D
  exact ⟨g • x,hg,(mul_smul r g x).symm⟩

 theorem relativeOrbitDomain_unique (H : Subgroup G) (D : Set X)
    (hD : ∀ x : X, ∃! g : G, g • x ∈ D) :
    ∀ x : X, ∃! h : H, h • x ∈ relativeOrbitDomain D (rightCosetRepresentative H) := by
  classical
  intro x
  obtain ⟨h,hh⟩ := relativeOrbitDomain_covers H D (fun x => (hD x).exists) x
  refine ⟨h,hh,?_⟩
  intro k hk
  obtain ⟨q,hq⟩ := mem_iUnion.mp hh
  obtain ⟨r,hr⟩ := mem_iUnion.mp hk
  rw [mem_smul_set_iff_inv_smul_mem] at hq hr
  change (rightCosetRepresentative H q)⁻¹ • (h.val • x) ∈ D at hq
  change (rightCosetRepresentative H r)⁻¹ • (k.val • x) ∈ D at hr
  rw [← mul_smul] at hq hr
  have he := (hD x).unique hq hr
  have hrel : rightCosetRepresentative H r * (rightCosetRepresentative H q)⁻¹ ∈ H := by
    have he' : rightCosetRepresentative H r * (rightCosetRepresentative H q)⁻¹ = k.val*h.val⁻¹ := by
      calc
        _ = rightCosetRepresentative H r * ((rightCosetRepresentative H q)⁻¹*h.val)*h.val⁻¹ := by group
        _ = k.val*h.val⁻¹ := by rw [he]; group
    rw [he']
    exact H.mul_mem k.property (H.inv_mem h.property)
  have hqr := rightCosetRepresentative_eq hrel
  subst r
  apply Subtype.ext
  exact (mul_left_cancel he).symm

end
end Matrices
