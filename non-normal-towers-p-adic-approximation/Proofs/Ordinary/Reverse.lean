module
public import Proofs.Ordinary.Bridge

@[expose] public noncomputable section
namespace NonNormalTower.Ordinary
open Function Finset Filter
open scoped Classical

open Monoid Mapping
variable {p : ℕ} {R : Type} [CommRing R]
variable {K : Subgroup (GroupAt p)} {c d : cycles K R} {s t : Cells2 K R}

lemma Link.coboundary (e : Link c t) (ht : t = 0) : c ∈ LinearMap.range (cob K R) := by
  obtain ⟨b,u,f,h,h',w,rfl⟩ := e
  obtain ⟨v,hv,dv⟩ := from_cells f ht
  obtain ⟨r,hr⟩ := integrate (u-v) (by rw [bd_sub,w,dv,sub_self])
  let a (g : K) (z : GroupAt p) := b g z - (r (z*g) - r z)
  have hc (g : K) : grad (a g) = 0 := by
    change grad (b g - ((fun z => r (z*g)) - r)) = _
    rw [grad_sub,grad_sub,grad_right,hr,right_sub,hv,sub_sub_sub_cancel_right,h',sub_self]
  refine ⟨fun g => a g 1,?_⟩
  apply Subtype.ext; funext g j
  change a j 1 - a (g*j) 1 + a g 1 = c.val g j
  rw [← constant _ (hc j) (1*g),← h g j 1]
  simp only [a,Subgroup.coe_mul,mul_assoc]
  ring

lemma lift_cells [Fact p.Prime] (t : Cells2 K R) : ∃ c : cycles K R, Link c t := by
  obtain ⟨f,rfl⟩ := surj_q K t
  obtain ⟨u,hu⟩ := onto_bd (pull K f)
  have integrate' (g : K) : ∃ r, grad r = right g u - u := by
    apply integrate
    rw [bd_sub,sub_eq_zero]
    funext i z
    rw [bd_right,hu]
    have eq : (↑(z*g) : GroupAt p ⧸ K) = ↑z := by
      symm
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact g.property
    simp only [pull,eq]
  choose b hb using integrate'
  let d (g j : K) (z : GroupAt p) := b j (z*g) - b (g*j) z + b g z
  have hc (g j : K) : grad (d g j) = 0 := by
    change grad (((fun z => b j (z*g))-b (g*j))+b g) = 0
    rw [grad_add,grad_sub,grad_right,hb,hb,hb,right_sub,Subgroup.coe_mul,right_mul]
    abel
  have hz : (fun g j => d g j 1) ∈ cycles K R := by
    intro g j k
    change d j k 1 - d (g*j) k 1 + d g (j*k) 1 - d g j 1 = 0
    rw [← constant _ (hc j k) (1*g)]
    simp only [d,Subgroup.coe_mul,mul_assoc]
    ring
  exact ⟨⟨_,hz⟩,b,u,f,fun g j z => constant _ (hc g j) z,fun g => (hb g).symm,hu,rfl⟩

end NonNormalTower.Ordinary
