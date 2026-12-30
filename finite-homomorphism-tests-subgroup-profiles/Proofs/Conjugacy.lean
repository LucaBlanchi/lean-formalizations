module

public import Proofs.TransportSub

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}

variable {W V : Submodule (ZMod p) K}
open G

def Conjugate {X : Type} [Group X] (H J : Subgroup X) :=
  ∃ g : X, ∀ y, y ∈ J ↔ ∃ x ∈ H, g*x*g⁻¹ = y

lemma Conjugate.horizontal_eq {H J : Subgroup (G C a)} (e : Conjugate H J) :
    horizontal H = horizontal J := by
  obtain ⟨g,hg⟩ := e
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,(hg _).mpr ⟨_,hu,conj_inc g u⟩,by rw [map_add,C.ts,add_zero]⟩
  rintro ⟨u,hu,rfl⟩
  obtain ⟨y,hy,he⟩ := (hg _).mp hu
  rw [conj] at he
  have ht := congrArg G.t he
  simp only [t_mul,t_z,zero_add,t_inc] at ht
  have he' := congrArg (fun z => C.top z.v) he
  simp only [top_mul,v_z,C.ts,zero_add,v_inc] at he'
  exact ⟨y.v,by rw [← eq_inc ht]; exact hy,he'⟩

namespace Transport
variable (d : Transport C a b W V) {H J : Subgroup (G C a)}

lemma defect_form (g : G C a) (u x : C.V) (k : ℕ) :
    defect g (form C a u x k) = g.t • (a * C.top u) +
      (k : ZMod p) • (g.t • (a * C.top x) - a*C.top g.v) := by
  rw [defect,form_top,form_t,mul_add,mul_smul_comm,smul_add,smul_sub,
    smul_comm g.t (k : ZMod p),add_sub_assoc]

lemma transport_conjugator (hb : b ≠ 0) (h : horizontal H = W) (g : G C a) :
    ∃ r : G C b, ∀ y ∈ H, d.send (g*y*g⁻¹) = r*d.send y*r⁻¹ := by
  obtain ⟨x,hx⟩ := normal_forms H
  let c := d.S (g.t • (a*C.top x) - a*C.top g.v)
  obtain ⟨v,hv⟩ := C.onto ((g.t • (b*C.top (d.T x)) - c)/b)
  let r : G C b := ⟨v,g.t⟩
  have hr : r.t • (b*C.top (d.T x)) - b*C.top r.v = c := by
    change g.t • (b*C.top (d.T x)) - b*C.top v = c
    rw [hv,mul_div_cancel₀ _ hb,sub_sub_cancel]
  refine ⟨r,fun y hy => ?_⟩
  rw [conj,conj,d.send_z_mul]
  have he : d.S (defect g y) = defect r (d.send y) := by
    obtain ⟨u,k,hu,rfl⟩ := hx y hy
    rw [h] at hu
    rw [d.send_form _ _ hu,defect_form,defect_form,hr,map_add,map_smul,map_smul,
      d.intertwine _ hu,d.top]
  rw [he]

lemma mapped_conjugate (hb : b ≠ 0) (h : horizontal H = W) (j : horizontal J = W)
    (e : Conjugate H J) : Conjugate (d.mapped H h) (d.mapped J j) := by
  obtain ⟨g,hg⟩ := e
  obtain ⟨r,hr⟩ := d.transport_conjugator hb h g
  refine ⟨r,fun y => ?_⟩
  constructor
  · obtain ⟨z,rfl⟩ := d.equiv.surjective y
    change d.send z ∈ _ → _
    rw [d.send_mem,hg]
    rintro ⟨x,hx,rfl⟩
    exact ⟨_,(d.send_mem H h _).mpr hx,(hr _ hx).symm⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨y,rfl⟩ := d.equiv.surjective x
  have hy := (d.send_mem H h _).mp hx
  rw [show d.equiv y = d.send y from rfl,← hr _ hy,d.send_mem]
  exact (hg _).mpr ⟨_,hy,rfl⟩

end Transport
end TwoProfiles.Siblings
