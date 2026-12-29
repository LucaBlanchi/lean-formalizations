module

public import Proofs.Faithful

@[expose] public noncomputable section

namespace PadicBetti.Power

open Covers Affine Classical

variable {p m N : ℕ} [hp : Fact p.Prime] {H : Type} [Group H]
    (q : Big p →* H) (hq : Function.Surjective q)
    (e : filtration p N ≤ q.ker) (t : q.ker ≤ filtration p m)

def J := (q.comp (MonoidHom.inr (Target p) (Congruence.P p))).range

include hq in
lemma normal : (J q).Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ h
  obtain ⟨g,rfl⟩ := hq h
  refine ⟨g.2*x*g.2⁻¹,?_⟩
  change q (1,_) = q g * q (1,x) * (q g)⁻¹
  rw [← map_inv,← map_mul,← map_mul]
  congr 1; ext <;> simp

variable [hn : (J q).Normal]
abbrev quotient := QuotientGroup.mk' (J q)

def projectD := ((quotient q).comp q).comp (MonoidHom.inl (Target p) (Congruence.P p))

lemma kills (s : Congruence.P p) : quotient q (q (1,s)) = 1 :=
  QuotientGroup.eq_one_iff _ |>.mpr ⟨s,rfl⟩

lemma through (g : Big p) : quotient q (q g) = projectD q g.1 := by
  change _ = quotient q (q (g.1,1))
  calc
    _ = quotient q (q ((g.1,1)*(1,g.2))) := by simp
    _ = _ := by rw [map_mul,map_mul,kills,mul_one]

include hq in
lemma ontoD : Function.Surjective (projectD q) := by
  intro z
  obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective (J q) z
  obtain ⟨g,rfl⟩ := hq h
  exact ⟨_,(through q g).symm⟩

include e in
lemma upper : Target.levels p N ≤ (projectD q).ker := by
  intro g hg
  have hh : (g,(1:Congruence.P p)) ∈ filtration p N :=
    (filtration_iff _ _).mpr ⟨hg,map_one _⟩
  rw [MonoidHom.mem_ker,projectD,MonoidHom.comp_apply,MonoidHom.comp_apply]
  rw [show MonoidHom.inl (Target p) (Congruence.P p) g = (g,1) from rfl,MonoidHom.mem_ker.mp (e hh),
    map_one]

include t in
lemma lowerD : (projectD q).ker ≤ Target.levels p m := by
  intro g hg
  have H : q (g,1) ∈ (quotient q).ker := hg
  rw [quotient,QuotientGroup.ker_mk'] at H
  obtain ⟨s,hs⟩ := H
  have he : (g,1)*(1,s)⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,show q (1,s) = _ from hs,mul_inv_cancel]
  simpa using ((filtration_iff _ _).mp (t he)).1

include e hq t in
lemma bridge : ∃ B : Bridge p m N (H ⧸ J q), ∀ g, B.out (Target.red N g) = projectD q g := by
  obtain ⟨f,hf,ef⟩ := quotient_map (Target.red N) (projectD q)
    (Target.red_surjective _) (ontoD q hq) (upper q e)
  obtain ⟨g,hg,eg⟩ := quotient_map (projectD q) (Target.red m)
    (ontoD q hq) (Target.red_surjective _) (lowerD q t)
  exact ⟨⟨f,hf,g,hg,fun x => by rw [ef,eg]⟩,ef⟩

end PadicBetti.Power
