module

public import Proofs.Single.Stages

public import Proofs.Single.Cost

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
namespace Local
open Matrix Power Power.Congruence
variable {p s : ℕ} [hp : Fact p.Prime]
open Covers Affine
variable (hs : 2 ≤ s)
variable {H : Type} [Group H] {N m : ℕ} (q : Space p s →* H) (hq : Function.Surjective q)
    (hi : stage p hs N ≤ q.ker) (lo : q.ker ≤ stage p hs m)

def part := (q.comp (MonoidHom.inr (Target p) (M p s))).range

include hq in
lemma normal : (part q).Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ h
  obtain ⟨g,rfl⟩ := hq h
  refine ⟨g.2*x*g.2⁻¹,?_⟩
  change q (1,_) = q g * q (1,x) * (q g)⁻¹
  rw [← map_inv,← map_mul,← map_mul]
  congr 1; ext <;> simp

variable [hn : (part q).Normal]
abbrev frontMap := QuotientGroup.mk' (part q)

def front := ((frontMap q).comp q).comp (MonoidHom.inl (Target p) (M p s))

lemma kills (x : M p s) : frontMap q (q (1,x)) = 1 :=
  QuotientGroup.eq_one_iff _ |>.mpr ⟨x,rfl⟩

lemma eq_front (d : Target p) :
    front q d = 1 ↔ q (d,1) ∈ (second q).range := QuotientGroup.eq_one_iff _

lemma through (g : Space p s) : frontMap q (q g) = front q g.1 := by
  change _ = frontMap q (q (g.1,1))
  calc
    _ = frontMap q (q ((g.1,1)*(1,g.2))) := by simp
    _ = _ := by rw [map_mul,map_mul,kills,mul_one]

include hq in
lemma ontoD : Function.Surjective (front q) := by
  intro z
  obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective (part q) z
  obtain ⟨g,rfl⟩ := hq h
  exact ⟨_,(through q g).symm⟩

include hi in
lemma upper : Target.levels p N ≤ (front q).ker := by
  intro g hg
  have hh : (g,(1:M p s)) ∈ stage p hs N :=
    (stage_iff hs _ _).mpr ⟨hg,map_one _⟩
  rw [MonoidHom.mem_ker,front,MonoidHom.comp_apply,MonoidHom.comp_apply]
  rw [show MonoidHom.inl (Target p) (M p s) g = (g,1) from rfl,MonoidHom.mem_ker.mp (hi hh),
    map_one]

include lo in
lemma lowerD : (front q).ker ≤ Target.levels p m := by
  intro g hg
  have H : q (g,1) ∈ (frontMap q).ker := hg
  rw [frontMap,QuotientGroup.ker_mk'] at H
  obtain ⟨s,hz⟩ := H
  have he : (g,1)*(1,s)⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,show q (1,s) = _ from hz,mul_inv_cancel]
  simpa using ((stage_iff hs _ _).mp (lo he)).1

include hi hq lo in
lemma bridge : ∃ B : Bridge p m N (H ⧸ part q), ∀ g, B.out (Target.red N g) = front q g := by
  obtain ⟨f,hf,ef⟩ := quotient_map (Target.red N) (front q)
    (Target.red_surjective _) (ontoD q hq) (upper hs q hi)
  obtain ⟨g,hg,eg⟩ := quotient_map (front q) (Target.red m)
    (ontoD q hq) (Target.red_surjective _) (lowerD hs q lo)
  exact ⟨⟨f,hf,g,hg,fun x => by rw [ef,eg]⟩,ef⟩

omit hn in
include hi in
lemma approximate (x : M p s) : ∃ a, q (1,dense p s a) = q (1,x) := by
  obtain ⟨a,ha⟩ := match_at N x
  refine ⟨a,mul_inv_eq_one.mp ?_⟩
  rw [← map_inv,← map_mul]
  apply MonoidHom.mem_ker.mp
  apply hi
  rw [stage_iff]
  refine ⟨by simp,?_⟩
  change proj p N (rises p s a * x.val⁻¹) = 1
  rw [map_mul,map_inv,ha,mul_inv_cancel]

end Local
end PadicBetti.Single
