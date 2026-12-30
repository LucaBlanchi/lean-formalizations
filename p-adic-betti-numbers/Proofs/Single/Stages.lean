module

public import Proofs.Single.Inclusion

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
namespace Local
open Matrix Power Power.Congruence
variable {p s : ℕ} [hp : Fact p.Prime]
open Covers Affine
variable (hs : 2 ≤ s)

abbrev Space (p s : ℕ) [Fact p.Prime] := Target p × M p s

def tower {L : Subgroup (Two ℤ_[p])} (h : L ≤ closed p) (n : ℕ) :=
  (filtration p n).comap (incl h)

theorem tower_test {L : Subgroup (Two ℤ_[p])} (h : L ≤ closed p) (n : ℕ) (g : Target p × L) :
    g ∈ tower h n ↔ g.1 ∈ Target.levels p n ∧ proj p n g.2.val = 1 := by
  rw [tower,Subgroup.mem_comap,incl_test]

lemma tower_chain {L : Subgroup (Two ℤ_[p])} (h : L ≤ closed p) : Chain (tower h) := by
  obtain ⟨ho,hn,ha,hk⟩ := fil_chain p
  refine ⟨fun n => (ho n).preimage (incl_cont h),fun n => by unfold tower; infer_instance,
    fun _ _ he => Subgroup.comap_mono (ha he),?_⟩
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have he : incl h x ∈ ⨅ n, filtration p n := Subgroup.mem_iInf.mpr fun n => Subgroup.mem_iInf.mp hx n
  rw [hk,Subgroup.mem_bot] at he
  exact incl_inj h (he.trans (map_one _).symm)

abbrev stage (p : ℕ) [Fact p.Prime] (hs : 2 ≤ s) := tower (sub_le p hs)
lemma stage_iff (n : ℕ) (g : Space p s) : g ∈ stage p hs n ↔
    g.1 ∈ Target.levels p n ∧ proj p n g.2.val = 1 := tower_test (sub_le p hs) n g

lemma nested (p : ℕ) [Fact p.Prime] (hs : 2 ≤ s) : Chain (stage p hs) := tower_chain (sub_le p hs)

variable {H : Type} [Group H] {N m : ℕ} (q : Space p s →* H) (hq : Function.Surjective q)
    (hi : stage p hs N ≤ q.ker) (lo : q.ker ≤ stage p hs m)
include hq hi in
lemma finite_stage : Finite H ∧ IsPGroup p H := by
  let L := (reduction p N).comp (incl (sub_le p hs))
  have he : L.rangeRestrict.ker ≤ q.ker := by
    intro x hx
    apply hi
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  obtain ⟨t,ht,_⟩ := quotient_map _ q L.rangeRestrict_surjective hq he
  exact ⟨Finite.of_surjective _ ht,
    ((IsPGroup.iff_card.mpr (power_card N)).to_subgroup L.range).of_surjective t ht⟩

lemma product_target (p : ℕ) [Fact p.Prime] (hs : 2 ≤ s) : ProTarget p (Space p s) := by
  refine ⟨inferInstance,inferInstance,?_,stage p hs,nested p hs,?_⟩
  · intro g n hn he
    have hu := (big_target p).2.2.1 (incl (sub_le p hs) g) n hn (by rw [← map_pow,he,map_one])
    exact incl_inj (sub_le p hs) (hu.trans (map_one _).symm)
  intro i
  have := (nested p hs).2.1 i
  obtain ⟨h,hp⟩ := finite_stage hs (QuotientGroup.mk' (stage p hs i))
    (QuotientGroup.mk'_surjective _) (N:=i) (by rw [QuotientGroup.ker_mk'])
  exact IsPGroup.iff_card.mp hp

end Local
end PadicBetti.Single
