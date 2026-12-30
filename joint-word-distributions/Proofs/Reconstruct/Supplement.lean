module
public import Proofs.Reconstruct.Elementary

@[expose] public noncomputable section
namespace WordTests.Reconstruct
open Function
open scoped Classical commutatorElement

variable {G U : Type} [Group G] [Group U] {p : ℕ} [Fact p.Prime]

theorem supplement (exp : ∀ a : U, a ^ p = 1) (N : Subgroup U) :
    ∃ L : Subgroup U, (∀ a : U, ∃ l : L, ∃ n : N, l.val * n.val = a) ∧
      ∀ a ∈ L, a ∈ N → a ∈ commutator U := by
  let q : U →* Abelianization U := Abelianization.of
  have eq : ∀ x : Abelianization U, x ^ p = 1 := by
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator U) x
    change q a ^ p = 1
    rw [← map_pow,exp,map_one]
  obtain ⟨T,ht⟩ := split eq (N.map q)
  refine ⟨T.comap q,?_,?_⟩
  · intro a
    have mem : q a ∈ T ⊔ N.map q := ht.sup_eq_top.symm ▸ Subgroup.mem_top _
    obtain ⟨x,hx,y,⟨b,hb,rfl⟩,e⟩ := Subgroup.mem_sup.mp mem
    refine ⟨⟨a / b,show q (a / b) ∈ T from ?_⟩, ⟨b,hb⟩, div_mul_cancel _ _⟩
    rwa [map_div,← e,mul_div_cancel_right]
  · intro a ha hn
    have h : q a ∈ T ⊓ N.map q := ⟨ha,⟨a,hn,rfl⟩⟩
    rw [ht.inf_eq_bot] at h
    rw [← Abelianization.ker_of]
    exact Subgroup.mem_bot.mp h

open scoped IsMulCommutative in
theorem central_supplement (exp : ∀ a : G, a ^ p = 1) (D : Subgroup G) :
    ∃ C : Subgroup (Subgroup.center G),
      (∀ z : Subgroup.center G, ∃ c : C, ∃ d : D, z.val = d.val * c.val.val) ∧
      ∀ c : C, c.val.val ∈ D → c = 1 := by
  let S := Subgroup.center G
  let _ : CommGroup S := { (inferInstance : Group S) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.val) }
  let A := D.comap S.subtype
  obtain ⟨C,h⟩ := split (p := p) (fun z : S => Subtype.ext (by change (z ^ p : S).val = (1 : S).val; simp [exp])) A
  refine ⟨C,?_,?_⟩
  · intro z
    have hz : z ∈ A ⊔ C := by rw [h.symm.sup_eq_top]; trivial
    obtain ⟨a,ha,c,hc,e⟩ := Subgroup.mem_sup.mp hz
    exact ⟨⟨c,hc⟩,⟨a.val,ha⟩, congrArg S.subtype e.symm⟩
  · intro c hc
    have hm : c.val ∈ C ⊓ A := ⟨c.property,hc⟩
    rw [h.inf_eq_bot] at hm
    exact Subtype.ext (Subgroup.mem_bot.mp hm)

end WordTests.Reconstruct
