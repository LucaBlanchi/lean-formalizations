module

public import Proofs.Primary
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Algebra.Field.ZMod

@[expose] public noncomputable section

namespace TwoProfiles.Tests

structure Character (P : Type) [Group P] (p : ℕ) where
  val : P → ZMod p
  one : val 1 = 0
  mul : ∀ x y, val (x*y) = val x + val y

namespace Character

variable {P : Type} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]

def zero (P : Type) [Group P] (p : ℕ) : Character P p :=
  ⟨fun _ => 0,rfl,fun _ _ => (add_zero _).symm⟩

lemma from_maximal (hp : IsPGroup p P) {M : Subgroup P} (hm : IsCoatom M)
    {x : P} (hx : x ∉ M) :
    ∃ a : Character P p, a.val x = 1 ∧ ∀ y ∈ M, a.val y = 0 := by
  have := hp.isNilpotent
  have hn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hm
  have hs : IsSimpleOrder (Subgroup (P ⧸ M)) :=
    (QuotientGroup.comapMk'OrderIso M).isSimpleOrder_iff.mpr
      (Set.isSimpleOrder_Ici_iff_isCoatom.mpr hm)
  have he : IsSimpleGroup (P ⧸ M) := by
    refine (isSimpleGroup_iff _).mpr ⟨?_,fun H _ => ((isSimpleOrder_iff _).mp hs).2 H⟩
    exact ⟨⟨QuotientGroup.mk x,1,fun e => hx ((QuotientGroup.eq_one_iff x).mp e)⟩⟩
  let e : (P ⧸ M) ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq ((hp.to_quotient M).isSimpleGroup_iff_card_eq.mp he) (Nat.card_zmod p)
  let t := e.toMonoidHom.comp (QuotientGroup.mk' M)
  let f (z : P) := (t z).toAdd
  have hz (y : P) : f y = 0 ↔ y ∈ M := by
    change e (QuotientGroup.mk y) = 1 ↔ y ∈ M
    rw [← map_one e,e.injective.eq_iff,QuotientGroup.eq_one_iff]
  have hxy (y z : P) : f (y*z) = f y + f z := by
    unfold f
    rw [map_mul]
    rfl
  refine ⟨⟨fun z => (f x)⁻¹ * f z,?_,?_⟩,inv_mul_cancel₀ (mt (hz x).mp hx),?_⟩
  · rw [(hz _).mpr M.one_mem,mul_zero]
  · intro y z
    rw [hxy,mul_add]
  · intro y hy
    dsimp only
    rw [(hz _).mpr hy,mul_zero]

lemma maximal [Nontrivial P] : ∃ (M : Subgroup P) (x : P), IsCoatom M ∧ x ∉ M := by
  obtain h|⟨M,hm,_⟩ := eq_top_or_exists_le_coatom (⊥ : Subgroup P)
  · exact False.elim (bot_ne_top h)
  by_contra! h
  exact hm.1 (top_unique (fun x _ => by
    by_contra hn
    exact hn (h M x hm)))

lemma single [Nontrivial P] (hp : IsPGroup p P) :
    ∃ (a : Character P p) (x : P), a.val x = 1 := by
  obtain ⟨_,x,hm,hx⟩ := maximal (P := P)
  obtain ⟨a,ha,_⟩ := from_maximal hp hm hx
  exact ⟨a,x,ha⟩

lemma pair (hp : IsPGroup p P) (hc : ¬IsCyclic P) :
    ∃ (a b : Character P p) (x y : P), a.val x = 1 ∧ b.val x = 0 ∧
      a.val y = 0 ∧ b.val y = 1 := by
  have : Nontrivial P := by
    by_contra hn
    have := not_nontrivial_iff_subsingleton.mp hn
    exact hc (isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨1,top_unique (fun z _ => by rw [Subsingleton.elim z 1]; exact Subgroup.mem_zpowers _)⟩)
  obtain ⟨M,x,hm,hx⟩ := maximal (P := P)
  obtain h|⟨N,hn,hN⟩ := eq_top_or_exists_le_coatom (Subgroup.zpowers x)
  · exact False.elim (hc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,h⟩))
  have hxn := hN (Subgroup.mem_zpowers x)
  have hy : ∃ y ∈ M, y ∉ N := by
    by_contra! h
    have hle : M ≤ N := fun _ h' => h _ h'
    have hne : M ≠ N := fun e => hx (e.symm ▸ hxn)
    exact hn.1 (hm.2 _ (lt_of_le_of_ne hle hne))
  obtain ⟨y,hym,hyn⟩ := hy
  obtain ⟨a,ha,ha'⟩ := from_maximal hp hm hx
  obtain ⟨b,hb,hb'⟩ := from_maximal hp hn hyn
  exact ⟨a,b,x,y,ha,hb' x hxn,ha' y hym,hb⟩

end Character
end TwoProfiles.Tests
