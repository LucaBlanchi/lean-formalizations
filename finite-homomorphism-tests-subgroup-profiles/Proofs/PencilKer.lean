module

public import Proofs.Faithful

@[expose] public noncomputable section

namespace TwoProfiles.Families
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {D P Q T : Type} [Group D] [Group P] [Group Q] [Group T]

namespace Pencil
open SemidirectProduct
variable (A : Pencil p K D)

open Multiplicative
variable {B : Ab T} {r : P →* T} {t : P →* D}

def low (f : Multiplicative A.V →* B.val) : Submodule (ZMod p) K where
  carrier := {x | f (ofAdd (A.soc x)) = 1}
  zero_mem' := by change f _ = 1; rw [map_zero]; exact map_one f
  add_mem' := by
    intro x y hx hy
    change f (ofAdd (A.soc (x+y))) = 1
    rw [map_add]
    change f (ofAdd (A.soc x)*ofAdd (A.soc y)) = 1
    rw [map_mul,hx,hy,one_mul]
  smul_mem' c x hx := by
    change f (ofAdd (A.soc (c • x))) = 1
    rw [← ZMod.natCast_zmod_val c,Nat.cast_smul_eq_nsmul,map_nsmul]
    change f ((ofAdd (A.soc x))^c.val) = 1
    rw [map_pow,hx,one_pow]

lemma low_ne (ha : Full p a) (ht : Function.Surjective t)
    (f : ((A.action a).restrict t).intertwine r B) (hf : ¬Function.Injective f.val) :
    A.low (B := B) f.val ≠ ⊥ := by
  intro he
  have kill (x) (hx : f.val (ofAdd (A.soc x)) = 1) : x = 0 := by
    have e : x ∈ A.low (B := B) f.val := hx
    rw [he] at e
    exact e
  apply hf
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro u hu
  let x : A.V := (show Multiplicative A.V from u).toAdd
  have h : f.val (ofAdd x) = 1 := hu
  obtain ⟨q,hq⟩ := A.axis
  obtain ⟨g,hg⟩ := ht q
  have hz : f.val (ofAdd (x + A.soc (A.lin a (t g)*A.top x))) = 1 := by
    apply Subtype.ext
    have e := f.property g (ofAdd x)
    erw [h] at e
    exact e.trans (map_one _)
  rw [hg,hq] at hz
  change f.val (ofAdd x * ofAdd (A.soc (a*A.top x))) = 1 at hz
  erw [map_mul,h,one_mul] at hz
  have hx := (mul_eq_zero.mp (kill _ hz)).resolve_left ha.ne_zero
  obtain ⟨z,hz'⟩ := (A.exactness _).mp hx
  rw [← hz'] at h
  have heq : x = 0 := by rw [← hz',kill _ h,map_zero]
  exact Subgroup.mem_bot.mpr (congrArg ofAdd heq)

lemma defect (d : DualMatch (ZMod p) a b) {W : Submodule (ZMod p) K}
    (hw : W ≠ ⊥) (q : D) (x : K) :
    d.S W (A.lin a q * x) - A.lin b q * d.S W x ∈ d.mate W := by
  obtain ⟨c,e,h⟩ := A.split q
  rw [h,h,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
    one_mul,one_mul,map_add,map_smul,map_smul,add_sub_add_left_eq_sub,← smul_sub]
  exact (d.mate W).smul_mem _ (d.intertwine _ hw _)

end Pencil
end TwoProfiles.Families
