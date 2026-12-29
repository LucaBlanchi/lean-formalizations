module

public import Proofs.LayerFull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Differentiating harmonic prices gives the additive adversary witness. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {S T : Finset (Fin n)} {g f : Vec (Label n h)} {B : End (Label n h)} {i : Fin n} {C : ℝ → End (Label n h)}

inductive weight (b : ℕ) : Vec (Label n h) → ℝ → Prop
 | low {U k v} (hv : Face U k v) : weight b v (exponent b k)
 | high {U k v} (hv : Face U k v) : weight b (flip v) (-exponent b k)

theorem weight_coherent : CoherentFamily (weight (n:=n) (h:=h) b) := by
  intro x a y t hx hy
  cases hx with
  | @low S j g hg =>
    cases hy with
    | @low T l f hf =>
      by_cases he : j=l
      · exact Or.inl (by rw [he])
      exact Or.inr (hg.ortho hf he)
    | high hf => exact Or.inr (hg.cross hf)
  | @high S j g hg =>
    cases hy with
    | low hf => exact Or.inr ((dot_comm _ _).trans (hf.cross hg))
    | @high T l f hf =>
      by_cases he : j=l
      · exact Or.inl (by rw [he])
      right
      rw [flip_dot,twice,hg.ortho hf he]


def Derivative (b : ℕ) (B : End (Label n h)) := ∀ v w, weight b v w → B v = w • v

theorem differential (hn : b+2*h=n) (hb : 0 < b)
    (hc : ∀ z, Acts b z (C z)) (hd : Derivative b B) (v w : Vec (Label n h)) :
    C 1 v = v ∧ B (flip v) = -flip (B v) ∧
    HasDerivAt (fun z => dot (C z v) w) (dot (B v) w) 1 := by
  have hv := full hn hb (hc 1) v
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_,h⟩ := hx
    cases h with
    | @low S j g hg =>
      have l := hd _ _ (.low hg)
      have u := hd _ _ (.high hg)
      constructor
      · rw [hg.lower (hc 1),at_one hb,one_smul]
      constructor
      · rw [u,l,map_smul,neg_smul]
      simp only [hg.lower (hc _),l,dot_scale]
      exact (tangent hb).mul_const _
    | @high S j g hg =>
      have l := hd _ _ (.low hg)
      have u := hd _ _ (.high hg)
      constructor
      · rw [hg.high (hc 1),at_one hb,inv_one,one_smul]
      constructor
      · rw [twice,l,u,map_smul,twice,neg_smul,neg_neg]
      simp only [hg.high (hc _),u,dot_scale]
      have ht := (tangent (j:=j) hb).inv (by rw [at_one hb];exact one_ne_zero)
      simp only [at_one hb,one_pow,div_one] at ht
      exact ht.mul_const _
  | zero =>
    simp only [map_zero,zero_dot,neg_zero,true_and]
    exact hasDerivAt_const _ _
  | add v u _ _ h₁ h₂ =>
    simp only [map_add,h₁.1,h₂.1,h₁.2.1,h₂.2.1,neg_add,addition,true_and]
    exact h₁.2.2.add h₂.2.2
  | smul a v _ hp =>
    simp only [map_smul,hp.1,hp.2.1,smul_neg,dot_scale,true_and]
    exact hp.2.2.const_mul _

theorem norm_oracle (i : Fin n) (v : Vec (Label n h)) : dot (oracle i v) (oracle i v) = dot v v := by
  rw [oracle_self i,oracle,LinearMap.comp_apply,LinearMap.comp_apply,commute,twice,op_twice]

theorem additive_witness (hn : b+2*h=n) (hb : 0 < b) (hs : self B) (hd : Derivative b B) :
    admissible code target B := by
  choose D sd rd wd using spectrum b n h
  have h := differential hn hb wd hd
  refine ⟨hs,fun v => (h v v).2.1,?_⟩
  intro i v
  rw [switch]
  let w := oracle i v
  have du := (h v v).2.2
  have dw := (h w w).2.2
  have de := du.sub (((hasDerivAt_id' (1:ℝ)).pow 2).mul dw)
  simp only [Nat.cast_ofNat,Nat.reduceSub,Pi.pow_apply,one_pow,mul_one,one_mul,(h w w).1] at de
  by_contra! hlt
  have he : dot (B v) v - (2 * dot w w + dot (B w) w) > 0 := by
    unfold w;rw [norm_oracle];linarith
  obtain ⟨z,hz,hz',hbad⟩ := slope_lower de he
  change dot (D z v) v - z^2*dot (D z w) w < dot (D 1 v) v - (1:ℝ)^2*dot (D 1 w) w at hbad
  rw [(h v v).1,(h w w).1,one_pow,one_mul,show dot w w = dot v v from norm_oracle _ _,sub_self] at hbad
  exact hbad.not_ge (sub_nonneg.mpr (contraction (sd z) (wd z) (rd z) hn hb hz hz'.le i v))

theorem layer_adv (hn : b+2*h=n) (hb : 0 < b) :
    signedAdv (code (n:=n) (h:=h)) target = exponent b h := by
  let _ := layer_nonempty (h:=h) (n:=n) (by omega)
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨H,hs,_,hd⟩ := weighted (weight_coherent (n:=n) (h:=h) (b:=b))
    refine ⟨H,additive_witness hn hb hs hd,1,?_,?_⟩
    · rw [show dot (1:Vec (Label n h)) 1 = (Fintype.card (Label n h) : ℝ) by simp [dot]];positivity
    rw [hd _ _ (.low Face.start),dot_scale]
  rintro a ⟨H,ha,v,hv,he⟩
  apply le_of_mul_le_mul_right _ hv
  rw [he,←evalRay,←normRay]
  exact checked ha (balanced_all hn v) hb (by rw [card_univ,Fintype.card_fin,hn])

end DirectProduct.Layers
