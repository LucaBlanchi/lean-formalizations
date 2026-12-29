module

public import Proofs.Fibres

@[expose] public noncomputable section

namespace ProfiniteFibres.Input

open Monoid

variable {B R Q D : Type} [Group B] [Group R] [Group Q] [Group D] (I : Input B R Q)

lemma pair_l (w : R) (x : B) :
    I.pair w (Coprod.inl x) = (Coprod.inl (I.μ x),Coprod.inl (I.ν x)) := by
  simp [pair,left,right,diagonal]

def axis (w : R) : Double R × Double R := (1,Coprod.inl w)

lemma axis_comp (w v : R) : axis (w*v) = axis w * axis v := by
  simp [axis]

lemma axis_inv (w : R) : axis w⁻¹ = (axis w)⁻¹ := by simp [axis]

lemma pair_r (w : R) (x : B) : I.pair w (Coprod.inr x) =
    axis w * (Coprod.inr (I.μ x),Coprod.inr (I.ν x)) * (axis w)⁻¹ := by
  simp [axis,pair,left,right,diagonal]

lemma match_twist (η : Double R × Double R →* D) (w v : R) (t : B)
    (ht : η (I.pair v (Coprod.inl t)) = η (axis (w * v⁻¹))) :
    ∀ x, η (I.pair v (twist t x)) = η (I.pair w x) := by
  intro x
  induction x using Coprod.induction_on with
  | inl a => simp [pair_l]
  | inr b =>
    simp only [twist_apply,twist_r,map_mul,map_inv]
    rw [ht,I.pair_r,I.pair_r,axis_comp,axis_inv]
    simp [mul_assoc]
  | mul _ _ h₁ h₂ => simp only [map_mul,h₁,h₂]

lemma equal_match {w v : R} (h : I.π w = I.π v) :
    ∃ t : B, ∀ x, I.pair v (twist t x) = I.pair w x := by
  obtain ⟨t,ht,ht'⟩ := I.hits 1 (w * v⁻¹) (by simp [h])
  exact ⟨t,I.match_twist (MonoidHom.id _) w v t (by simp [pair_l,ht,ht',axis])⟩

def axisHom (R : Type) [Group R] : R →* Double R × Double R where
  toFun := axis
  map_one' := by simp [axis]
  map_mul' := axis_comp

lemma finite_match (w v : R) [Finite D] (η : Double R × Double R →* D) :
    ∃ t : B, ∀ x, η (I.pair v (twist t x)) = η (I.pair w x) := by
  let k := η.comp (axisHom R)
  obtain ⟨s,hs,hπ⟩ := I.dense k.ker (I.π (w * v⁻¹))
  obtain ⟨t,ht,ht'⟩ := I.hits 1 (w * v⁻¹ * s⁻¹) (by rw [map_mul,map_inv,hπ]; simp)
  have he : η (axis s) = 1 := hs
  refine ⟨t,I.match_twist η w v t ?_⟩
  rw [I.pair_l,ht,ht',map_one]
  change η (axis (w * v⁻¹ * s⁻¹)) = _
  rw [axis_comp,axis_inv,map_mul,map_inv,he,inv_one,mul_one]

end ProfiniteFibres.Input
